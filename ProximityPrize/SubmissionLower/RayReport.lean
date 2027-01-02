import ProximityPrize.SubmissionLower.Arc007
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 10000000
set_option maxRecDepth 16000
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
section
section
/-! Extract along the remaining ray and a fixed origin. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
variable{k:ℕ}
theorem asy(δ:Bool)(hl:0<l)(hp:0<p)(d k n m c:ℕ)
  {xs:List (List apW)}(hx:xs.length≤p):
  aqq δ n m (arc δ l c^(d+1)*((arf δ p xs).val*arc δ 0 p^(k+1))) =
   if n%l=0∧c*(n/l)≤m then
    arR (ap2 (aqb d (n/l))
     (arS k ((m-c*(n/l))/p) xs ((m-c*(n/l))%p))) else 0:=by
 rw[ap3 δ hl,sum_eq_single_of_mem (n/l)
  (mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_self _ _)))]
 · rw[aqu,aqv δ hp _ _ _ hx,arU,ari]
   have hh:=Nat.mod_add_div n l
   split_ifs<;>first | omega | rfl | rw[mul_zero]
 intro u _ hu
 have he:l*u≠n:=by
  rintro rfl
  exact hu (Nat.mul_div_cancel_left _ hl).symm
 rw[aqu,aqv δ hp _ _ _ hx]
 split_ifs<;>first | omega | rw[mul_zero]
structure Channel where
 slope:ℕ
 order:ℕ
 period:ℕ
 power:ℕ
 table:List (List apW)
namespace Channel
def valid(x:Channel):=0<x.period∧x.table.length≤x.period
def value(δ:Bool)(l:ℕ)(x:Channel):=
 arc δ l x.slope^(x.order+1) *
  ((arf δ x.period x.table).val*arc δ 0 x.period^(x.power+1))
def asl(n m:ℕ)(x:Channel):=
 let s:=x.slope*n
 let b:=m-s
 if s≤m then ap2 (aqb x.order n)
  (arS x.power (b/x.period) x.table (b%x.period)) else quiet
theorem tap(δ:Bool)(hl:0<l)(n m:ℕ){x:Channel}(hx:x.valid):
  aqq δ n m (value δ l x) =
   if n%l=0 then arR (asl (n/l) m x) else 0:=by
 rw[value,asy δ hl hx.1 _ _ _ _ _ hx.2]
 unfold asl
 dsimp only
 split_ifs<;>first | rfl | omega
end Channel
end aaa.Biv
end
end
section
/-! Group the rational summands by the residue of the first argument. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
def asY(δ:Bool)(l:ℕ):List Channel→ Series
 | []=>0
 | x::xs=>x.value δ l+asY δ l xs
def ash(n m:ℕ):List Channel→apW
 | []=>quiet
 | x::xs=>aax (x.asl n m) (ash n m xs)
def clean(xs:List Channel):Bool:=
 xs.all fun x=>decide (0<x.period) && decide (x.table.length≤x.period)
theorem asz(δ:Bool)(hl:0<l)(n m:ℕ){xs:List Channel}
  (h:clean xs=true):
  aqq δ n m (asY δ l xs) =
   if n%l=0 then arR (ash (n/l) m xs) else 0:=by
 induction xs with
 | nil=>simp only[asY,map_zero,ash,arX,ite_self]
 | cons x xs ih=>
  simp only[clean,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
  rw[asY,map_add,Channel.tap δ hl _ _ h.1,ih h.2,ash,arV]
  split<;>simp
theorem asB(δ:Bool)(hl:0<l)(hr:r<l)(n m:ℕ){xs:List Channel}
  (h:clean xs=true):
  aqq δ n m (move δ r 0*asY δ l xs) =
   if n%l=r then arR (ash (n/l) m xs) else 0:=by
 rw[aqu,Nat.sub_zero,asz δ hl _ _ h]
 by_cases he:n%l=r
 · subst r
   have hz:n-n%l=l*(n/l):=by have:=Nat.mod_add_div n l;omega
   rw[ite_eq_left (And.intro (Nat.mod_le n l) (Nat.zero_le m)),hz,Nat.mul_mod_right,
    Nat.mul_div_cancel_left _ hl,ite_eq_left rfl,ite_eq_left rfl]
 rw[ite_eq_right he]
 split
 · rename_i hh
   apply ite_eq_right
   intro hh'
   have heq:r+l*((n-r)/l)=n:=by have:=Nat.mod_add_div (n-r) l;omega
   apply he
   conv_lhs=>rw[←heq]
   rw[Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]
 rfl
abbrev asa:=ℕ→ List Channel
def flow(δ:Bool)(l:ℕ)(T:asa):=
 ∑r∈range l,move δ r 0*asY δ l (T r)
def report(l:ℕ)(T:asa)(n m:ℕ):=
 ash (n/l) m (T (n%l))
theorem asA(δ:Bool)(hl:0<l)(n m:ℕ){T:asa}
  (h:∀r<l,clean (T r)=true):
  aqq δ n m (flow δ l T)=arR (report l T n m):=by
 rw[flow,map_sum,report,sum_eq_single_of_mem (n%l) (mem_range.mpr (Nat.mod_lt n hl))]
 · rw[asB δ hl (Nat.mod_lt n hl) _ _ (h _ (Nat.mod_lt n hl)),ite_eq_left rfl]
 intro r hr he
 rw[asB δ hl (mem_range.mp hr) _ _ (h _ (mem_range.mp hr)),ite_eq_right (Ne.symm he)]
end aaa.Biv
end
end
section
/-! Raise a geometric factor to a common period before clearing denominators. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
variable{δ:Bool}
def axis(δ:Bool)(i j:ℕ):=apZ.one.sub (token δ i j)
theorem asi(δ:Bool)(i j:ℕ):(axis δ i j).val=1-move δ i j:=by
 rw[axis,apZ.val_sub,apZ.val_one,arQ]
theorem asV(δ:Bool)(i j n:ℕ):
  move δ i j^n=move δ (i*n) (j*n):=by
 cases δ<;>exact arp _ _ _
def ratio(δ:Bool)(p:ℕ):ℕ→apZ
 | 0=>apZ.one
 | n+1=>apZ.one.add ((token δ 0 p).mul (ratio δ p n))
theorem atd(δ:Bool)(p n:ℕ):
  (ratio δ p n).val*(1-move δ 0 p)=1-move δ 0 p^(n+1):=by
 induction n with
 | zero=>rw[ratio,apZ.val_one,one_mul,pow_one]
 | succ n ih=>
  rw[ratio,apZ.val_add,apZ.val_one,apZ.val_mul,arQ,add_mul,
   mul_assoc,ih,pow_succ _ (n+1)]
  ring
theorem asC(δ:Bool)(hp:0<p)(hq:p*(n+1)=q):
  arc δ 0 p*(axis δ 0 q).val=(ratio δ p n).val:=by
 have hh:=atd δ p n
 rw[asV,Nat.zero_mul,hq] at hh
 rw[asi,←hh,mul_left_comm,ap4 δ (by omega),mul_one]
def atc(δ:Bool)(q p j:ℕ):=
 ((ratio δ p (q/p-1)).pow (j+1)).mul ((axis δ 0 q).pow (5-j))
theorem asD(δ:Bool)(hp:0<p)(hq:p*(q/p-1+1)=q)(hj:j≤5):
  arc δ 0 p^(j+1)*(axis δ 0 q).val^6=(atc δ q p j).val:=by
 rw[atc,apZ.val_mul,apZ.val_pow,apZ.val_pow,←asC δ hp hq,mul_pow,
  mul_assoc,←pow_add,show j+1+(5-j)=6 by omega]
def atf(δ:Bool)(l c n:ℕ):=List.replicate n (pt δ l c)
theorem asj(δ:Bool)(l c n:ℕ):
  ap5 (atf δ l c n)=arc δ l c^n:=by
 induction n with
 | zero=>rw[atf,List.replicate_zero,ap5,pow_zero]
 | succ n ih=>
  rw[pow_succ',←ih,atf,List.replicate_succ,ap5]
  rfl
end aaa.Biv
end
end
section
/-! A common denominator for all partial fractions in the given table. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
structure Frame where
 rev:Bool
 period:ℕ
 base:ℕ
 ate:List Ray
namespace Frame
def divisor(F:Frame):=
 ((axis F.rev 0 F.base).pow 6).mul (denominator F.ate)
def points(F:Frame)(x:Channel):=
 atf F.rev F.period x.slope (x.order+1)
def abE(F:Frame)(x:Channel):=
 ((arf F.rev x.period x.table).mul (atc F.rev F.base x.period x.power)).mul
  (denominator (aqE F.ate (F.points x)))
def asX(F:Frame)(x:Channel):Bool:=
 (0<x.period && x.table.length≤x.period) &&
  (x.period*(F.base/x.period-1+1)==F.base && x.power≤5) && cover F.ate (F.points x)
theorem asp(F:Frame){x:Channel}(h:F.asX x=true):
  (F.abE x).val=x.value F.rev F.period*F.divisor.val:=by
 simp only[asX,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
 rw[abE,apZ.val_mul,apZ.val_mul,←aqe h.2,points,asj,divisor,
  apZ.val_mul,apZ.val_pow,←asD F.rev h.1.1.1 h.1.2.1 h.1.2.2,Channel.value]
 ring
theorem asf(F:Frame){xs:List Channel}(h:xs.all F.asX=true):clean xs=true:=by
 simp only[clean,List.all_eq_true] at *
 intro x hx
 have hh:=h x hx
 simp only[asX,Bool.and_eq_true] at hh ⊢
 exact hh.1.1
theorem asg(F:Frame){xs:List Channel}(h:xs.all F.asX=true):
  (apZ.total F.abE xs).val=asY F.rev F.period xs*F.divisor.val:=by
 induction xs with
 | nil=>rw[apZ.total,apZ.val_zero,asY,zero_mul]
 | cons x xs ih=>
  simp only[List.all_cons,Bool.and_eq_true] at h
  rw[apZ.total,apZ.val_add,F.asp h.1,ih h.2,asY,add_mul]
def expand(F:Frame)(T:asa):ℕ→apZ
 | 0=>apZ.zero
 | n+1=>(expand F T n).add ((token F.rev n 0).mul (apZ.total F.abE (T n)))
theorem asx(F:Frame){T:asa}(h:∀r<n,(T r).all F.asX=true):
  (F.expand T n).val =
   (∑r∈range n,move F.rev r 0*asY F.rev F.period (T r))*F.divisor.val:=by
 induction n with
 | zero=>rw[expand,apZ.val_zero,sum_range_zero,zero_mul]
 | succ n ih=>
  rw[expand,apZ.val_add,apZ.val_mul,arQ,F.asg (h n (by omega)),
   ih (fun r hr=>h r (by omega)),sum_range_succ,add_mul,mul_assoc]
end Frame
end aaa.Biv
end
end
section
/-! Turn two small closed numerical checks into a uniform evaluation theorem. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
namespace Frame
variable{F:Frame}{A:Series}{D:List Ray}
def valid(F:Frame)(T:asa)(D:List Ray):Bool:=
 (0<F.period && 0<F.base) &&
  (D.all (fun p=>decide (0<p.1+p.2)) && F.ate.all (fun p=>decide (0<p.1+p.2))) &&
  (List.range F.period).all (fun r=>(T r).all F.asX)
def as3(F:Frame)(T:asa)(L:Lot D A):Bool:=
 (((F.expand T F.period).mul (denominator D)).sub (L.num.mul F.divisor)).arx.good
theorem divisor_inv(hq:0<F.base)(hd:F.ate.all (fun p=>decide (0<p.1+p.2))=true):
  (arc F.rev 0 F.base^6*ap5 F.ate)*F.divisor.val=1:=by
 rw[divisor,apZ.val_mul,apZ.val_pow,asi,mul_mul_mul_comm,ap6 hd,mul_one,
  ←mul_pow,ap4 _ (by omega),one_pow]
theorem asm{X₀ Y₀ P Q:Series}(h:P*Q=1)(he:X₀*Q=Y₀*Q):X₀=Y₀:=by
 calc
  _=X₀*(P*Q):=by rw[h,mul_one]
  _=Y₀*(P*Q):=by rw[mul_left_comm,he,mul_left_comm]
  _=_:=by rw[h,mul_one]
theorem read{T:asa}{L:Lot D A}(h:F.valid T D=true)(he:F.as3 T L=true)
  (n m:ℕ):
  aqq F.rev n m A=arR (report F.period T n m):=by
 simp only[valid,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨hl,hq⟩,hd,hf⟩,ha⟩:=h
 have hv:∀r<F.period,(T r).all F.asX=true:=
  fun _ hr=>List.all_eq_true.mp ha _ (List.mem_range.mpr hr)
 have hp:=apZ.eq (x:=(F.expand T F.period).mul (denominator D))
  (y:=L.num.mul F.divisor) he
 rw[apZ.val_mul,F.asx hv,apZ.val_mul,L.valid,mul_right_comm A] at hp
 have hh:flow F.rev F.period T=A:=
  asm (divisor_inv hq hf) (asm (ap6 hd) hp)
 rw[←hh,asA F.rev hl n m (fun _ hr=>F.asf (hv _ hr))]
end Frame
def asI:Frame:=⟨true,4,6,[(0,4),(0,4),(0,4),(3,4),(3,4),(4,4)]⟩
def atk:Frame:=⟨false,6,20,[(6,0),(6,3),(6,4),(6,8),(6,9),(6,12)]⟩
end aaa.Biv
end
end
section
/-! A separable weighted sum on all width sheets. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
def as2(w i:ℕ)(v:ℕ→ℤ):=
 ∑t∈range (w+1),(v t:Series)*arl (i*t) 0
theorem ase(hi:0< i)(w:ℕ)(v:ℕ→ℤ):
  Agree w (arA i 0 v) (as2 w i v):=by
 intro n hn m
 have hp:apX i 0 n m (w+1):=
  Or.inl (lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_left (w+1) hi))
 simp only[ard hp,as2,map_sum,aq1,Nat.zero_mul]
def atw(f g h:ℕ→ℤ):=
 geo 1 0*arA 3 0 h*arA 2 0 g*arA 1 0 f
theorem as9(w:ℕ)(f g h:ℕ→ℤ):
  pick w 0 (atw f g h) =
   ∑x∈aru w,f x.1*g x.2.1*h x.2.2.1:=by
 have he:=(((ap1 (by decide:0<1) w 0).mul
  (ase (by decide:0<3) w h)).mul (ase (by decide:0<2) w g)).mul
   (ase (by decide:0<1) w f)
 rw[atw,he w le_rfl,aru,face,sum_filter]
 simp only[as2,aqS,sum_mul,mul_sum,map_sum,aqf,sum_product,high,zero_mul]
 refine sum_congr rfl fun b _=>sum_congr rfl fun c _=>
  sum_congr rfl fun d _=>sum_congr rfl fun s _=> ?_
 have hh (a b c d:Series) (e f g:ℤ):
   d*((g:Series)*c)*((f:Series)*b)*((e:Series)*a)=((e*f*g:ℤ):Series)*(a*b*c*d):=by
  rw[Int.cast_mul,Int.cast_mul]
  ring
 rw[hh,aq1,aro,aro,aro,aq9]
 simp
def weight(a:ℕ)(v:ℕ):=(v:ℤ)^a
def mixed(a b c:ℕ):=atw (weight a) (weight b) (weight c)
theorem as7(w a b c:ℕ):
  pick w 0 (mixed a b c) =
   ∑x∈aru w,(x.1:ℤ)^a*(x.2.1:ℤ)^b*(x.2.2.1:ℤ)^c:=as9 _ _ _ _
end aaa.Biv
end
end
section
/-! First differences give denominator recurrences for the first three moments. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
def asZ(i d:ℕ):=arA i 0 (weight d)
theorem order_zero(i:ℕ):asZ i 0=geo i 0:=by
 rw[asZ,geo,show weight 0=fun _=>1 by ext;simp[weight]]
theorem increment(hi:0< i)(v w:ℕ→ℤ)(h:∀t,v (t+1)=v t+w t):
  arA i 0 v*(1-arl i 0)=(v 0:Series)+arl i 0*arA i 0 w:=by
 have hv:=arE (show 0< i+0 by omega) v
 simp only[h,arC] at hv
 rw[mul_sub,mul_one,sub_eq_iff_eq_add]
 exact hv.trans (by ring)
theorem order_one(hi:0< i):
  asZ i 1*(1-arl i 0)=arl i 0*asZ i 0:=by
 rw[asZ,increment hi _ (weight 0) (by intro t;simp[weight]),asZ]
 simp[weight]
theorem as1(hi:0< i):
  asZ i 2*(1-arl i 0)=arl i 0*(2*asZ i 1+asZ i 0):=by
 have he (t:ℕ):weight 2 (t+1)=weight 2 t+(2*weight 1 t+weight 0 t):=by
  simp[weight]
  ring
 rw[asZ,increment hi _ _ he,arC,arD,asZ,asZ]
 simp[weight]
theorem as0(hi:0< i):
  asZ i 3*(1-arl i 0) =
   arl i 0*(3*asZ i 2+3*asZ i 1+asZ i 0):=by
 have he (t:ℕ):
   weight 3 (t+1)=weight 3 t+(3*weight 2 t+3*weight 1 t+weight 0 t):=by
  simp[weight]
  ring
 rw[asZ,increment hi _ _ he,arC,arC,arD,arD,
  asZ,asZ,asZ]
 simp[weight]
end aaa.Biv
end
end
section
/-! Explicit polynomial numerators for one-variable power sums. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
def euler(i:ℕ):ℕ→apZ
 | 0=>apZ.one
 | 1=>apZ.aqH i 0
 | 2=>(apZ.aqH i 0).add ((apZ.aqH i 0).pow 2)
 | _=>
  let x:=apZ.aqH i 0
  (x.add ((apZ.raw 0 0 4 0).mul (x.pow 2))).add (x.pow 3)
theorem asw(hi:0< i):asZ i 0*(1-arl i 0)=1:=by
 rw[order_zero,aqz (by omega)]
theorem ast(hi:0< i):
  asZ i 1*(1-arl i 0)^2=arl i 0:=by
 rw[sq,←mul_assoc,order_one hi,mul_assoc,asw hi,mul_one]
theorem asv(hi:0< i):
  asZ i 2*(1-arl i 0)^3=arl i 0+arl i 0^2:=by
 rw[pow_succ',←mul_assoc,as1 hi,mul_assoc,add_mul,mul_assoc (2:Series),
  ast hi,show asZ i 0*(1-arl i 0)^2=1-arl i 0 by
   rw[sq,←mul_assoc,asw hi,one_mul]]
 ring
theorem asu(hi:0< i):
  asZ i 3*(1-arl i 0)^4=arl i 0+4*arl i 0^2+arl i 0^3:=by
 rw[pow_succ',←mul_assoc,as0 hi,mul_assoc,add_mul,add_mul,
  mul_assoc (3:Series),asv hi,mul_assoc (3:Series),
  show asZ i 1*(1-arl i 0)^3=arl i 0*(1-arl i 0) by
   rw[pow_succ,←mul_assoc,ast hi],
  show asZ i 0*(1-arl i 0)^3=(1-arl i 0)^2 by
   rw[pow_succ',←mul_assoc,asw hi,one_mul]]
 ring
theorem ass(hi:0< i)(ha:a≤3):
  asZ i a*(1-arl i 0)^(a+1)=(euler i a).val:=by
 rcases (show a=0∨a=1∨a=2∨a=3 by omega) with rfl|rfl|rfl|rfl
 · rw[pow_one,asw hi,euler,apZ.val_one]
 · exact ast hi
 · rw[euler,apZ.val_add,apZ.ar2,apZ.val_pow,apZ.ar2];exact asv hi
 simp only[euler,apZ.val_add,apZ.val_mul,apZ.ar3,apZ.ar2,apZ.val_pow,
  Nat.cast_ofNat,Nat.cast_zero,sub_zero,arq,mul_one]
 exact asu hi
end aaa.Biv
end
end
section
/-! Uniform normalization for all mixed moments through degree three. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
def asG(d:ℕ):=
 (((apZ.diff 1 0).pow (d+1)).mul ((apZ.diff 2 0).pow (d+1))).mul
  (((apZ.diff 3 0).pow (d+1)).mul (apZ.diff 1 0))
def asE(d:ℕ):=
 (geo 1 0^(d+1)*geo 2 0^(d+1))*(geo 3 0^(d+1)*geo 1 0)
theorem asF(d:ℕ):asE d*(asG d).val=1:=by
 have he (i:ℕ) (h:0< i):geo i 0^(d+1)*(1-arl i 0)^(d+1)=1:=by
  rw[←mul_pow,aqz (by omega),one_pow]
 simp only[asE,asG,apZ.val_mul,apZ.val_pow,apZ.ar1]
 rw[mul_mul_mul_comm,mul_mul_mul_comm (geo 1 0^_),mul_mul_mul_comm (geo 3 0^_),
  he 1 Dp,he 2 Dp,he 3 Dp,aqz Dp,mul_one,mul_one]
def chunk(i a d:ℕ):=(euler i a).mul ((apZ.diff i 0).pow (d-a))
theorem aso(hi:0< i)(ha:a≤d)(hd:d≤3):
  (chunk i a d).val=asZ i a*(1-arl i 0)^(d+1):=by
 rw[chunk,apZ.val_mul,apZ.val_pow,apZ.ar1,←ass hi (ha.trans hd),
  mul_assoc,←pow_add,show a+1+(d-a)=d+1 by omega]
def asQ(d a b c:ℕ):=
 ((chunk 1 a d).mul (chunk 2 b d)).mul (chunk 3 c d)
theorem asR(hd:d≤3)(ha:a≤d)(hb:b≤d)(hc:c≤d):
  (asQ d a b c).val=mixed a b c*(asG d).val:=by
 rw[asQ,apZ.val_mul,apZ.val_mul,aso Dp ha hd,aso Dp hb hd,
  aso Dp hc hd]
 change _=geo 1 0*asZ 3 c*asZ 2 b*asZ 1 a*_
 simp only[asG,apZ.val_mul,apZ.val_pow,apZ.ar1]
 have hh:geo 1 0*(1-arl 1 0)=1:=aqz Dp
 calc
  _=(geo 1 0*(1-arl 1 0))*((asZ 1 a*(1-arl 1 0)^(d+1))*
     (asZ 2 b*(1-arl 2 0)^(d+1))*(asZ 3 c*(1-arl 3 0)^(d+1))):=by
      rw[hh,one_mul]
  _=_:=by ring
end aaa.Biv
end
end
section
/-! Integral multinomial expansions for the first three moments. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
structure ar9(d:ℕ) where
 val:Series
 num:apZ
 valid:num.val=val*(asG d).val
def ar9.add(x y:ar9 d):ar9 d:=
 ⟨x.val+y.val,x.num.add y.num,by rw[apZ.val_add,x.valid,y.valid,add_mul]⟩
theorem as5(x y:ar9 d)(w:ℕ):
  pick w 0 (x.add y).val=pick w 0 x.val+pick w 0 y.val:=map_add _ _ _
def dot(d a b c n:ℕ)(h:d≤3∧a≤d∧b≤d∧c≤d):ar9 d:=
 ⟨(n:Series)*mixed a b c,(apZ.raw 0 0 n 0).mul (asQ d a b c),by
  rw[apZ.val_mul,apZ.ar3,asR h.1 h.2.1 h.2.2.1 h.2.2.2,
   Nat.cast_zero,sub_zero,arq,mul_one,mul_assoc]⟩
theorem as6(w d a b c n:ℕ)(h:d≤3∧a≤d∧b≤d∧c≤d):
  pick w 0 (dot d a b c n h).val =
   ∑x∈aru w,(n:ℤ)*((x.1:ℤ)^a*(x.2.1:ℤ)^b*(x.2.2.1:ℤ)^c):=by
 have hh:=aq1 w 0 (n:ℤ) (mixed a b c)
 rw[Int.cast_natCast,as7,mul_sum] at hh
 exact hh
def moment:(d:ℕ)→ar9 d
 | 0=>(dot 0 0 0 0 1 Dp)
 | 1=>(((dot 1 1 0 0 1 Dp).add
   (dot 1 0 1 0 1 Dp)).add
   (dot 1 0 0 1 1 Dp))
 | 2=>((((((dot 2 2 0 0 1 Dp).add
   (dot 2 1 1 0 2 Dp)).add
   (dot 2 1 0 1 2 Dp)).add
   (dot 2 0 2 0 1 Dp)).add
   (dot 2 0 1 1 2 Dp)).add
   (dot 2 0 0 2 1 Dp))
 | 3=>((((((((((dot 3 3 0 0 1 Dp).add
   (dot 3 2 1 0 3 Dp)).add
   (dot 3 2 0 1 3 Dp)).add
   (dot 3 1 2 0 3 Dp)).add
   (dot 3 1 1 1 6 Dp)).add
   (dot 3 1 0 2 3 Dp)).add
   (dot 3 0 3 0 1 Dp)).add
   (dot 3 0 2 1 3 Dp)).add
   (dot 3 0 1 2 3 Dp)).add
   (dot 3 0 0 3 1 Dp))
 | _=>⟨0,apZ.zero,by rw[apZ.val_zero,zero_mul]⟩
def atb(x:Cell):=x.1+x.2.1+x.2.2.1
theorem as8(hd:d≤3)(w:ℕ):
  pick w 0 (moment d).val= ∑x∈aru w,(atb x:ℤ)^d:=by
 rcases (show d=0∨d=1∨d=2∨d=3 by omega) with rfl|rfl|rfl|rfl
 all_goals
  simp only[moment,as5,as6,←sum_add_distrib]
  refine sum_congr rfl fun x _=> ?_
  simp only[atb,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  ring
end aaa.Biv
end
end
section
/-! The four width moments via constant-size residue calculations. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
def ata:ℕ→ List (List apW)
 | 0=>[
   [(1,0),(19,0),(16,0)],
   [(2,0),(23,0),(11,0)],
   [(4,0),(25,0),(7,0)],
   [(7,0),(25,0),(4,0)],
   [(11,0),(23,0),(2,0)],
   [(16,0),(19,0),(1,0)]]
 | 1=>[
   [(0,0),(65,0),(245,0),(86,0)],
   [(1,0),(97,0),(244,0),(54,0)],
   [(4,0),(134,0),(227,0),(31,0)],
   [(10,0),(173,0),(197,0),(16,0)],
   [(21,0),(208,0),(160,0),(7,0)],
   [(38,0),(236,0),(119,0),(3,0)]]
 | 2=>[
   [(0,0),(231,0),(2408,0),(2993,0),(488,0)],
   [(1,0),(410,0),(2857,0),(2574,0),(278,0)],
   [(6,0),(672,0),(3203,0),(2096,0),(143,0)],
   [(20,0),(1019,0),(3410,0),(1605,0),(66,0)],
   [(53,0),(1443,0),(3442,0),(1157,0),(25,0)],
   [(116,0),(1922,0),(3299,0),(774,0),(9,0)]]
 | 3=>[
   [(0,0),(935,0),(21805,0),(63501,0),(35053,0),(2906,0)],
   [(1,0),(1919,0),(29469,0),(64505,0),(26812,0),(1494,0)],
   [(10,0),(3612,0),(37805,0),(62609,0),(19479,0),(685,0)],
   [(46,0),(6249,0),(46193,0),(58073,0),(13359,0),(280,0)],
   [(153,0),(10090,0),(53777,0),(51465,0),(8624,0),(91,0)],
   [(404,0),(15262,0),(59829,0),(43477,0),(5201,0),(27,0)]]
 | _=>[]
def atg(d:ℕ):=arf true 6 (ata d)
def as4(d:ℕ):=
 (((atg d).mul (asG d)).sub
  ((moment d).num.mul ((apZ.diff 6 0).pow (d+3+1)))).arx.good
theorem asn(hd:d≤3):as4 d=true∧(ata d).length≤6:=by
 rcases (show d=0∨d=1∨d=2∨d=3 by omega) with rfl|rfl|rfl|rfl<;>decide+kernel
theorem asU(hd:d≤3):
  (atg d).val*geo 6 0^(d+3+1)=(moment d).val:=by
 have he:=apZ.eq (x:=(atg d).mul (asG d))
  (y:=(moment d).num.mul ((apZ.diff 6 0).pow (d+3+1))) (asn hd).1
 rw[apZ.val_mul,apZ.val_mul,(moment d).valid,apZ.val_pow,apZ.ar1,
  mul_right_comm (moment d).val] at he
 have hh:=Frame.asm (asF d) he
 rw[hh,mul_assoc,←mul_pow,mul_comm (1-arl 6 0),aqz Dp,one_pow,mul_one]
def atu(x:apW):=x.1-x.2
theorem atv{x:apW}(h:arR x=(n:ℤ)):atu x=n:=by
 unfold atu
 unfold arR at h
 omega
def asS(d w:ℕ):=atu (arS (d+3) (w/6) (ata d) (w%6))
theorem asT(hd:d≤3)(w:ℕ):
  (∑x∈aru w,atb x^d)=asS d w:=by
 symm
 apply atv
 have hg:=aqv true (by decide:0<6) (d+3) 0 w (asn hd).2
 rw[ite_eq_left rfl] at hg
 change pick w 0 ((atg d).val*geo 6 0^(d+3+1))=_ at hg
 rw[asU hd,as8 hd] at hg
 rw[←hg,Nat.cast_sum]
 simp only[Nat.cast_pow]
end aaa.Biv
end
end
section
/-! Partial fraction certificate for the main series. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
def asJ:List Channel:=[
 ⟨0,2,6,3,[
  [(16,0),(304,0),(256,0)],
  [(32,0),(368,0),(176,0)],
  [(64,0),(400,0),(112,0)],
  [(112,0),(400,0),(64,0)],
  [(176,0),(368,0),(32,0)],
  [(256,0),(304,0),(16,0)]]⟩,
 ⟨0,1,6,4,[
  [(0,22),(0,656),(0,914),(8,0)],
  [(0,48),(0,850),(0,712),(26,0)],
  [(0,104),(0,998),(0,512),(30,0)],
  [(0,194),(0,1088),(0,326),(24,0)],
  [(0,326),(0,1096),(0,178),(16,0)],
  [(0,504),(0,1010),(0,80),(10,0)]]⟩,
 ⟨0,0,6,5,[
  [(6,0),(567,0),(2558,0),(1589,0),(104,0)],
  [(17,0),(855,0),(2698,0),(1205,0),(49,0)],
  [(46,0),(1198,0),(2699,0),(862,0),(19,0)],
  [(101,0),(1580,0),(2561,0),(576,0),(6,0)],
  [(199,0),(1959,0),(2308,0),(357,0),(1,0)],
  [(352,0),(2303,0),(1964,0),(205,0)]]⟩,
 ⟨3,1,3,4,[
  [(0,0),(0,20),(0,44),(0,8)],
  [(0,2),(0,34),(0,34),(0,2)],
  [(0,8),(0,44),(0,20)]]⟩,
 ⟨3,0,3,5,[
  [(0,0),(4,0),(0,37),(0,52),(0,5)],
  [(1,0),(0,1),(0,56),(0,33),(0,1)],
  [(3,0),(0,16),(0,61),(0,16)]]⟩,
 ⟨4,0,2,5,[
  [(0,0),(0,1),(0,4),(0,3)],
  [(0,0),(0,3),(0,4),(0,1)]]⟩]
def asK:List Channel:=[
 ⟨0,2,6,3,[
  [(16,0),(304,0),(256,0)],
  [(32,0),(368,0),(176,0)],
  [(64,0),(400,0),(112,0)],
  [(112,0),(400,0),(64,0)],
  [(176,0),(368,0),(32,0)],
  [(256,0),(304,0),(16,0)]]⟩,
 ⟨0,1,6,4,[
  [(0,18),(0,584),(0,926),(0,56)],
  [(0,40),(0,766),(0,760),(0,18)],
  [(0,88),(0,914),(0,584),(2,0)],
  [(0,166),(0,1016),(0,410),(8,0)],
  [(0,282),(0,1048),(0,262),(8,0)],
  [(0,440),(0,998),(0,152),(6,0)]]⟩,
 ⟨0,0,6,5,[
  [(3,0),(451,0),(2441,0),(1787,0),(142,0)],
  [(10,0),(702,0),(2650,0),(1392,0),(70,0)],
  [(30,0),(1017,0),(2723,0),(1025,0),(29,0)],
  [(70,0),(1384,0),(2654,0),(706,0),(10,0)],
  [(145,0),(1769,0),(2455,0),(453,0),(2,0)],
  [(266,0),(2144,0),(2144,0),(270,0)]]⟩,
 ⟨3,1,3,4,[
  [(0,0),(0,8),(0,50),(0,14)],
  [(0,0),(0,22),(0,46),(0,4)],
  [(0,2),(0,38),(0,32)]]⟩,
 ⟨3,0,6,5,[
  [(0,0),(0,32),(0,744),(0,1616),(0,480),(0,8)],
  [(0,0),(0,67),(0,977),(0,1519),(0,315),(0,2)],
  [(0,0),(0,128),(0,1208),(0,1352),(0,192)],
  [(0,1),(0,225),(0,1403),(0,1147),(0,104)],
  [(0,4),(0,360),(0,1552),(0,912),(0,52)],
  [(0,12),(0,537),(0,1625),(0,683),(0,23)]]⟩,
 ⟨4,0,2,5,[
  [(0,0),(0,0),(0,2),(0,6)],
  [(0,0),(0,0),(0,6),(0,2)]]⟩]
def asL:List Channel:=[
 ⟨0,2,6,3,[
  [(16,0),(304,0),(256,0)],
  [(32,0),(368,0),(176,0)],
  [(64,0),(400,0),(112,0)],
  [(112,0),(400,0),(64,0)],
  [(176,0),(368,0),(32,0)],
  [(256,0),(304,0),(16,0)]]⟩,
 ⟨0,1,6,4,[
  [(0,14),(0,512),(0,938),(0,120)],
  [(0,32),(0,682),(0,808),(0,62)],
  [(0,72),(0,830),(0,656),(0,26)],
  [(0,138),(0,944),(0,494),(0,8)],
  [(0,238),(0,1000),(0,346)],
  [(0,376),(0,986),(0,224),(2,0)]]⟩,
 ⟨0,0,6,5,[
  [(1,0),(352,0),(2303,0),(1972,0),(196,0)],
  [(5,0),(568,0),(2569,0),(1580,0),(102,0)],
  [(18,0),(853,0),(2708,0),(1199,0),(46,0)],
  [(46,0),(1199,0),(2708,0),(853,0),(18,0)],
  [(102,0),(1580,0),(2569,0),(568,0),(5,0)],
  [(196,0),(1972,0),(2303,0),(352,0),(1,0)]]⟩,
 ⟨3,1,3,4,[
  [(0,0),(0,2),(0,44),(0,26)],
  [(0,0),(0,10),(0,52),(0,10)],
  [(0,0),(0,26),(0,44),(0,2)]]⟩,
 ⟨3,0,3,5,[
  [(0,0),(0,1),(0,25),(0,52),(0,12)],
  [(0,0),(0,4),(0,41),(0,41),(0,4)],
  [(0,0),(0,12),(0,52),(0,25),(0,1)]]⟩,
 ⟨4,0,6,5,[
  [(0,0),(0,6),(0,336),(0,1107),(0,480),(0,15)],
  [(0,0),(0,15),(0,480),(0,1107),(0,336),(0,6)],
  [(0,0),(0,37),(0,635),(0,1050),(0,221),(0,1)],
  [(0,0),(0,72),(0,801),(0,936),(0,135)],
  [(0,0),(0,135),(0,936),(0,801),(0,72)],
  [(0,1),(0,221),(0,1050),(0,635),(0,37)]]⟩]
def asM:List Channel:=[
 ⟨0,2,6,3,[
  [(16,0),(304,0),(256,0)],
  [(32,0),(368,0),(176,0)],
  [(64,0),(400,0),(112,0)],
  [(112,0),(400,0),(64,0)],
  [(176,0),(368,0),(32,0)],
  [(256,0),(304,0),(16,0)]]⟩,
 ⟨0,1,6,4,[
  [(0,10),(0,440),(0,950),(0,184)],
  [(0,24),(0,598),(0,856),(0,106)],
  [(0,56),(0,746),(0,728),(0,54)],
  [(0,110),(0,872),(0,578),(0,24)],
  [(0,194),(0,952),(0,430),(0,8)],
  [(0,312),(0,974),(0,296),(0,2)]]⟩,
 ⟨0,0,6,5,[
  [(0,0),(270,0),(2144,0),(2144,0),(266,0)],
  [(2,0),(453,0),(2455,0),(1769,0),(145,0)],
  [(10,0),(706,0),(2654,0),(1384,0),(70,0)],
  [(29,0),(1025,0),(2723,0),(1017,0),(30,0)],
  [(70,0),(1392,0),(2650,0),(702,0),(10,0)],
  [(142,0),(1787,0),(2441,0),(451,0),(3,0)]]⟩,
 ⟨3,1,3,4,[
  [(0,0),(0,0),(0,32),(0,38),(0,2)],
  [(0,0),(0,4),(0,46),(0,22)],
  [(0,0),(0,14),(0,50),(0,8)]]⟩,
 ⟨3,0,6,5,[
  [(0,0),(0,23),(0,683),(0,1625),(0,537),(0,12)],
  [(0,0),(0,52),(0,912),(0,1552),(0,360),(0,4)],
  [(0,0),(0,104),(0,1147),(0,1403),(0,225),(0,1)],
  [(0,0),(0,192),(0,1352),(0,1208),(0,128)],
  [(0,2),(0,315),(0,1519),(0,977),(0,67)],
  [(0,8),(0,480),(0,1616),(0,744),(0,32)]]⟩,
 ⟨4,0,2,5,[
  [(0,0),(0,0),(0,0),(0,2),(0,6)],
  [(0,0),(0,0),(0,0),(0,6),(0,2)]]⟩]
def asN:asa
 | 0=>asJ
 | 1=>asK
 | 2=>asL
 | 3=>asM
 | _=>[]
theorem asP:asI.valid asN aqh=true:=by decide+kernel
theorem asO:asI.as3 asN aqI=true:=by decide+kernel
end aaa.Biv
end
end
section
/-! Partial fraction certificate for the tail series. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
def atl:List Channel:=[
 ⟨0,0,4,5,[
  [(0,0),(11,0),(75,0),(41,0),(1,0)],
  [(0,0),(24,0),(80,0),(24,0)],
  [(1,0),(41,0),(75,0),(11,0)],
  [(4,0),(60,0),(60,0),(4,0)]]⟩,
 ⟨3,0,10,5,[
  [(0,0),(0,549),(0,10804),(0,21894),(0,6604),(0,149)],
  [(0,0),(0,853),(0,12663),(0,21193),(0,5213),(0,78)],
  [(0,0),(0,1277),(0,14532),(0,20142),(0,4012),(0,37)],
  [(0,2),(0,1842),(0,16347),(0,18787),(0,3007),(0,15)],
  [(0,8),(0,2573),(0,18028),(0,17198),(0,2188),(0,5)],
  [(0,23),(0,3484),(0,19509),(0,15439),(0,1544),(0,1)],
  [(0,53),(0,4588),(0,20718),(0,13588),(0,1053)],
  [(0,107),(0,5887),(0,21597),(0,11717),(0,692)],
  [(0,197),(0,7372),(0,22102),(0,9892),(0,437)],
  [(0,338),(0,9023),(0,22203),(0,8173),(0,263)]]⟩,
 ⟨4,0,20,5,[
  [(0,0),(6934,0),(165864,0),(396404,0),(145864,0),(4934,0)],
  [(0,0),(8797,0),(181537,0),(394307,0),(131587,0),(3772,0)],
  [(0,0),(11039,0),(197644,0),(390434,0),(118044,0),(2839,0)],
  [(1,0),(13711,0),(214061,0),(384841,0),(105286,0),(2100,0)],
  [(3,0),(16871,0),(230646,0),(377606,0),(93351,0),(1523,0)],
  [(9,0),(20569,0),(247259,0),(368819,0),(82264,0),(1080,0)],
  [(21,0),(24862,0),(263742,0),(358592,0),(72037,0),(746,0)],
  [(44,0),(29799,0),(279939,0),(347049,0),(62669,0),(500,0)],
  [(83,0),(35431,0),(295686,0),(334326,0),(54151,0),(323,0)],
  [(146,0),(41801,0),(310821,0),(320571,0),(46461,0),(200,0)],
  [(242,0),(48949,0),(325184,0),(305934,0),(39574,0),(117,0)],
  [(383,0),(56907,0),(338617,0),(290577,0),(33452,0),(64,0)],
  [(582,0),(65704,0),(350964,0),(274664,0),(28054,0),(32,0)],
  [(857,0),(75351,0),(362091,0),(258351,0),(23336,0),(14,0)],
  [(1226,0),(85861,0),(371856,0),(241806,0),(19246,0),(5,0)],
  [(1713,0),(97224,0),(380149,0),(225179,0),(15734,0),(1,0)],
  [(2342,0),(109432,0),(386852,0),(208632,0),(12742,0)],
  [(3144,0),(122449,0),(391889,0),(192299,0),(10219,0)],
  [(4151,0),(136236,0),(395186,0),(176316,0),(8111,0)],
  [(5401,0),(150731,0),(396701,0),(160801,0),(6366,0)]]⟩,
 ⟨8,0,20,5,[
  [(0,0),(0,3772),(0,131587),(0,394307),(0,181537),(0,8797)],
  [(0,0),(0,4934),(0,145864),(0,396404),(0,165864),(0,6934)],
  [(0,0),(0,6366),(0,160801),(0,396701),(0,150731),(0,5401)],
  [(0,0),(0,8111),(0,176316),(0,395186),(0,136236),(0,4151)],
  [(0,0),(0,10219),(0,192299),(0,391889),(0,122449),(0,3144)],
  [(0,0),(0,12742),(0,208632),(0,386852),(0,109432),(0,2342)],
  [(0,1),(0,15734),(0,225179),(0,380149),(0,97224),(0,1713)],
  [(0,5),(0,19246),(0,241806),(0,371856),(0,85861),(0,1226)],
  [(0,14),(0,23336),(0,258351),(0,362091),(0,75351),(0,857)],
  [(0,32),(0,28054),(0,274664),(0,350964),(0,65704),(0,582)],
  [(0,64),(0,33452),(0,290577),(0,338617),(0,56907),(0,383)],
  [(0,117),(0,39574),(0,305934),(0,325184),(0,48949),(0,242)],
  [(0,200),(0,46461),(0,320571),(0,310821),(0,41801),(0,146)],
  [(0,323),(0,54151),(0,334326),(0,295686),(0,35431),(0,83)],
  [(0,500),(0,62669),(0,347049),(0,279939),(0,29799),(0,44)],
  [(0,746),(0,72037),(0,358592),(0,263742),(0,24862),(0,21)],
  [(0,1080),(0,82264),(0,368819),(0,247259),(0,20569),(0,9)],
  [(0,1523),(0,93351),(0,377606),(0,230646),(0,16871),(0,3)],
  [(0,2100),(0,105286),(0,384841),(0,214061),(0,13711),(0,1)],
  [(0,2839),(0,118044),(0,390434),(0,197644),(0,11039)]]⟩,
 ⟨9,0,10,5,[
  [(0,0),(78,0),(5213,0),(21193,0),(12663,0),(853,0)],
  [(0,0),(149,0),(6604,0),(21894,0),(10804,0),(549,0)],
  [(0,0),(263,0),(8173,0),(22203,0),(9023,0),(338,0)],
  [(0,0),(437,0),(9892,0),(22102,0),(7372,0),(197,0)],
  [(0,0),(692,0),(11717,0),(21597,0),(5887,0),(107,0)],
  [(0,0),(1053,0),(13588,0),(20718,0),(4588,0),(53,0)],
  [(1,0),(1544,0),(15439,0),(19509,0),(3484,0),(23,0)],
  [(5,0),(2188,0),(17198,0),(18028,0),(2573,0),(8,0)],
  [(15,0),(3007,0),(18787,0),(16347,0),(1842,0),(2,0)],
  [(37,0),(4012,0),(20142,0),(14532,0),(1277,0)]]⟩,
 ⟨12,0,4,5,[
  [(0,0),(0,0),(0,0),(0,24),(0,80),(0,24)],
  [(0,0),(0,0),(0,1),(0,41),(0,75),(0,11)],
  [(0,0),(0,0),(0,4),(0,60),(0,60),(0,4)],
  [(0,0),(0,0),(0,11),(0,75),(0,41),(0,1)]]⟩]
def atm:List Channel:=[
 ⟨0,0,4,5,[
  [(0,0),(11,0),(75,0),(41,0),(1,0)],
  [(0,0),(24,0),(80,0),(24,0)],
  [(1,0),(41,0),(75,0),(11,0)],
  [(4,0),(60,0),(60,0),(4,0)]]⟩,
 ⟨3,0,10,5,[
  [(0,0),(0,437),(0,9892),(0,22102),(0,7372),(0,197)],
  [(0,0),(0,692),(0,11717),(0,21597),(0,5887),(0,107)],
  [(0,0),(0,1053),(0,13588),(0,20718),(0,4588),(0,53)],
  [(0,1),(0,1544),(0,15439),(0,19509),(0,3484),(0,23)],
  [(0,5),(0,2188),(0,17198),(0,18028),(0,2573),(0,8)],
  [(0,15),(0,3007),(0,18787),(0,16347),(0,1842),(0,2)],
  [(0,37),(0,4012),(0,20142),(0,14532),(0,1277)],
  [(0,78),(0,5213),(0,21193),(0,12663),(0,853)],
  [(0,149),(0,6604),(0,21894),(0,10804),(0,549)],
  [(0,263),(0,8173),(0,22203),(0,9023),(0,338)]]⟩,
 ⟨4,0,20,5,[
  [(0,0),(5867,0),(155732,0),(396802,0),(155732,0),(5867,0)],
  [(0,0),(7504,0),(171059,0),(395899,0),(141009,0),(4529,0)],
  [(0,0),(9486,0),(186896,0),(393196,0),(126976,0),(3446,0)],
  [(0,0),(11866,0),(203121,0),(388741,0),(113691,0),(2581,0)],
  [(1,0),(14694,0),(219614,0),(382584,0),(101209,0),(1898,0)],
  [(4,0),(18027,0),(236227,0),(374817,0),(89557,0),(1368,0)],
  [(11,0),(21919,0),(252814,0),(365534,0),(78759,0),(963,0)],
  [(26,0),(26421,0),(269221,0),(354851,0),(68821,0),(660,0)],
  [(53,0),(31586,0),(285286,0),(342896,0),(59741,0),(438,0)],
  [(99,0),(37459,0),(300849,0),(329809,0),(51504,0),(280,0)],
  [(171,0),(44087,0),(315742,0),(315742,0),(44087,0),(171,0)],
  [(280,0),(51504,0),(329809,0),(300849,0),(37459,0),(99,0)],
  [(438,0),(59741,0),(342896,0),(285286,0),(31586,0),(53,0)],
  [(660,0),(68821,0),(354851,0),(269221,0),(26421,0),(26,0)],
  [(963,0),(78759,0),(365534,0),(252814,0),(21919,0),(11,0)],
  [(1368,0),(89557,0),(374817,0),(236227,0),(18027,0),(4,0)],
  [(1898,0),(101209,0),(382584,0),(219614,0),(14694,0),(1,0)],
  [(2581,0),(113691,0),(388741,0),(203121,0),(11866,0)],
  [(3446,0),(126976,0),(393196,0),(186896,0),(9486,0)],
  [(4529,0),(141009,0),(395899,0),(171059,0),(7504,0)]]⟩,
 ⟨8,0,20,5,[
  [(0,0),(0,2581),(0,113691),(0,388741),(0,203121),(0,11866)],
  [(0,0),(0,3446),(0,126976),(0,393196),(0,186896),(0,9486)],
  [(0,0),(0,4529),(0,141009),(0,395899),(0,171059),(0,7504)],
  [(0,0),(0,5867),(0,155732),(0,396802),(0,155732),(0,5867)],
  [(0,0),(0,7504),(0,171059),(0,395899),(0,141009),(0,4529)],
  [(0,0),(0,9486),(0,186896),(0,393196),(0,126976),(0,3446)],
  [(0,0),(0,11866),(0,203121),(0,388741),(0,113691),(0,2581)],
  [(0,1),(0,14694),(0,219614),(0,382584),(0,101209),(0,1898)],
  [(0,4),(0,18027),(0,236227),(0,374817),(0,89557),(0,1368)],
  [(0,11),(0,21919),(0,252814),(0,365534),(0,78759),(0,963)],
  [(0,26),(0,26421),(0,269221),(0,354851),(0,68821),(0,660)],
  [(0,53),(0,31586),(0,285286),(0,342896),(0,59741),(0,438)],
  [(0,99),(0,37459),(0,300849),(0,329809),(0,51504),(0,280)],
  [(0,171),(0,44087),(0,315742),(0,315742),(0,44087),(0,171)],
  [(0,280),(0,51504),(0,329809),(0,300849),(0,37459),(0,99)],
  [(0,438),(0,59741),(0,342896),(0,285286),(0,31586),(0,53)],
  [(0,660),(0,68821),(0,354851),(0,269221),(0,26421),(0,26)],
  [(0,963),(0,78759),(0,365534),(0,252814),(0,21919),(0,11)],
  [(0,1368),(0,89557),(0,374817),(0,236227),(0,18027),(0,4)],
  [(0,1898),(0,101209),(0,382584),(0,219614),(0,14694),(0,1)]]⟩,
 ⟨9,0,10,5,[
  [(0,0),(23,0),(3484,0),(19509,0),(15439,0),(1544,0),(1,0)],
  [(0,0),(53,0),(4588,0),(20718,0),(13588,0),(1053,0)],
  [(0,0),(107,0),(5887,0),(21597,0),(11717,0),(692,0)],
  [(0,0),(197,0),(7372,0),(22102,0),(9892,0),(437,0)],
  [(0,0),(338,0),(9023,0),(22203,0),(8173,0),(263,0)],
  [(0,0),(549,0),(10804,0),(21894,0),(6604,0),(149,0)],
  [(0,0),(853,0),(12663,0),(21193,0),(5213,0),(78,0)],
  [(0,0),(1277,0),(14532,0),(20142,0),(4012,0),(37,0)],
  [(2,0),(1842,0),(16347,0),(18787,0),(3007,0),(15,0)],
  [(8,0),(2573,0),(18028,0),(17198,0),(2188,0),(5,0)]]⟩,
 ⟨12,0,4,5,[
  [(0,0),(0,0),(0,0),(0,4),(0,60),(0,60),(0,4)],
  [(0,0),(0,0),(0,0),(0,11),(0,75),(0,41),(0,1)],
  [(0,0),(0,0),(0,0),(0,24),(0,80),(0,24)],
  [(0,0),(0,0),(0,1),(0,41),(0,75),(0,11)]]⟩]
def atn:List Channel:=[
 ⟨0,0,4,5,[
  [(0,0),(11,0),(75,0),(41,0),(1,0)],
  [(0,0),(24,0),(80,0),(24,0)],
  [(1,0),(41,0),(75,0),(11,0)],
  [(4,0),(60,0),(60,0),(4,0)]]⟩,
 ⟨3,0,10,5,[
  [(0,0),(0,338),(0,9023),(0,22203),(0,8173),(0,263)],
  [(0,0),(0,549),(0,10804),(0,21894),(0,6604),(0,149)],
  [(0,0),(0,853),(0,12663),(0,21193),(0,5213),(0,78)],
  [(0,0),(0,1277),(0,14532),(0,20142),(0,4012),(0,37)],
  [(0,2),(0,1842),(0,16347),(0,18787),(0,3007),(0,15)],
  [(0,8),(0,2573),(0,18028),(0,17198),(0,2188),(0,5)],
  [(0,23),(0,3484),(0,19509),(0,15439),(0,1544),(0,1)],
  [(0,53),(0,4588),(0,20718),(0,13588),(0,1053)],
  [(0,107),(0,5887),(0,21597),(0,11717),(0,692)],
  [(0,197),(0,7372),(0,22102),(0,9892),(0,437)]]⟩,
 ⟨4,0,20,5,[
  [(0,0),(4934,0),(145864,0),(396404,0),(165864,0),(6934,0)],
  [(0,0),(6366,0),(160801,0),(396701,0),(150731,0),(5401,0)],
  [(0,0),(8111,0),(176316,0),(395186,0),(136236,0),(4151,0)],
  [(0,0),(10219,0),(192299,0),(391889,0),(122449,0),(3144,0)],
  [(0,0),(12742,0),(208632,0),(386852,0),(109432,0),(2342,0)],
  [(1,0),(15734,0),(225179,0),(380149,0),(97224,0),(1713,0)],
  [(5,0),(19246,0),(241806,0),(371856,0),(85861,0),(1226,0)],
  [(14,0),(23336,0),(258351,0),(362091,0),(75351,0),(857,0)],
  [(32,0),(28054,0),(274664,0),(350964,0),(65704,0),(582,0)],
  [(64,0),(33452,0),(290577,0),(338617,0),(56907,0),(383,0)],
  [(117,0),(39574,0),(305934,0),(325184,0),(48949,0),(242,0)],
  [(200,0),(46461,0),(320571,0),(310821,0),(41801,0),(146,0)],
  [(323,0),(54151,0),(334326,0),(295686,0),(35431,0),(83,0)],
  [(500,0),(62669,0),(347049,0),(279939,0),(29799,0),(44,0)],
  [(746,0),(72037,0),(358592,0),(263742,0),(24862,0),(21,0)],
  [(1080,0),(82264,0),(368819,0),(247259,0),(20569,0),(9,0)],
  [(1523,0),(93351,0),(377606,0),(230646,0),(16871,0),(3,0)],
  [(2100,0),(105286,0),(384841,0),(214061,0),(13711,0),(1,0)],
  [(2839,0),(118044,0),(390434,0),(197644,0),(11039,0)],
  [(3772,0),(131587,0),(394307,0),(181537,0),(8797,0)]]⟩,
 ⟨8,0,20,5,[
  [(0,0),(0,1713),(0,97224),(0,380149),(0,225179),(0,15734),(0,1)],
  [(0,0),(0,2342),(0,109432),(0,386852),(0,208632),(0,12742)],
  [(0,0),(0,3144),(0,122449),(0,391889),(0,192299),(0,10219)],
  [(0,0),(0,4151),(0,136236),(0,395186),(0,176316),(0,8111)],
  [(0,0),(0,5401),(0,150731),(0,396701),(0,160801),(0,6366)],
  [(0,0),(0,6934),(0,165864),(0,396404),(0,145864),(0,4934)],
  [(0,0),(0,8797),(0,181537),(0,394307),(0,131587),(0,3772)],
  [(0,0),(0,11039),(0,197644),(0,390434),(0,118044),(0,2839)],
  [(0,1),(0,13711),(0,214061),(0,384841),(0,105286),(0,2100)],
  [(0,3),(0,16871),(0,230646),(0,377606),(0,93351),(0,1523)],
  [(0,9),(0,20569),(0,247259),(0,368819),(0,82264),(0,1080)],
  [(0,21),(0,24862),(0,263742),(0,358592),(0,72037),(0,746)],
  [(0,44),(0,29799),(0,279939),(0,347049),(0,62669),(0,500)],
  [(0,83),(0,35431),(0,295686),(0,334326),(0,54151),(0,323)],
  [(0,146),(0,41801),(0,310821),(0,320571),(0,46461),(0,200)],
  [(0,242),(0,48949),(0,325184),(0,305934),(0,39574),(0,117)],
  [(0,383),(0,56907),(0,338617),(0,290577),(0,33452),(0,64)],
  [(0,582),(0,65704),(0,350964),(0,274664),(0,28054),(0,32)],
  [(0,857),(0,75351),(0,362091),(0,258351),(0,23336),(0,14)],
  [(0,1226),(0,85861),(0,371856),(0,241806),(0,19246),(0,5)]]⟩,
 ⟨9,0,10,5,[
  [(0,0),(5,0),(2188,0),(17198,0),(18028,0),(2573,0),(8,0)],
  [(0,0),(15,0),(3007,0),(18787,0),(16347,0),(1842,0),(2,0)],
  [(0,0),(37,0),(4012,0),(20142,0),(14532,0),(1277,0)],
  [(0,0),(78,0),(5213,0),(21193,0),(12663,0),(853,0)],
  [(0,0),(149,0),(6604,0),(21894,0),(10804,0),(549,0)],
  [(0,0),(263,0),(8173,0),(22203,0),(9023,0),(338,0)],
  [(0,0),(437,0),(9892,0),(22102,0),(7372,0),(197,0)],
  [(0,0),(692,0),(11717,0),(21597,0),(5887,0),(107,0)],
  [(0,0),(1053,0),(13588,0),(20718,0),(4588,0),(53,0)],
  [(1,0),(1544,0),(15439,0),(19509,0),(3484,0),(23,0)]]⟩,
 ⟨12,0,4,5,[
  [(0,0),(0,0),(0,0),(0,0),(0,24),(0,80),(0,24)],
  [(0,0),(0,0),(0,0),(0,1),(0,41),(0,75),(0,11)],
  [(0,0),(0,0),(0,0),(0,4),(0,60),(0,60),(0,4)],
  [(0,0),(0,0),(0,0),(0,11),(0,75),(0,41),(0,1)]]⟩]
def ato:List Channel:=[
 ⟨0,0,4,5,[
  [(0,0),(11,0),(75,0),(41,0),(1,0)],
  [(0,0),(24,0),(80,0),(24,0)],
  [(1,0),(41,0),(75,0),(11,0)],
  [(4,0),(60,0),(60,0),(4,0)]]⟩,
 ⟨3,0,10,5,[
  [(0,0),(0,263),(0,8173),(0,22203),(0,9023),(0,338)],
  [(0,0),(0,437),(0,9892),(0,22102),(0,7372),(0,197)],
  [(0,0),(0,692),(0,11717),(0,21597),(0,5887),(0,107)],
  [(0,0),(0,1053),(0,13588),(0,20718),(0,4588),(0,53)],
  [(0,1),(0,1544),(0,15439),(0,19509),(0,3484),(0,23)],
  [(0,5),(0,2188),(0,17198),(0,18028),(0,2573),(0,8)],
  [(0,15),(0,3007),(0,18787),(0,16347),(0,1842),(0,2)],
  [(0,37),(0,4012),(0,20142),(0,14532),(0,1277)],
  [(0,78),(0,5213),(0,21193),(0,12663),(0,853)],
  [(0,149),(0,6604),(0,21894),(0,10804),(0,549)]]⟩,
 ⟨4,0,20,5,[
  [(0,0),(4151,0),(136236,0),(395186,0),(176316,0),(8111,0)],
  [(0,0),(5401,0),(150731,0),(396701,0),(160801,0),(6366,0)],
  [(0,0),(6934,0),(165864,0),(396404,0),(145864,0),(4934,0)],
  [(0,0),(8797,0),(181537,0),(394307,0),(131587,0),(3772,0)],
  [(0,0),(11039,0),(197644,0),(390434,0),(118044,0),(2839,0)],
  [(1,0),(13711,0),(214061,0),(384841,0),(105286,0),(2100,0)],
  [(3,0),(16871,0),(230646,0),(377606,0),(93351,0),(1523,0)],
  [(9,0),(20569,0),(247259,0),(368819,0),(82264,0),(1080,0)],
  [(21,0),(24862,0),(263742,0),(358592,0),(72037,0),(746,0)],
  [(44,0),(29799,0),(279939,0),(347049,0),(62669,0),(500,0)],
  [(83,0),(35431,0),(295686,0),(334326,0),(54151,0),(323,0)],
  [(146,0),(41801,0),(310821,0),(320571,0),(46461,0),(200,0)],
  [(242,0),(48949,0),(325184,0),(305934,0),(39574,0),(117,0)],
  [(383,0),(56907,0),(338617,0),(290577,0),(33452,0),(64,0)],
  [(582,0),(65704,0),(350964,0),(274664,0),(28054,0),(32,0)],
  [(857,0),(75351,0),(362091,0),(258351,0),(23336,0),(14,0)],
  [(1226,0),(85861,0),(371856,0),(241806,0),(19246,0),(5,0)],
  [(1713,0),(97224,0),(380149,0),(225179,0),(15734,0),(1,0)],
  [(2342,0),(109432,0),(386852,0),(208632,0),(12742,0)],
  [(3144,0),(122449,0),(391889,0),(192299,0),(10219,0)]]⟩,
 ⟨8,0,20,5,[
  [(0,0),(0,1080),(0,82264),(0,368819),(0,247259),(0,20569),(0,9)],
  [(0,0),(0,1523),(0,93351),(0,377606),(0,230646),(0,16871),(0,3)],
  [(0,0),(0,2100),(0,105286),(0,384841),(0,214061),(0,13711),(0,1)],
  [(0,0),(0,2839),(0,118044),(0,390434),(0,197644),(0,11039)],
  [(0,0),(0,3772),(0,131587),(0,394307),(0,181537),(0,8797)],
  [(0,0),(0,4934),(0,145864),(0,396404),(0,165864),(0,6934)],
  [(0,0),(0,6366),(0,160801),(0,396701),(0,150731),(0,5401)],
  [(0,0),(0,8111),(0,176316),(0,395186),(0,136236),(0,4151)],
  [(0,0),(0,10219),(0,192299),(0,391889),(0,122449),(0,3144)],
  [(0,0),(0,12742),(0,208632),(0,386852),(0,109432),(0,2342)],
  [(0,1),(0,15734),(0,225179),(0,380149),(0,97224),(0,1713)],
  [(0,5),(0,19246),(0,241806),(0,371856),(0,85861),(0,1226)],
  [(0,14),(0,23336),(0,258351),(0,362091),(0,75351),(0,857)],
  [(0,32),(0,28054),(0,274664),(0,350964),(0,65704),(0,582)],
  [(0,64),(0,33452),(0,290577),(0,338617),(0,56907),(0,383)],
  [(0,117),(0,39574),(0,305934),(0,325184),(0,48949),(0,242)],
  [(0,200),(0,46461),(0,320571),(0,310821),(0,41801),(0,146)],
  [(0,323),(0,54151),(0,334326),(0,295686),(0,35431),(0,83)],
  [(0,500),(0,62669),(0,347049),(0,279939),(0,29799),(0,44)],
  [(0,746),(0,72037),(0,358592),(0,263742),(0,24862),(0,21)]]⟩,
 ⟨9,0,10,5,[
  [(0,0),(0,0),(1277,0),(14532,0),(20142,0),(4012,0),(37,0)],
  [(0,0),(2,0),(1842,0),(16347,0),(18787,0),(3007,0),(15,0)],
  [(0,0),(8,0),(2573,0),(18028,0),(17198,0),(2188,0),(5,0)],
  [(0,0),(23,0),(3484,0),(19509,0),(15439,0),(1544,0),(1,0)],
  [(0,0),(53,0),(4588,0),(20718,0),(13588,0),(1053,0)],
  [(0,0),(107,0),(5887,0),(21597,0),(11717,0),(692,0)],
  [(0,0),(197,0),(7372,0),(22102,0),(9892,0),(437,0)],
  [(0,0),(338,0),(9023,0),(22203,0),(8173,0),(263,0)],
  [(0,0),(549,0),(10804,0),(21894,0),(6604,0),(149,0)],
  [(0,0),(853,0),(12663,0),(21193,0),(5213,0),(78,0)]]⟩,
 ⟨12,0,4,5,[
  [(0,0),(0,0),(0,0),(0,0),(0,4),(0,60),(0,60),(0,4)],
  [(0,0),(0,0),(0,0),(0,0),(0,11),(0,75),(0,41),(0,1)],
  [(0,0),(0,0),(0,0),(0,0),(0,24),(0,80),(0,24)],
  [(0,0),(0,0),(0,0),(0,1),(0,41),(0,75),(0,11)]]⟩]
def atp:List Channel:=[
 ⟨0,0,4,5,[
  [(0,0),(11,0),(75,0),(41,0),(1,0)],
  [(0,0),(24,0),(80,0),(24,0)],
  [(1,0),(41,0),(75,0),(11,0)],
  [(4,0),(60,0),(60,0),(4,0)]]⟩,
 ⟨3,0,10,5,[
  [(0,0),(0,197),(0,7372),(0,22102),(0,9892),(0,437)],
  [(0,0),(0,338),(0,9023),(0,22203),(0,8173),(0,263)],
  [(0,0),(0,549),(0,10804),(0,21894),(0,6604),(0,149)],
  [(0,0),(0,853),(0,12663),(0,21193),(0,5213),(0,78)],
  [(0,0),(0,1277),(0,14532),(0,20142),(0,4012),(0,37)],
  [(0,2),(0,1842),(0,16347),(0,18787),(0,3007),(0,15)],
  [(0,8),(0,2573),(0,18028),(0,17198),(0,2188),(0,5)],
  [(0,23),(0,3484),(0,19509),(0,15439),(0,1544),(0,1)],
  [(0,53),(0,4588),(0,20718),(0,13588),(0,1053)],
  [(0,107),(0,5887),(0,21597),(0,11717),(0,692)]]⟩,
 ⟨4,0,20,5,[
  [(0,0),(3446,0),(126976,0),(393196,0),(186896,0),(9486,0)],
  [(0,0),(4529,0),(141009,0),(395899,0),(171059,0),(7504,0)],
  [(0,0),(5867,0),(155732,0),(396802,0),(155732,0),(5867,0)],
  [(0,0),(7504,0),(171059,0),(395899,0),(141009,0),(4529,0)],
  [(0,0),(9486,0),(186896,0),(393196,0),(126976,0),(3446,0)],
  [(0,0),(11866,0),(203121,0),(388741,0),(113691,0),(2581,0)],
  [(1,0),(14694,0),(219614,0),(382584,0),(101209,0),(1898,0)],
  [(4,0),(18027,0),(236227,0),(374817,0),(89557,0),(1368,0)],
  [(11,0),(21919,0),(252814,0),(365534,0),(78759,0),(963,0)],
  [(26,0),(26421,0),(269221,0),(354851,0),(68821,0),(660,0)],
  [(53,0),(31586,0),(285286,0),(342896,0),(59741,0),(438,0)],
  [(99,0),(37459,0),(300849,0),(329809,0),(51504,0),(280,0)],
  [(171,0),(44087,0),(315742,0),(315742,0),(44087,0),(171,0)],
  [(280,0),(51504,0),(329809,0),(300849,0),(37459,0),(99,0)],
  [(438,0),(59741,0),(342896,0),(285286,0),(31586,0),(53,0)],
  [(660,0),(68821,0),(354851,0),(269221,0),(26421,0),(26,0)],
  [(963,0),(78759,0),(365534,0),(252814,0),(21919,0),(11,0)],
  [(1368,0),(89557,0),(374817,0),(236227,0),(18027,0),(4,0)],
  [(1898,0),(101209,0),(382584,0),(219614,0),(14694,0),(1,0)],
  [(2581,0),(113691,0),(388741,0),(203121,0),(11866,0)]]⟩,
 ⟨8,0,20,5,[
  [(0,0),(0,660),(0,68821),(0,354851),(0,269221),(0,26421),(0,26)],
  [(0,0),(0,963),(0,78759),(0,365534),(0,252814),(0,21919),(0,11)],
  [(0,0),(0,1368),(0,89557),(0,374817),(0,236227),(0,18027),(0,4)],
  [(0,0),(0,1898),(0,101209),(0,382584),(0,219614),(0,14694),(0,1)],
  [(0,0),(0,2581),(0,113691),(0,388741),(0,203121),(0,11866)],
  [(0,0),(0,3446),(0,126976),(0,393196),(0,186896),(0,9486)],
  [(0,0),(0,4529),(0,141009),(0,395899),(0,171059),(0,7504)],
  [(0,0),(0,5867),(0,155732),(0,396802),(0,155732),(0,5867)],
  [(0,0),(0,7504),(0,171059),(0,395899),(0,141009),(0,4529)],
  [(0,0),(0,9486),(0,186896),(0,393196),(0,126976),(0,3446)],
  [(0,0),(0,11866),(0,203121),(0,388741),(0,113691),(0,2581)],
  [(0,1),(0,14694),(0,219614),(0,382584),(0,101209),(0,1898)],
  [(0,4),(0,18027),(0,236227),(0,374817),(0,89557),(0,1368)],
  [(0,11),(0,21919),(0,252814),(0,365534),(0,78759),(0,963)],
  [(0,26),(0,26421),(0,269221),(0,354851),(0,68821),(0,660)],
  [(0,53),(0,31586),(0,285286),(0,342896),(0,59741),(0,438)],
  [(0,99),(0,37459),(0,300849),(0,329809),(0,51504),(0,280)],
  [(0,171),(0,44087),(0,315742),(0,315742),(0,44087),(0,171)],
  [(0,280),(0,51504),(0,329809),(0,300849),(0,37459),(0,99)],
  [(0,438),(0,59741),(0,342896),(0,285286),(0,31586),(0,53)]]⟩,
 ⟨9,0,10,5,[
  [(0,0),(0,0),(692,0),(11717,0),(21597,0),(5887,0),(107,0)],
  [(0,0),(0,0),(1053,0),(13588,0),(20718,0),(4588,0),(53,0)],
  [(0,0),(1,0),(1544,0),(15439,0),(19509,0),(3484,0),(23,0)],
  [(0,0),(5,0),(2188,0),(17198,0),(18028,0),(2573,0),(8,0)],
  [(0,0),(15,0),(3007,0),(18787,0),(16347,0),(1842,0),(2,0)],
  [(0,0),(37,0),(4012,0),(20142,0),(14532,0),(1277,0)],
  [(0,0),(78,0),(5213,0),(21193,0),(12663,0),(853,0)],
  [(0,0),(149,0),(6604,0),(21894,0),(10804,0),(549,0)],
  [(0,0),(263,0),(8173,0),(22203,0),(9023,0),(338,0)],
  [(0,0),(437,0),(9892,0),(22102,0),(7372,0),(197,0)]]⟩,
 ⟨12,0,4,5,[
  [(0,0),(0,0),(0,0),(0,0),(0,0),(0,24),(0,80),(0,24)],
  [(0,0),(0,0),(0,0),(0,0),(0,1),(0,41),(0,75),(0,11)],
  [(0,0),(0,0),(0,0),(0,0),(0,4),(0,60),(0,60),(0,4)],
  [(0,0),(0,0),(0,0),(0,0),(0,11),(0,75),(0,41),(0,1)]]⟩]
def atq:List Channel:=[
 ⟨0,0,4,5,[
  [(0,0),(11,0),(75,0),(41,0),(1,0)],
  [(0,0),(24,0),(80,0),(24,0)],
  [(1,0),(41,0),(75,0),(11,0)],
  [(4,0),(60,0),(60,0),(4,0)]]⟩,
 ⟨3,0,10,5,[
  [(0,0),(0,149),(0,6604),(0,21894),(0,10804),(0,549)],
  [(0,0),(0,263),(0,8173),(0,22203),(0,9023),(0,338)],
  [(0,0),(0,437),(0,9892),(0,22102),(0,7372),(0,197)],
  [(0,0),(0,692),(0,11717),(0,21597),(0,5887),(0,107)],
  [(0,0),(0,1053),(0,13588),(0,20718),(0,4588),(0,53)],
  [(0,1),(0,1544),(0,15439),(0,19509),(0,3484),(0,23)],
  [(0,5),(0,2188),(0,17198),(0,18028),(0,2573),(0,8)],
  [(0,15),(0,3007),(0,18787),(0,16347),(0,1842),(0,2)],
  [(0,37),(0,4012),(0,20142),(0,14532),(0,1277)],
  [(0,78),(0,5213),(0,21193),(0,12663),(0,853)]]⟩,
 ⟨4,0,20,5,[
  [(0,0),(2839,0),(118044,0),(390434,0),(197644,0),(11039,0)],
  [(0,0),(3772,0),(131587,0),(394307,0),(181537,0),(8797,0)],
  [(0,0),(4934,0),(145864,0),(396404,0),(165864,0),(6934,0)],
  [(0,0),(6366,0),(160801,0),(396701,0),(150731,0),(5401,0)],
  [(0,0),(8111,0),(176316,0),(395186,0),(136236,0),(4151,0)],
  [(0,0),(10219,0),(192299,0),(391889,0),(122449,0),(3144,0)],
  [(0,0),(12742,0),(208632,0),(386852,0),(109432,0),(2342,0)],
  [(1,0),(15734,0),(225179,0),(380149,0),(97224,0),(1713,0)],
  [(5,0),(19246,0),(241806,0),(371856,0),(85861,0),(1226,0)],
  [(14,0),(23336,0),(258351,0),(362091,0),(75351,0),(857,0)],
  [(32,0),(28054,0),(274664,0),(350964,0),(65704,0),(582,0)],
  [(64,0),(33452,0),(290577,0),(338617,0),(56907,0),(383,0)],
  [(117,0),(39574,0),(305934,0),(325184,0),(48949,0),(242,0)],
  [(200,0),(46461,0),(320571,0),(310821,0),(41801,0),(146,0)],
  [(323,0),(54151,0),(334326,0),(295686,0),(35431,0),(83,0)],
  [(500,0),(62669,0),(347049,0),(279939,0),(29799,0),(44,0)],
  [(746,0),(72037,0),(358592,0),(263742,0),(24862,0),(21,0)],
  [(1080,0),(82264,0),(368819,0),(247259,0),(20569,0),(9,0)],
  [(1523,0),(93351,0),(377606,0),(230646,0),(16871,0),(3,0)],
  [(2100,0),(105286,0),(384841,0),(214061,0),(13711,0),(1,0)]]⟩,
 ⟨8,0,20,5,[
  [(0,0),(0,383),(0,56907),(0,338617),(0,290577),(0,33452),(0,64)],
  [(0,0),(0,582),(0,65704),(0,350964),(0,274664),(0,28054),(0,32)],
  [(0,0),(0,857),(0,75351),(0,362091),(0,258351),(0,23336),(0,14)],
  [(0,0),(0,1226),(0,85861),(0,371856),(0,241806),(0,19246),(0,5)],
  [(0,0),(0,1713),(0,97224),(0,380149),(0,225179),(0,15734),(0,1)],
  [(0,0),(0,2342),(0,109432),(0,386852),(0,208632),(0,12742)],
  [(0,0),(0,3144),(0,122449),(0,391889),(0,192299),(0,10219)],
  [(0,0),(0,4151),(0,136236),(0,395186),(0,176316),(0,8111)],
  [(0,0),(0,5401),(0,150731),(0,396701),(0,160801),(0,6366)],
  [(0,0),(0,6934),(0,165864),(0,396404),(0,145864),(0,4934)],
  [(0,0),(0,8797),(0,181537),(0,394307),(0,131587),(0,3772)],
  [(0,0),(0,11039),(0,197644),(0,390434),(0,118044),(0,2839)],
  [(0,1),(0,13711),(0,214061),(0,384841),(0,105286),(0,2100)],
  [(0,3),(0,16871),(0,230646),(0,377606),(0,93351),(0,1523)],
  [(0,9),(0,20569),(0,247259),(0,368819),(0,82264),(0,1080)],
  [(0,21),(0,24862),(0,263742),(0,358592),(0,72037),(0,746)],
  [(0,44),(0,29799),(0,279939),(0,347049),(0,62669),(0,500)],
  [(0,83),(0,35431),(0,295686),(0,334326),(0,54151),(0,323)],
  [(0,146),(0,41801),(0,310821),(0,320571),(0,46461),(0,200)],
  [(0,242),(0,48949),(0,325184),(0,305934),(0,39574),(0,117)]]⟩,
 ⟨9,0,10,5,[
  [(0,0),(0,0),(338,0),(9023,0),(22203,0),(8173,0),(263,0)],
  [(0,0),(0,0),(549,0),(10804,0),(21894,0),(6604,0),(149,0)],
  [(0,0),(0,0),(853,0),(12663,0),(21193,0),(5213,0),(78,0)],
  [(0,0),(0,0),(1277,0),(14532,0),(20142,0),(4012,0),(37,0)],
  [(0,0),(2,0),(1842,0),(16347,0),(18787,0),(3007,0),(15,0)],
  [(0,0),(8,0),(2573,0),(18028,0),(17198,0),(2188,0),(5,0)],
  [(0,0),(23,0),(3484,0),(19509,0),(15439,0),(1544,0),(1,0)],
  [(0,0),(53,0),(4588,0),(20718,0),(13588,0),(1053,0)],
  [(0,0),(107,0),(5887,0),(21597,0),(11717,0),(692,0)],
  [(0,0),(197,0),(7372,0),(22102,0),(9892,0),(437,0)]]⟩,
 ⟨12,0,4,5,[
  [(0,0),(0,0),(0,0),(0,0),(0,0),(0,4),(0,60),(0,60),(0,4)],
  [(0,0),(0,0),(0,0),(0,0),(0,0),(0,11),(0,75),(0,41),(0,1)],
  [(0,0),(0,0),(0,0),(0,0),(0,0),(0,24),(0,80),(0,24)],
  [(0,0),(0,0),(0,0),(0,0),(0,1),(0,41),(0,75),(0,11)]]⟩]
def atr:asa
 | 0=>atl
 | 1=>atm
 | 2=>atn
 | 3=>ato
 | 4=>atp
 | 5=>atq
 | _=>[]
theorem att:atk.valid atr aqi=true:=by decide+kernel
theorem ats:atk.as3 atr aqJ=true:=by decide+kernel
end aaa.Biv
end
end
section
/-! Allocate the available third-derivative factors among the seven elementary identities. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.asd
open abk.asb Finset
variable{a b c d e f h i j l k m n p q r s t u w x y z:ℕ}
 {R:Type*} [CommRing R]{J:Jet R}
structure ajh(a b c s e k:ℕ):Prop where
 aaK:k≤3*a
 arP:k≤2*a+e
 ati:k≤3*s
 pair:k≤2*s+e
 space:k≤ s+b+c
 atj:k≤ s+b+e
 asH:4*k≤6*s+3*b
 anE:3*k≤4*s+2*b+e
structure asc(a b c s k j n l u:ℕ):Prop where
 value:k=3*j+2*n+l
 used:j+n+l≤a
 asW:u≤k
 aln:k≤ s+u
 ath:u≤2*j+n
 plain:u≤b+c
 asr:u≤b+j
 joint:2*u≤2*j+b+n
theorem slots(h:ajh a b c s e k):
  ∃j n l u,j≤e∧asc a b c s k j n l u:=by
 obtain⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩:=h
 let j:=max (max (k-2*a) (k-2*s)) (max (k-s-b) (3*k-4*s-2*b))
 have hj:j≤e:=by unfold j;omega
 have hg:3*j≤k:=by unfold j;omega
 have ha:k≤2*a+j:=by unfold j;omega
 have hs:k≤2*s+j:=by unfold j;omega
 have hb:k≤ s+b+j:=by unfold j;omega
 have hc:3*k≤4*s+2*b+j:=by unfold j;omega
 let n:=(k-3*j)/2
 let l:=k-3*j-2*n
 let u:=k-s
 refine⟨j,n,l,u,hj,?_⟩
 constructor<;>simp only[u,l,n]<;>omega
theorem asq(h:asc a b c s k j n l u):
  ∃r x y h z,r≤n∧x+y+h+z=j∧r+2*x+y≤b∧h≤c∧r+2*x+y+h=u:=by
 obtain⟨_,_,_,_,h₁,h₂,h₃,h₄⟩:=h
 let r:=min (min n b) u
 let v:=u-r
 have hr:r≤n∧r≤b∧r≤u:=by unfold r;omega
 have hv:v≤2*j:=by unfold v r;omega
 have hs:v≤b-r+c:=by unfold v;omega
 let x:=v-j
 have hx:2*x≤b-r:=by unfold x v r;omega
 let d:=min c (v-2*x)
 let y:=v-2*x-d
 let z:=j-x-d-y
 refine⟨r,x,y,d,z,hr.1,?_⟩
 have he:r+v=u:=by unfold v;omega
 simp only[z,y,d]
 have hx':x=v-j:=rfl
 omega
end aaa.asd
end
end
end
end
section
noncomputable section
namespace aaa.Biv
def rKx(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*11+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*75+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*41+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*1+0))))),0)
  | 1=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*24+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*80+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*24+0)))),0)
  | 2=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*41+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*75+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*11+0)))),0)
  | 3=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*4+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*60+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*60+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*4+0)))),0)
  | _=>quiet
 | _=>arS 5 n [[(0,0),(11,0),(75,0),(41,0),(1,0)],[(0,0),(24,0),(80,0),(24,0)],[(1,0),(41,0),(75,0),(11,0)],[(4,0),(60,0),(60,0),(4,0)]] i
def rKz(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*263+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*8173+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*22203+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*9023+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*338+0)))))))
  | 1=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*437+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*9892+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*22102+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*7372+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*197+0)))))))
  | 2=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*692+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*11717+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*21597+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*5887+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*107+0)))))))
  | 3=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*1053+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*13588+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*20718+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*4588+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*53+0)))))))
  | 4=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*1544+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*15439+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*19509+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*3484+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*23+0)))))))
  | 5=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*5+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*2188+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*17198+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*18028+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*2573+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*8+0)))))))
  | 6=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*15+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*3007+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*18787+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*16347+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*1842+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*2+0)))))))
  | 7=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*37+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*4012+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*20142+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*14532+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*1277+0))))))
  | 8=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*78+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*5213+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*21193+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*12663+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*853+0))))))
  | 9=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*149+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*6604+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*21894+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*10804+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*549+0))))))
  | _=>quiet
 | _=>arS 5 n [[(0,0),(0,263),(0,8173),(0,22203),(0,9023),(0,338)],[(0,0),(0,437),(0,9892),(0,22102),(0,7372),(0,197)],[(0,0),(0,692),(0,11717),(0,21597),(0,5887),(0,107)],[(0,0),(0,1053),(0,13588),(0,20718),(0,4588),(0,53)],[(0,1),(0,1544),(0,15439),(0,19509),(0,3484),(0,23)],[(0,5),(0,2188),(0,17198),(0,18028),(0,2573),(0,8)],[(0,15),(0,3007),(0,18787),(0,16347),(0,1842),(0,2)],[(0,37),(0,4012),(0,20142),(0,14532),(0,1277)],[(0,78),(0,5213),(0,21193),(0,12663),(0,853)],[(0,149),(0,6604),(0,21894),(0,10804),(0,549)]] i
def rKB(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*4151+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*136236+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*395186+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*176316+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*8111+0)))))),0)
  | 1=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*5401+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*150731+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*396701+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*160801+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*6366+0)))))),0)
  | 2=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*6934+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*165864+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*396404+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*145864+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*4934+0)))))),0)
  | 3=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*8797+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*181537+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*394307+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*131587+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*3772+0)))))),0)
  | 4=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*11039+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*197644+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*390434+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*118044+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*2839+0)))))),0)
  | 5=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*13711+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*214061+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*384841+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*105286+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*2100+0)))))),0)
  | 6=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*3+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*16871+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*230646+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*377606+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*93351+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1523+0)))))),0)
  | 7=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*9+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*20569+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*247259+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*368819+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*82264+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1080+0)))))),0)
  | 8=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*21+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*24862+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*263742+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*358592+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*72037+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*746+0)))))),0)
  | 9=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*44+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*29799+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*279939+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*347049+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*62669+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*500+0)))))),0)
  | 10=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*83+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*35431+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*295686+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*334326+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*54151+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*323+0)))))),0)
  | 11=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*146+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*41801+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*310821+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*320571+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*46461+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*200+0)))))),0)
  | 12=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*242+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*48949+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*325184+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*305934+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*39574+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*117+0)))))),0)
  | 13=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*383+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*56907+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*338617+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*290577+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*33452+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*64+0)))))),0)
  | 14=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*582+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*65704+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*350964+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*274664+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*28054+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*32+0)))))),0)
  | 15=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*857+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*75351+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*362091+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*258351+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*23336+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*14+0)))))),0)
  | 16=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1226+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*85861+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*371856+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*241806+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*19246+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*5+0)))))),0)
  | 17=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1713+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*97224+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*380149+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*225179+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*15734+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1+0)))))),0)
  | 18=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*2342+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*109432+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*386852+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*208632+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*12742+0))))),0)
  | 19=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*3144+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*122449+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*391889+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*192299+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*10219+0))))),0)
  | _=>quiet
 | _=>arS 5 n [[(0,0),(4151,0),(136236,0),(395186,0),(176316,0),(8111,0)],[(0,0),(5401,0),(150731,0),(396701,0),(160801,0),(6366,0)],[(0,0),(6934,0),(165864,0),(396404,0),(145864,0),(4934,0)],[(0,0),(8797,0),(181537,0),(394307,0),(131587,0),(3772,0)],[(0,0),(11039,0),(197644,0),(390434,0),(118044,0),(2839,0)],[(1,0),(13711,0),(214061,0),(384841,0),(105286,0),(2100,0)],[(3,0),(16871,0),(230646,0),(377606,0),(93351,0),(1523,0)],[(9,0),(20569,0),(247259,0),(368819,0),(82264,0),(1080,0)],[(21,0),(24862,0),(263742,0),(358592,0),(72037,0),(746,0)],[(44,0),(29799,0),(279939,0),(347049,0),(62669,0),(500,0)],[(83,0),(35431,0),(295686,0),(334326,0),(54151,0),(323,0)],[(146,0),(41801,0),(310821,0),(320571,0),(46461,0),(200,0)],[(242,0),(48949,0),(325184,0),(305934,0),(39574,0),(117,0)],[(383,0),(56907,0),(338617,0),(290577,0),(33452,0),(64,0)],[(582,0),(65704,0),(350964,0),(274664,0),(28054,0),(32,0)],[(857,0),(75351,0),(362091,0),(258351,0),(23336,0),(14,0)],[(1226,0),(85861,0),(371856,0),(241806,0),(19246,0),(5,0)],[(1713,0),(97224,0),(380149,0),(225179,0),(15734,0),(1,0)],[(2342,0),(109432,0),(386852,0),(208632,0),(12742,0)],[(3144,0),(122449,0),(391889,0),(192299,0),(10219,0)]] i
def rKD(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*1080+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*82264+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*368819+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*247259+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*20569+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*9+0))))))))
  | 1=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*1523+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*93351+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*377606+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*230646+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*16871+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*3+0))))))))
  | 2=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*2100+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*105286+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*384841+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*214061+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*13711+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*1+0))))))))
  | 3=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*2839+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*118044+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*390434+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*197644+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*11039+0)))))))
  | 4=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*3772+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*131587+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*394307+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*181537+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*8797+0)))))))
  | 5=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*4934+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*145864+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*396404+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*165864+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*6934+0)))))))
  | 6=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*6366+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*160801+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*396701+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*150731+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*5401+0)))))))
  | 7=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*8111+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*176316+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*395186+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*136236+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*4151+0)))))))
  | 8=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*10219+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*192299+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*391889+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*122449+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*3144+0)))))))
  | 9=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*12742+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*208632+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*386852+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*109432+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*2342+0)))))))
  | 10=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*15734+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*225179+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*380149+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*97224+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1713+0)))))))
  | 11=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*5+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*19246+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*241806+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*371856+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*85861+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1226+0)))))))
  | 12=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*14+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*23336+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*258351+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*362091+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*75351+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*857+0)))))))
  | 13=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*32+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*28054+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*274664+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*350964+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*65704+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*582+0)))))))
  | 14=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*64+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*33452+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*290577+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*338617+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*56907+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*383+0)))))))
  | 15=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*117+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*39574+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*305934+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*325184+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*48949+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*242+0)))))))
  | 16=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*200+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*46461+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*320571+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*310821+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*41801+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*146+0)))))))
  | 17=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*323+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*54151+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*334326+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*295686+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*35431+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*83+0)))))))
  | 18=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*500+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*62669+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*347049+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*279939+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*29799+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*44+0)))))))
  | 19=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*746+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*72037+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*358592+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*263742+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*24862+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*21+0)))))))
  | _=>quiet
 | _=>arS 5 n [[(0,0),(0,1080),(0,82264),(0,368819),(0,247259),(0,20569),(0,9)],[(0,0),(0,1523),(0,93351),(0,377606),(0,230646),(0,16871),(0,3)],[(0,0),(0,2100),(0,105286),(0,384841),(0,214061),(0,13711),(0,1)],[(0,0),(0,2839),(0,118044),(0,390434),(0,197644),(0,11039)],[(0,0),(0,3772),(0,131587),(0,394307),(0,181537),(0,8797)],[(0,0),(0,4934),(0,145864),(0,396404),(0,165864),(0,6934)],[(0,0),(0,6366),(0,160801),(0,396701),(0,150731),(0,5401)],[(0,0),(0,8111),(0,176316),(0,395186),(0,136236),(0,4151)],[(0,0),(0,10219),(0,192299),(0,391889),(0,122449),(0,3144)],[(0,0),(0,12742),(0,208632),(0,386852),(0,109432),(0,2342)],[(0,1),(0,15734),(0,225179),(0,380149),(0,97224),(0,1713)],[(0,5),(0,19246),(0,241806),(0,371856),(0,85861),(0,1226)],[(0,14),(0,23336),(0,258351),(0,362091),(0,75351),(0,857)],[(0,32),(0,28054),(0,274664),(0,350964),(0,65704),(0,582)],[(0,64),(0,33452),(0,290577),(0,338617),(0,56907),(0,383)],[(0,117),(0,39574),(0,305934),(0,325184),(0,48949),(0,242)],[(0,200),(0,46461),(0,320571),(0,310821),(0,41801),(0,146)],[(0,323),(0,54151),(0,334326),(0,295686),(0,35431),(0,83)],[(0,500),(0,62669),(0,347049),(0,279939),(0,29799),(0,44)],[(0,746),(0,72037),(0,358592),(0,263742),(0,24862),(0,21)]] i
def rKF(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>((0+(0+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*1277+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*14532+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*20142+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*4012+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*37+0))))))),0)
  | 1=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*2+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*1842+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*16347+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*18787+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*3007+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*15+0))))))),0)
  | 2=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*8+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*2573+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*18028+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*17198+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*2188+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*5+0))))))),0)
  | 3=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*23+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*3484+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*19509+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*15439+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1544+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*1+0))))))),0)
  | 4=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*53+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*4588+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*20718+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*13588+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1053+0)))))),0)
  | 5=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*107+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*5887+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*21597+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*11717+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*692+0)))))),0)
  | 6=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*197+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*7372+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*22102+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*9892+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*437+0)))))),0)
  | 7=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*338+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*9023+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*22203+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*8173+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*263+0)))))),0)
  | 8=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*549+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*10804+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*21894+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*6604+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*149+0)))))),0)
  | 9=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*853+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*12663+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*21193+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*5213+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*78+0)))))),0)
  | _=>quiet
 | _=>arS 5 n [[(0,0),(0,0),(1277,0),(14532,0),(20142,0),(4012,0),(37,0)],[(0,0),(2,0),(1842,0),(16347,0),(18787,0),(3007,0),(15,0)],[(0,0),(8,0),(2573,0),(18028,0),(17198,0),(2188,0),(5,0)],[(0,0),(23,0),(3484,0),(19509,0),(15439,0),(1544,0),(1,0)],[(0,0),(53,0),(4588,0),(20718,0),(13588,0),(1053,0)],[(0,0),(107,0),(5887,0),(21597,0),(11717,0),(692,0)],[(0,0),(197,0),(7372,0),(22102,0),(9892,0),(437,0)],[(0,0),(338,0),(9023,0),(22203,0),(8173,0),(263,0)],[(0,0),(549,0),(10804,0),(21894,0),(6604,0),(149,0)],[(0,0),(853,0),(12663,0),(21193,0),(5213,0),(78,0)]] i
def rKH(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>(0,(0+(0+(0+(0+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*4+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*60+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*60+(((q+3)*(q+4)*(q+5)*(q+6)*(q+7)/120)*4+0)))))))))
  | 1=>(0,(0+(0+(0+(0+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*11+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*75+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*41+(((q+3)*(q+4)*(q+5)*(q+6)*(q+7)/120)*1+0)))))))))
  | 2=>(0,(0+(0+(0+(0+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*24+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*80+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*24+0))))))))
  | 3=>(0,(0+(0+(0+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*1+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*41+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*75+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*11+0))))))))
  | _=>quiet
 | _=>arS 5 n [[(0,0),(0,0),(0,0),(0,0),(0,4),(0,60),(0,60),(0,4)],[(0,0),(0,0),(0,0),(0,0),(0,11),(0,75),(0,41),(0,1)],[(0,0),(0,0),(0,0),(0,0),(0,24),(0,80),(0,24)],[(0,0),(0,0),(0,0),(0,1),(0,41),(0,75),(0,11)]] i
def nQ5(n m:ℕ):=
 (aax (if 0*n≤m then ap2 (aqb 0 n) (rKx ((m-0*n)/4) ((m-0*n)%4)) else quiet) (aax (if 3*n≤m then ap2 (aqb 0 n) (rKz ((m-3*n)/10) ((m-3*n)%10)) else quiet) (aax (if 4*n≤m then ap2 (aqb 0 n) (rKB ((m-4*n)/20) ((m-4*n)%20)) else quiet) (aax (if 8*n≤m then ap2 (aqb 0 n) (rKD ((m-8*n)/20) ((m-8*n)%20)) else quiet) (aax (if 9*n≤m then ap2 (aqb 0 n) (rKF ((m-9*n)/10) ((m-9*n)%10)) else quiet) (aax (if 12*n≤m then ap2 (aqb 0 n) (rKH ((m-12*n)/4) ((m-12*n)%4)) else quiet) quiet))))))
theorem rKy(n i:ℕ):rKx n i=arS 5 n [[(0,0),(11,0),(75,0),(41,0),(1,0)],[(0,0),(24,0),(80,0),(24,0)],[(1,0),(41,0),(75,0),(11,0)],[(4,0),(60,0),(60,0),(4,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|i<;>rfl
theorem rKA(n i:ℕ):rKz n i=arS 5 n [[(0,0),(0,263),(0,8173),(0,22203),(0,9023),(0,338)],[(0,0),(0,437),(0,9892),(0,22102),(0,7372),(0,197)],[(0,0),(0,692),(0,11717),(0,21597),(0,5887),(0,107)],[(0,0),(0,1053),(0,13588),(0,20718),(0,4588),(0,53)],[(0,1),(0,1544),(0,15439),(0,19509),(0,3484),(0,23)],[(0,5),(0,2188),(0,17198),(0,18028),(0,2573),(0,8)],[(0,15),(0,3007),(0,18787),(0,16347),(0,1842),(0,2)],[(0,37),(0,4012),(0,20142),(0,14532),(0,1277)],[(0,78),(0,5213),(0,21193),(0,12663),(0,853)],[(0,149),(0,6604),(0,21894),(0,10804),(0,549)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|_|_|_|_|i<;>rfl
theorem rKC(n i:ℕ):rKB n i=arS 5 n [[(0,0),(4151,0),(136236,0),(395186,0),(176316,0),(8111,0)],[(0,0),(5401,0),(150731,0),(396701,0),(160801,0),(6366,0)],[(0,0),(6934,0),(165864,0),(396404,0),(145864,0),(4934,0)],[(0,0),(8797,0),(181537,0),(394307,0),(131587,0),(3772,0)],[(0,0),(11039,0),(197644,0),(390434,0),(118044,0),(2839,0)],[(1,0),(13711,0),(214061,0),(384841,0),(105286,0),(2100,0)],[(3,0),(16871,0),(230646,0),(377606,0),(93351,0),(1523,0)],[(9,0),(20569,0),(247259,0),(368819,0),(82264,0),(1080,0)],[(21,0),(24862,0),(263742,0),(358592,0),(72037,0),(746,0)],[(44,0),(29799,0),(279939,0),(347049,0),(62669,0),(500,0)],[(83,0),(35431,0),(295686,0),(334326,0),(54151,0),(323,0)],[(146,0),(41801,0),(310821,0),(320571,0),(46461,0),(200,0)],[(242,0),(48949,0),(325184,0),(305934,0),(39574,0),(117,0)],[(383,0),(56907,0),(338617,0),(290577,0),(33452,0),(64,0)],[(582,0),(65704,0),(350964,0),(274664,0),(28054,0),(32,0)],[(857,0),(75351,0),(362091,0),(258351,0),(23336,0),(14,0)],[(1226,0),(85861,0),(371856,0),(241806,0),(19246,0),(5,0)],[(1713,0),(97224,0),(380149,0),(225179,0),(15734,0),(1,0)],[(2342,0),(109432,0),(386852,0),(208632,0),(12742,0)],[(3144,0),(122449,0),(391889,0),(192299,0),(10219,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i<;>rfl
theorem rKE(n i:ℕ):rKD n i=arS 5 n [[(0,0),(0,1080),(0,82264),(0,368819),(0,247259),(0,20569),(0,9)],[(0,0),(0,1523),(0,93351),(0,377606),(0,230646),(0,16871),(0,3)],[(0,0),(0,2100),(0,105286),(0,384841),(0,214061),(0,13711),(0,1)],[(0,0),(0,2839),(0,118044),(0,390434),(0,197644),(0,11039)],[(0,0),(0,3772),(0,131587),(0,394307),(0,181537),(0,8797)],[(0,0),(0,4934),(0,145864),(0,396404),(0,165864),(0,6934)],[(0,0),(0,6366),(0,160801),(0,396701),(0,150731),(0,5401)],[(0,0),(0,8111),(0,176316),(0,395186),(0,136236),(0,4151)],[(0,0),(0,10219),(0,192299),(0,391889),(0,122449),(0,3144)],[(0,0),(0,12742),(0,208632),(0,386852),(0,109432),(0,2342)],[(0,1),(0,15734),(0,225179),(0,380149),(0,97224),(0,1713)],[(0,5),(0,19246),(0,241806),(0,371856),(0,85861),(0,1226)],[(0,14),(0,23336),(0,258351),(0,362091),(0,75351),(0,857)],[(0,32),(0,28054),(0,274664),(0,350964),(0,65704),(0,582)],[(0,64),(0,33452),(0,290577),(0,338617),(0,56907),(0,383)],[(0,117),(0,39574),(0,305934),(0,325184),(0,48949),(0,242)],[(0,200),(0,46461),(0,320571),(0,310821),(0,41801),(0,146)],[(0,323),(0,54151),(0,334326),(0,295686),(0,35431),(0,83)],[(0,500),(0,62669),(0,347049),(0,279939),(0,29799),(0,44)],[(0,746),(0,72037),(0,358592),(0,263742),(0,24862),(0,21)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i<;>rfl
theorem rKG(n i:ℕ):rKF n i=arS 5 n [[(0,0),(0,0),(1277,0),(14532,0),(20142,0),(4012,0),(37,0)],[(0,0),(2,0),(1842,0),(16347,0),(18787,0),(3007,0),(15,0)],[(0,0),(8,0),(2573,0),(18028,0),(17198,0),(2188,0),(5,0)],[(0,0),(23,0),(3484,0),(19509,0),(15439,0),(1544,0),(1,0)],[(0,0),(53,0),(4588,0),(20718,0),(13588,0),(1053,0)],[(0,0),(107,0),(5887,0),(21597,0),(11717,0),(692,0)],[(0,0),(197,0),(7372,0),(22102,0),(9892,0),(437,0)],[(0,0),(338,0),(9023,0),(22203,0),(8173,0),(263,0)],[(0,0),(549,0),(10804,0),(21894,0),(6604,0),(149,0)],[(0,0),(853,0),(12663,0),(21193,0),(5213,0),(78,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|_|_|_|_|i<;>rfl
theorem rKI(n i:ℕ):rKH n i=arS 5 n [[(0,0),(0,0),(0,0),(0,0),(0,4),(0,60),(0,60),(0,4)],[(0,0),(0,0),(0,0),(0,0),(0,11),(0,75),(0,41),(0,1)],[(0,0),(0,0),(0,0),(0,0),(0,24),(0,80),(0,24)],[(0,0),(0,0),(0,0),(0,1),(0,41),(0,75),(0,11)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|i<;>rfl
theorem rJV(n m:ℕ):nQ5 n m=ash n m ato:=by
 unfold nQ5
 simp only[rKy,rKA,rKC,rKE,rKG,rKI]
 rfl
def rKJ(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*11+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*75+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*41+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*1+0))))),0)
  | 1=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*24+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*80+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*24+0)))),0)
  | 2=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*41+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*75+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*11+0)))),0)
  | 3=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*4+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*60+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*60+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*4+0)))),0)
  | _=>quiet
 | _=>arS 5 n [[(0,0),(11,0),(75,0),(41,0),(1,0)],[(0,0),(24,0),(80,0),(24,0)],[(1,0),(41,0),(75,0),(11,0)],[(4,0),(60,0),(60,0),(4,0)]] i
def rKL(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*197+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*7372+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*22102+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*9892+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*437+0)))))))
  | 1=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*338+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*9023+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*22203+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*8173+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*263+0)))))))
  | 2=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*549+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*10804+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*21894+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*6604+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*149+0)))))))
  | 3=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*853+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*12663+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*21193+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*5213+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*78+0)))))))
  | 4=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*1277+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*14532+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*20142+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*4012+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*37+0)))))))
  | 5=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*2+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*1842+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*16347+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*18787+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*3007+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*15+0)))))))
  | 6=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*8+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*2573+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*18028+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*17198+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*2188+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*5+0)))))))
  | 7=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*23+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*3484+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*19509+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*15439+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*1544+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1+0)))))))
  | 8=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*53+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*4588+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*20718+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*13588+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*1053+0))))))
  | 9=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*107+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*5887+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*21597+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*11717+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*692+0))))))
  | _=>quiet
 | _=>arS 5 n [[(0,0),(0,197),(0,7372),(0,22102),(0,9892),(0,437)],[(0,0),(0,338),(0,9023),(0,22203),(0,8173),(0,263)],[(0,0),(0,549),(0,10804),(0,21894),(0,6604),(0,149)],[(0,0),(0,853),(0,12663),(0,21193),(0,5213),(0,78)],[(0,0),(0,1277),(0,14532),(0,20142),(0,4012),(0,37)],[(0,2),(0,1842),(0,16347),(0,18787),(0,3007),(0,15)],[(0,8),(0,2573),(0,18028),(0,17198),(0,2188),(0,5)],[(0,23),(0,3484),(0,19509),(0,15439),(0,1544),(0,1)],[(0,53),(0,4588),(0,20718),(0,13588),(0,1053)],[(0,107),(0,5887),(0,21597),(0,11717),(0,692)]] i
def rKN(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*3446+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*126976+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*393196+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*186896+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*9486+0)))))),0)
  | 1=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*4529+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*141009+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*395899+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*171059+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*7504+0)))))),0)
  | 2=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*5867+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*155732+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*396802+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*155732+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*5867+0)))))),0)
  | 3=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*7504+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*171059+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*395899+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*141009+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*4529+0)))))),0)
  | 4=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*9486+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*186896+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*393196+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*126976+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*3446+0)))))),0)
  | 5=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*11866+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*203121+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*388741+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*113691+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*2581+0)))))),0)
  | 6=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*14694+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*219614+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*382584+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*101209+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1898+0)))))),0)
  | 7=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*4+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*18027+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*236227+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*374817+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*89557+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1368+0)))))),0)
  | 8=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*11+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*21919+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*252814+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*365534+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*78759+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*963+0)))))),0)
  | 9=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*26+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*26421+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*269221+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*354851+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*68821+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*660+0)))))),0)
  | 10=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*53+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*31586+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*285286+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*342896+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*59741+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*438+0)))))),0)
  | 11=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*99+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*37459+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*300849+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*329809+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*51504+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*280+0)))))),0)
  | 12=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*171+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*44087+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*315742+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*315742+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*44087+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*171+0)))))),0)
  | 13=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*280+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*51504+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*329809+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*300849+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*37459+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*99+0)))))),0)
  | 14=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*438+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*59741+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*342896+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*285286+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*31586+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*53+0)))))),0)
  | 15=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*660+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*68821+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*354851+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*269221+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*26421+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*26+0)))))),0)
  | 16=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*963+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*78759+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*365534+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*252814+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*21919+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*11+0)))))),0)
  | 17=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1368+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*89557+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*374817+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*236227+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*18027+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*4+0)))))),0)
  | 18=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1898+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*101209+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*382584+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*219614+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*14694+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1+0)))))),0)
  | 19=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*2581+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*113691+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*388741+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*203121+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*11866+0))))),0)
  | _=>quiet
 | _=>arS 5 n [[(0,0),(3446,0),(126976,0),(393196,0),(186896,0),(9486,0)],[(0,0),(4529,0),(141009,0),(395899,0),(171059,0),(7504,0)],[(0,0),(5867,0),(155732,0),(396802,0),(155732,0),(5867,0)],[(0,0),(7504,0),(171059,0),(395899,0),(141009,0),(4529,0)],[(0,0),(9486,0),(186896,0),(393196,0),(126976,0),(3446,0)],[(0,0),(11866,0),(203121,0),(388741,0),(113691,0),(2581,0)],[(1,0),(14694,0),(219614,0),(382584,0),(101209,0),(1898,0)],[(4,0),(18027,0),(236227,0),(374817,0),(89557,0),(1368,0)],[(11,0),(21919,0),(252814,0),(365534,0),(78759,0),(963,0)],[(26,0),(26421,0),(269221,0),(354851,0),(68821,0),(660,0)],[(53,0),(31586,0),(285286,0),(342896,0),(59741,0),(438,0)],[(99,0),(37459,0),(300849,0),(329809,0),(51504,0),(280,0)],[(171,0),(44087,0),(315742,0),(315742,0),(44087,0),(171,0)],[(280,0),(51504,0),(329809,0),(300849,0),(37459,0),(99,0)],[(438,0),(59741,0),(342896,0),(285286,0),(31586,0),(53,0)],[(660,0),(68821,0),(354851,0),(269221,0),(26421,0),(26,0)],[(963,0),(78759,0),(365534,0),(252814,0),(21919,0),(11,0)],[(1368,0),(89557,0),(374817,0),(236227,0),(18027,0),(4,0)],[(1898,0),(101209,0),(382584,0),(219614,0),(14694,0),(1,0)],[(2581,0),(113691,0),(388741,0),(203121,0),(11866,0)]] i
def rKP(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*660+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*68821+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*354851+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*269221+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*26421+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*26+0))))))))
  | 1=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*963+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*78759+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*365534+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*252814+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*21919+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*11+0))))))))
  | 2=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*1368+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*89557+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*374817+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*236227+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*18027+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*4+0))))))))
  | 3=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*1898+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*101209+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*382584+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*219614+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*14694+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*1+0))))))))
  | 4=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*2581+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*113691+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*388741+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*203121+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*11866+0)))))))
  | 5=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*3446+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*126976+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*393196+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*186896+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*9486+0)))))))
  | 6=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*4529+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*141009+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*395899+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*171059+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*7504+0)))))))
  | 7=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*5867+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*155732+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*396802+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*155732+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*5867+0)))))))
  | 8=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*7504+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*171059+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*395899+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*141009+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*4529+0)))))))
  | 9=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*9486+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*186896+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*393196+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*126976+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*3446+0)))))))
  | 10=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*11866+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*203121+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*388741+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*113691+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*2581+0)))))))
  | 11=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*14694+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*219614+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*382584+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*101209+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1898+0)))))))
  | 12=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*4+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*18027+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*236227+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*374817+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*89557+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1368+0)))))))
  | 13=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*11+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*21919+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*252814+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*365534+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*78759+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*963+0)))))))
  | 14=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*26+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*26421+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*269221+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*354851+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*68821+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*660+0)))))))
  | 15=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*53+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*31586+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*285286+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*342896+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*59741+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*438+0)))))))
  | 16=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*99+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*37459+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*300849+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*329809+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*51504+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*280+0)))))))
  | 17=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*171+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*44087+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*315742+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*315742+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*44087+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*171+0)))))))
  | 18=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*280+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*51504+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*329809+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*300849+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*37459+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*99+0)))))))
  | 19=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*438+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*59741+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*342896+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*285286+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*31586+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*53+0)))))))
  | _=>quiet
 | _=>arS 5 n [[(0,0),(0,660),(0,68821),(0,354851),(0,269221),(0,26421),(0,26)],[(0,0),(0,963),(0,78759),(0,365534),(0,252814),(0,21919),(0,11)],[(0,0),(0,1368),(0,89557),(0,374817),(0,236227),(0,18027),(0,4)],[(0,0),(0,1898),(0,101209),(0,382584),(0,219614),(0,14694),(0,1)],[(0,0),(0,2581),(0,113691),(0,388741),(0,203121),(0,11866)],[(0,0),(0,3446),(0,126976),(0,393196),(0,186896),(0,9486)],[(0,0),(0,4529),(0,141009),(0,395899),(0,171059),(0,7504)],[(0,0),(0,5867),(0,155732),(0,396802),(0,155732),(0,5867)],[(0,0),(0,7504),(0,171059),(0,395899),(0,141009),(0,4529)],[(0,0),(0,9486),(0,186896),(0,393196),(0,126976),(0,3446)],[(0,0),(0,11866),(0,203121),(0,388741),(0,113691),(0,2581)],[(0,1),(0,14694),(0,219614),(0,382584),(0,101209),(0,1898)],[(0,4),(0,18027),(0,236227),(0,374817),(0,89557),(0,1368)],[(0,11),(0,21919),(0,252814),(0,365534),(0,78759),(0,963)],[(0,26),(0,26421),(0,269221),(0,354851),(0,68821),(0,660)],[(0,53),(0,31586),(0,285286),(0,342896),(0,59741),(0,438)],[(0,99),(0,37459),(0,300849),(0,329809),(0,51504),(0,280)],[(0,171),(0,44087),(0,315742),(0,315742),(0,44087),(0,171)],[(0,280),(0,51504),(0,329809),(0,300849),(0,37459),(0,99)],[(0,438),(0,59741),(0,342896),(0,285286),(0,31586),(0,53)]] i
def rKR(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>((0+(0+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*692+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*11717+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*21597+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*5887+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*107+0))))))),0)
  | 1=>((0+(0+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*1053+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*13588+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*20718+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*4588+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*53+0))))))),0)
  | 2=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*1+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*1544+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*15439+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*19509+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*3484+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*23+0))))))),0)
  | 3=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*5+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*2188+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*17198+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*18028+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*2573+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*8+0))))))),0)
  | 4=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*15+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*3007+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*18787+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*16347+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1842+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*2+0))))))),0)
  | 5=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*37+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*4012+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*20142+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*14532+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1277+0)))))),0)
  | 6=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*78+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*5213+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*21193+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*12663+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*853+0)))))),0)
  | 7=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*149+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*6604+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*21894+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*10804+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*549+0)))))),0)
  | 8=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*263+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*8173+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*22203+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*9023+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*338+0)))))),0)
  | 9=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*437+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*9892+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*22102+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*7372+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*197+0)))))),0)
  | _=>quiet
 | _=>arS 5 n [[(0,0),(0,0),(692,0),(11717,0),(21597,0),(5887,0),(107,0)],[(0,0),(0,0),(1053,0),(13588,0),(20718,0),(4588,0),(53,0)],[(0,0),(1,0),(1544,0),(15439,0),(19509,0),(3484,0),(23,0)],[(0,0),(5,0),(2188,0),(17198,0),(18028,0),(2573,0),(8,0)],[(0,0),(15,0),(3007,0),(18787,0),(16347,0),(1842,0),(2,0)],[(0,0),(37,0),(4012,0),(20142,0),(14532,0),(1277,0)],[(0,0),(78,0),(5213,0),(21193,0),(12663,0),(853,0)],[(0,0),(149,0),(6604,0),(21894,0),(10804,0),(549,0)],[(0,0),(263,0),(8173,0),(22203,0),(9023,0),(338,0)],[(0,0),(437,0),(9892,0),(22102,0),(7372,0),(197,0)]] i
def rKT(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>(0,(0+(0+(0+(0+(0+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*24+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*80+(((q+3)*(q+4)*(q+5)*(q+6)*(q+7)/120)*24+0)))))))))
  | 1=>(0,(0+(0+(0+(0+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*1+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*41+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*75+(((q+3)*(q+4)*(q+5)*(q+6)*(q+7)/120)*11+0)))))))))
  | 2=>(0,(0+(0+(0+(0+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*4+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*60+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*60+(((q+3)*(q+4)*(q+5)*(q+6)*(q+7)/120)*4+0)))))))))
  | 3=>(0,(0+(0+(0+(0+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*11+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*75+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*41+(((q+3)*(q+4)*(q+5)*(q+6)*(q+7)/120)*1+0)))))))))
  | _=>quiet
 | _=>arS 5 n [[(0,0),(0,0),(0,0),(0,0),(0,0),(0,24),(0,80),(0,24)],[(0,0),(0,0),(0,0),(0,0),(0,1),(0,41),(0,75),(0,11)],[(0,0),(0,0),(0,0),(0,0),(0,4),(0,60),(0,60),(0,4)],[(0,0),(0,0),(0,0),(0,0),(0,11),(0,75),(0,41),(0,1)]] i
def nQ6(n m:ℕ):=
 (aax (if 0*n≤m then ap2 (aqb 0 n) (rKJ ((m-0*n)/4) ((m-0*n)%4)) else quiet) (aax (if 3*n≤m then ap2 (aqb 0 n) (rKL ((m-3*n)/10) ((m-3*n)%10)) else quiet) (aax (if 4*n≤m then ap2 (aqb 0 n) (rKN ((m-4*n)/20) ((m-4*n)%20)) else quiet) (aax (if 8*n≤m then ap2 (aqb 0 n) (rKP ((m-8*n)/20) ((m-8*n)%20)) else quiet) (aax (if 9*n≤m then ap2 (aqb 0 n) (rKR ((m-9*n)/10) ((m-9*n)%10)) else quiet) (aax (if 12*n≤m then ap2 (aqb 0 n) (rKT ((m-12*n)/4) ((m-12*n)%4)) else quiet) quiet))))))
theorem rKK(n i:ℕ):rKJ n i=arS 5 n [[(0,0),(11,0),(75,0),(41,0),(1,0)],[(0,0),(24,0),(80,0),(24,0)],[(1,0),(41,0),(75,0),(11,0)],[(4,0),(60,0),(60,0),(4,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|i<;>rfl
theorem rKM(n i:ℕ):rKL n i=arS 5 n [[(0,0),(0,197),(0,7372),(0,22102),(0,9892),(0,437)],[(0,0),(0,338),(0,9023),(0,22203),(0,8173),(0,263)],[(0,0),(0,549),(0,10804),(0,21894),(0,6604),(0,149)],[(0,0),(0,853),(0,12663),(0,21193),(0,5213),(0,78)],[(0,0),(0,1277),(0,14532),(0,20142),(0,4012),(0,37)],[(0,2),(0,1842),(0,16347),(0,18787),(0,3007),(0,15)],[(0,8),(0,2573),(0,18028),(0,17198),(0,2188),(0,5)],[(0,23),(0,3484),(0,19509),(0,15439),(0,1544),(0,1)],[(0,53),(0,4588),(0,20718),(0,13588),(0,1053)],[(0,107),(0,5887),(0,21597),(0,11717),(0,692)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|_|_|_|_|i<;>rfl
theorem rKO(n i:ℕ):rKN n i=arS 5 n [[(0,0),(3446,0),(126976,0),(393196,0),(186896,0),(9486,0)],[(0,0),(4529,0),(141009,0),(395899,0),(171059,0),(7504,0)],[(0,0),(5867,0),(155732,0),(396802,0),(155732,0),(5867,0)],[(0,0),(7504,0),(171059,0),(395899,0),(141009,0),(4529,0)],[(0,0),(9486,0),(186896,0),(393196,0),(126976,0),(3446,0)],[(0,0),(11866,0),(203121,0),(388741,0),(113691,0),(2581,0)],[(1,0),(14694,0),(219614,0),(382584,0),(101209,0),(1898,0)],[(4,0),(18027,0),(236227,0),(374817,0),(89557,0),(1368,0)],[(11,0),(21919,0),(252814,0),(365534,0),(78759,0),(963,0)],[(26,0),(26421,0),(269221,0),(354851,0),(68821,0),(660,0)],[(53,0),(31586,0),(285286,0),(342896,0),(59741,0),(438,0)],[(99,0),(37459,0),(300849,0),(329809,0),(51504,0),(280,0)],[(171,0),(44087,0),(315742,0),(315742,0),(44087,0),(171,0)],[(280,0),(51504,0),(329809,0),(300849,0),(37459,0),(99,0)],[(438,0),(59741,0),(342896,0),(285286,0),(31586,0),(53,0)],[(660,0),(68821,0),(354851,0),(269221,0),(26421,0),(26,0)],[(963,0),(78759,0),(365534,0),(252814,0),(21919,0),(11,0)],[(1368,0),(89557,0),(374817,0),(236227,0),(18027,0),(4,0)],[(1898,0),(101209,0),(382584,0),(219614,0),(14694,0),(1,0)],[(2581,0),(113691,0),(388741,0),(203121,0),(11866,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i<;>rfl
theorem rKQ(n i:ℕ):rKP n i=arS 5 n [[(0,0),(0,660),(0,68821),(0,354851),(0,269221),(0,26421),(0,26)],[(0,0),(0,963),(0,78759),(0,365534),(0,252814),(0,21919),(0,11)],[(0,0),(0,1368),(0,89557),(0,374817),(0,236227),(0,18027),(0,4)],[(0,0),(0,1898),(0,101209),(0,382584),(0,219614),(0,14694),(0,1)],[(0,0),(0,2581),(0,113691),(0,388741),(0,203121),(0,11866)],[(0,0),(0,3446),(0,126976),(0,393196),(0,186896),(0,9486)],[(0,0),(0,4529),(0,141009),(0,395899),(0,171059),(0,7504)],[(0,0),(0,5867),(0,155732),(0,396802),(0,155732),(0,5867)],[(0,0),(0,7504),(0,171059),(0,395899),(0,141009),(0,4529)],[(0,0),(0,9486),(0,186896),(0,393196),(0,126976),(0,3446)],[(0,0),(0,11866),(0,203121),(0,388741),(0,113691),(0,2581)],[(0,1),(0,14694),(0,219614),(0,382584),(0,101209),(0,1898)],[(0,4),(0,18027),(0,236227),(0,374817),(0,89557),(0,1368)],[(0,11),(0,21919),(0,252814),(0,365534),(0,78759),(0,963)],[(0,26),(0,26421),(0,269221),(0,354851),(0,68821),(0,660)],[(0,53),(0,31586),(0,285286),(0,342896),(0,59741),(0,438)],[(0,99),(0,37459),(0,300849),(0,329809),(0,51504),(0,280)],[(0,171),(0,44087),(0,315742),(0,315742),(0,44087),(0,171)],[(0,280),(0,51504),(0,329809),(0,300849),(0,37459),(0,99)],[(0,438),(0,59741),(0,342896),(0,285286),(0,31586),(0,53)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i<;>rfl
theorem rKS(n i:ℕ):rKR n i=arS 5 n [[(0,0),(0,0),(692,0),(11717,0),(21597,0),(5887,0),(107,0)],[(0,0),(0,0),(1053,0),(13588,0),(20718,0),(4588,0),(53,0)],[(0,0),(1,0),(1544,0),(15439,0),(19509,0),(3484,0),(23,0)],[(0,0),(5,0),(2188,0),(17198,0),(18028,0),(2573,0),(8,0)],[(0,0),(15,0),(3007,0),(18787,0),(16347,0),(1842,0),(2,0)],[(0,0),(37,0),(4012,0),(20142,0),(14532,0),(1277,0)],[(0,0),(78,0),(5213,0),(21193,0),(12663,0),(853,0)],[(0,0),(149,0),(6604,0),(21894,0),(10804,0),(549,0)],[(0,0),(263,0),(8173,0),(22203,0),(9023,0),(338,0)],[(0,0),(437,0),(9892,0),(22102,0),(7372,0),(197,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|_|_|_|_|i<;>rfl
theorem rKU(n i:ℕ):rKT n i=arS 5 n [[(0,0),(0,0),(0,0),(0,0),(0,0),(0,24),(0,80),(0,24)],[(0,0),(0,0),(0,0),(0,0),(0,1),(0,41),(0,75),(0,11)],[(0,0),(0,0),(0,0),(0,0),(0,4),(0,60),(0,60),(0,4)],[(0,0),(0,0),(0,0),(0,0),(0,11),(0,75),(0,41),(0,1)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|i<;>rfl
theorem rJW(n m:ℕ):nQ6 n m=ash n m atp:=by
 unfold nQ6
 simp only[rKK,rKM,rKO,rKQ,rKS,rKU]
 rfl
def rKV(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*11+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*75+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*41+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*1+0))))),0)
  | 1=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*24+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*80+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*24+0)))),0)
  | 2=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*41+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*75+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*11+0)))),0)
  | 3=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*4+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*60+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*60+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*4+0)))),0)
  | _=>quiet
 | _=>arS 5 n [[(0,0),(11,0),(75,0),(41,0),(1,0)],[(0,0),(24,0),(80,0),(24,0)],[(1,0),(41,0),(75,0),(11,0)],[(4,0),(60,0),(60,0),(4,0)]] i
def rKX(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*149+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*6604+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*21894+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*10804+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*549+0)))))))
  | 1=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*263+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*8173+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*22203+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*9023+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*338+0)))))))
  | 2=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*437+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*9892+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*22102+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*7372+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*197+0)))))))
  | 3=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*692+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*11717+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*21597+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*5887+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*107+0)))))))
  | 4=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*1053+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*13588+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*20718+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*4588+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*53+0)))))))
  | 5=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*1544+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*15439+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*19509+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*3484+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*23+0)))))))
  | 6=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*5+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*2188+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*17198+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*18028+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*2573+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*8+0)))))))
  | 7=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*15+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*3007+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*18787+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*16347+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*1842+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*2+0)))))))
  | 8=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*37+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*4012+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*20142+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*14532+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*1277+0))))))
  | 9=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*78+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*5213+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*21193+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*12663+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*853+0))))))
  | _=>quiet
 | _=>arS 5 n [[(0,0),(0,149),(0,6604),(0,21894),(0,10804),(0,549)],[(0,0),(0,263),(0,8173),(0,22203),(0,9023),(0,338)],[(0,0),(0,437),(0,9892),(0,22102),(0,7372),(0,197)],[(0,0),(0,692),(0,11717),(0,21597),(0,5887),(0,107)],[(0,0),(0,1053),(0,13588),(0,20718),(0,4588),(0,53)],[(0,1),(0,1544),(0,15439),(0,19509),(0,3484),(0,23)],[(0,5),(0,2188),(0,17198),(0,18028),(0,2573),(0,8)],[(0,15),(0,3007),(0,18787),(0,16347),(0,1842),(0,2)],[(0,37),(0,4012),(0,20142),(0,14532),(0,1277)],[(0,78),(0,5213),(0,21193),(0,12663),(0,853)]] i
def rKZ(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*2839+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*118044+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*390434+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*197644+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*11039+0)))))),0)
  | 1=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*3772+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*131587+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*394307+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*181537+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*8797+0)))))),0)
  | 2=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*4934+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*145864+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*396404+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*165864+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*6934+0)))))),0)
  | 3=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*6366+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*160801+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*396701+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*150731+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*5401+0)))))),0)
  | 4=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*8111+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*176316+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*395186+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*136236+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*4151+0)))))),0)
  | 5=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*10219+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*192299+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*391889+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*122449+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*3144+0)))))),0)
  | 6=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*12742+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*208632+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*386852+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*109432+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*2342+0)))))),0)
  | 7=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*15734+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*225179+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*380149+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*97224+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1713+0)))))),0)
  | 8=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*5+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*19246+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*241806+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*371856+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*85861+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1226+0)))))),0)
  | 9=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*14+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*23336+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*258351+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*362091+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*75351+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*857+0)))))),0)
  | 10=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*32+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*28054+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*274664+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*350964+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*65704+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*582+0)))))),0)
  | 11=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*64+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*33452+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*290577+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*338617+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*56907+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*383+0)))))),0)
  | 12=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*117+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*39574+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*305934+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*325184+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*48949+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*242+0)))))),0)
  | 13=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*200+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*46461+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*320571+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*310821+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*41801+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*146+0)))))),0)
  | 14=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*323+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*54151+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*334326+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*295686+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*35431+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*83+0)))))),0)
  | 15=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*500+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*62669+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*347049+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*279939+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*29799+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*44+0)))))),0)
  | 16=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*746+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*72037+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*358592+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*263742+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*24862+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*21+0)))))),0)
  | 17=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1080+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*82264+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*368819+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*247259+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*20569+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*9+0)))))),0)
  | 18=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1523+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*93351+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*377606+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*230646+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*16871+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*3+0)))))),0)
  | 19=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*2100+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*105286+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*384841+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*214061+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*13711+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1+0)))))),0)
  | _=>quiet
 | _=>arS 5 n [[(0,0),(2839,0),(118044,0),(390434,0),(197644,0),(11039,0)],[(0,0),(3772,0),(131587,0),(394307,0),(181537,0),(8797,0)],[(0,0),(4934,0),(145864,0),(396404,0),(165864,0),(6934,0)],[(0,0),(6366,0),(160801,0),(396701,0),(150731,0),(5401,0)],[(0,0),(8111,0),(176316,0),(395186,0),(136236,0),(4151,0)],[(0,0),(10219,0),(192299,0),(391889,0),(122449,0),(3144,0)],[(0,0),(12742,0),(208632,0),(386852,0),(109432,0),(2342,0)],[(1,0),(15734,0),(225179,0),(380149,0),(97224,0),(1713,0)],[(5,0),(19246,0),(241806,0),(371856,0),(85861,0),(1226,0)],[(14,0),(23336,0),(258351,0),(362091,0),(75351,0),(857,0)],[(32,0),(28054,0),(274664,0),(350964,0),(65704,0),(582,0)],[(64,0),(33452,0),(290577,0),(338617,0),(56907,0),(383,0)],[(117,0),(39574,0),(305934,0),(325184,0),(48949,0),(242,0)],[(200,0),(46461,0),(320571,0),(310821,0),(41801,0),(146,0)],[(323,0),(54151,0),(334326,0),(295686,0),(35431,0),(83,0)],[(500,0),(62669,0),(347049,0),(279939,0),(29799,0),(44,0)],[(746,0),(72037,0),(358592,0),(263742,0),(24862,0),(21,0)],[(1080,0),(82264,0),(368819,0),(247259,0),(20569,0),(9,0)],[(1523,0),(93351,0),(377606,0),(230646,0),(16871,0),(3,0)],[(2100,0),(105286,0),(384841,0),(214061,0),(13711,0),(1,0)]] i
def rK1(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*383+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*56907+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*338617+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*290577+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*33452+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*64+0))))))))
  | 1=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*582+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*65704+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*350964+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*274664+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*28054+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*32+0))))))))
  | 2=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*857+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*75351+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*362091+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*258351+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*23336+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*14+0))))))))
  | 3=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*1226+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*85861+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*371856+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*241806+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*19246+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*5+0))))))))
  | 4=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*1713+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*97224+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*380149+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*225179+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*15734+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*1+0))))))))
  | 5=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*2342+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*109432+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*386852+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*208632+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*12742+0)))))))
  | 6=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*3144+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*122449+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*391889+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*192299+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*10219+0)))))))
  | 7=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*4151+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*136236+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*395186+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*176316+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*8111+0)))))))
  | 8=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*5401+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*150731+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*396701+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*160801+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*6366+0)))))))
  | 9=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*6934+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*165864+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*396404+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*145864+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*4934+0)))))))
  | 10=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*8797+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*181537+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*394307+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*131587+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*3772+0)))))))
  | 11=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*11039+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*197644+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*390434+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*118044+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*2839+0)))))))
  | 12=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*13711+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*214061+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*384841+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*105286+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*2100+0)))))))
  | 13=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*3+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*16871+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*230646+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*377606+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*93351+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1523+0)))))))
  | 14=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*9+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*20569+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*247259+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*368819+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*82264+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1080+0)))))))
  | 15=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*21+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*24862+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*263742+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*358592+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*72037+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*746+0)))))))
  | 16=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*44+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*29799+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*279939+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*347049+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*62669+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*500+0)))))))
  | 17=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*83+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*35431+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*295686+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*334326+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*54151+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*323+0)))))))
  | 18=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*146+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*41801+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*310821+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*320571+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*46461+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*200+0)))))))
  | 19=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*242+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*48949+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*325184+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*305934+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*39574+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*117+0)))))))
  | _=>quiet
 | _=>arS 5 n [[(0,0),(0,383),(0,56907),(0,338617),(0,290577),(0,33452),(0,64)],[(0,0),(0,582),(0,65704),(0,350964),(0,274664),(0,28054),(0,32)],[(0,0),(0,857),(0,75351),(0,362091),(0,258351),(0,23336),(0,14)],[(0,0),(0,1226),(0,85861),(0,371856),(0,241806),(0,19246),(0,5)],[(0,0),(0,1713),(0,97224),(0,380149),(0,225179),(0,15734),(0,1)],[(0,0),(0,2342),(0,109432),(0,386852),(0,208632),(0,12742)],[(0,0),(0,3144),(0,122449),(0,391889),(0,192299),(0,10219)],[(0,0),(0,4151),(0,136236),(0,395186),(0,176316),(0,8111)],[(0,0),(0,5401),(0,150731),(0,396701),(0,160801),(0,6366)],[(0,0),(0,6934),(0,165864),(0,396404),(0,145864),(0,4934)],[(0,0),(0,8797),(0,181537),(0,394307),(0,131587),(0,3772)],[(0,0),(0,11039),(0,197644),(0,390434),(0,118044),(0,2839)],[(0,1),(0,13711),(0,214061),(0,384841),(0,105286),(0,2100)],[(0,3),(0,16871),(0,230646),(0,377606),(0,93351),(0,1523)],[(0,9),(0,20569),(0,247259),(0,368819),(0,82264),(0,1080)],[(0,21),(0,24862),(0,263742),(0,358592),(0,72037),(0,746)],[(0,44),(0,29799),(0,279939),(0,347049),(0,62669),(0,500)],[(0,83),(0,35431),(0,295686),(0,334326),(0,54151),(0,323)],[(0,146),(0,41801),(0,310821),(0,320571),(0,46461),(0,200)],[(0,242),(0,48949),(0,325184),(0,305934),(0,39574),(0,117)]] i
def rK3(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>((0+(0+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*338+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*9023+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*22203+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*8173+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*263+0))))))),0)
  | 1=>((0+(0+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*549+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*10804+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*21894+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*6604+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*149+0))))))),0)
  | 2=>((0+(0+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*853+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*12663+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*21193+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*5213+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*78+0))))))),0)
  | 3=>((0+(0+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*1277+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*14532+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*20142+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*4012+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*37+0))))))),0)
  | 4=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*2+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*1842+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*16347+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*18787+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*3007+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*15+0))))))),0)
  | 5=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*8+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*2573+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*18028+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*17198+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*2188+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*5+0))))))),0)
  | 6=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*23+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*3484+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*19509+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*15439+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1544+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*1+0))))))),0)
  | 7=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*53+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*4588+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*20718+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*13588+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1053+0)))))),0)
  | 8=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*107+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*5887+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*21597+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*11717+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*692+0)))))),0)
  | 9=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*197+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*7372+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*22102+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*9892+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*437+0)))))),0)
  | _=>quiet
 | _=>arS 5 n [[(0,0),(0,0),(338,0),(9023,0),(22203,0),(8173,0),(263,0)],[(0,0),(0,0),(549,0),(10804,0),(21894,0),(6604,0),(149,0)],[(0,0),(0,0),(853,0),(12663,0),(21193,0),(5213,0),(78,0)],[(0,0),(0,0),(1277,0),(14532,0),(20142,0),(4012,0),(37,0)],[(0,0),(2,0),(1842,0),(16347,0),(18787,0),(3007,0),(15,0)],[(0,0),(8,0),(2573,0),(18028,0),(17198,0),(2188,0),(5,0)],[(0,0),(23,0),(3484,0),(19509,0),(15439,0),(1544,0),(1,0)],[(0,0),(53,0),(4588,0),(20718,0),(13588,0),(1053,0)],[(0,0),(107,0),(5887,0),(21597,0),(11717,0),(692,0)],[(0,0),(197,0),(7372,0),(22102,0),(9892,0),(437,0)]] i
def rK5(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>(0,(0+(0+(0+(0+(0+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*4+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*60+(((q+3)*(q+4)*(q+5)*(q+6)*(q+7)/120)*60+(((q+2)*(q+3)*(q+4)*(q+5)*(q+6)/120)*4+0))))))))))
  | 1=>(0,(0+(0+(0+(0+(0+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*11+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*75+(((q+3)*(q+4)*(q+5)*(q+6)*(q+7)/120)*41+(((q+2)*(q+3)*(q+4)*(q+5)*(q+6)/120)*1+0))))))))))
  | 2=>(0,(0+(0+(0+(0+(0+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*24+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*80+(((q+3)*(q+4)*(q+5)*(q+6)*(q+7)/120)*24+0)))))))))
  | 3=>(0,(0+(0+(0+(0+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*1+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*41+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*75+(((q+3)*(q+4)*(q+5)*(q+6)*(q+7)/120)*11+0)))))))))
  | _=>quiet
 | _=>arS 5 n [[(0,0),(0,0),(0,0),(0,0),(0,0),(0,4),(0,60),(0,60),(0,4)],[(0,0),(0,0),(0,0),(0,0),(0,0),(0,11),(0,75),(0,41),(0,1)],[(0,0),(0,0),(0,0),(0,0),(0,0),(0,24),(0,80),(0,24)],[(0,0),(0,0),(0,0),(0,0),(0,1),(0,41),(0,75),(0,11)]] i
def nQ7(n m:ℕ):=
 (aax (if 0*n≤m then ap2 (aqb 0 n) (rKV ((m-0*n)/4) ((m-0*n)%4)) else quiet) (aax (if 3*n≤m then ap2 (aqb 0 n) (rKX ((m-3*n)/10) ((m-3*n)%10)) else quiet) (aax (if 4*n≤m then ap2 (aqb 0 n) (rKZ ((m-4*n)/20) ((m-4*n)%20)) else quiet) (aax (if 8*n≤m then ap2 (aqb 0 n) (rK1 ((m-8*n)/20) ((m-8*n)%20)) else quiet) (aax (if 9*n≤m then ap2 (aqb 0 n) (rK3 ((m-9*n)/10) ((m-9*n)%10)) else quiet) (aax (if 12*n≤m then ap2 (aqb 0 n) (rK5 ((m-12*n)/4) ((m-12*n)%4)) else quiet) quiet))))))
theorem rKW(n i:ℕ):rKV n i=arS 5 n [[(0,0),(11,0),(75,0),(41,0),(1,0)],[(0,0),(24,0),(80,0),(24,0)],[(1,0),(41,0),(75,0),(11,0)],[(4,0),(60,0),(60,0),(4,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|i<;>rfl
theorem rKY(n i:ℕ):rKX n i=arS 5 n [[(0,0),(0,149),(0,6604),(0,21894),(0,10804),(0,549)],[(0,0),(0,263),(0,8173),(0,22203),(0,9023),(0,338)],[(0,0),(0,437),(0,9892),(0,22102),(0,7372),(0,197)],[(0,0),(0,692),(0,11717),(0,21597),(0,5887),(0,107)],[(0,0),(0,1053),(0,13588),(0,20718),(0,4588),(0,53)],[(0,1),(0,1544),(0,15439),(0,19509),(0,3484),(0,23)],[(0,5),(0,2188),(0,17198),(0,18028),(0,2573),(0,8)],[(0,15),(0,3007),(0,18787),(0,16347),(0,1842),(0,2)],[(0,37),(0,4012),(0,20142),(0,14532),(0,1277)],[(0,78),(0,5213),(0,21193),(0,12663),(0,853)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|_|_|_|_|i<;>rfl
theorem rK0(n i:ℕ):rKZ n i=arS 5 n [[(0,0),(2839,0),(118044,0),(390434,0),(197644,0),(11039,0)],[(0,0),(3772,0),(131587,0),(394307,0),(181537,0),(8797,0)],[(0,0),(4934,0),(145864,0),(396404,0),(165864,0),(6934,0)],[(0,0),(6366,0),(160801,0),(396701,0),(150731,0),(5401,0)],[(0,0),(8111,0),(176316,0),(395186,0),(136236,0),(4151,0)],[(0,0),(10219,0),(192299,0),(391889,0),(122449,0),(3144,0)],[(0,0),(12742,0),(208632,0),(386852,0),(109432,0),(2342,0)],[(1,0),(15734,0),(225179,0),(380149,0),(97224,0),(1713,0)],[(5,0),(19246,0),(241806,0),(371856,0),(85861,0),(1226,0)],[(14,0),(23336,0),(258351,0),(362091,0),(75351,0),(857,0)],[(32,0),(28054,0),(274664,0),(350964,0),(65704,0),(582,0)],[(64,0),(33452,0),(290577,0),(338617,0),(56907,0),(383,0)],[(117,0),(39574,0),(305934,0),(325184,0),(48949,0),(242,0)],[(200,0),(46461,0),(320571,0),(310821,0),(41801,0),(146,0)],[(323,0),(54151,0),(334326,0),(295686,0),(35431,0),(83,0)],[(500,0),(62669,0),(347049,0),(279939,0),(29799,0),(44,0)],[(746,0),(72037,0),(358592,0),(263742,0),(24862,0),(21,0)],[(1080,0),(82264,0),(368819,0),(247259,0),(20569,0),(9,0)],[(1523,0),(93351,0),(377606,0),(230646,0),(16871,0),(3,0)],[(2100,0),(105286,0),(384841,0),(214061,0),(13711,0),(1,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i<;>rfl
theorem rK2(n i:ℕ):rK1 n i=arS 5 n [[(0,0),(0,383),(0,56907),(0,338617),(0,290577),(0,33452),(0,64)],[(0,0),(0,582),(0,65704),(0,350964),(0,274664),(0,28054),(0,32)],[(0,0),(0,857),(0,75351),(0,362091),(0,258351),(0,23336),(0,14)],[(0,0),(0,1226),(0,85861),(0,371856),(0,241806),(0,19246),(0,5)],[(0,0),(0,1713),(0,97224),(0,380149),(0,225179),(0,15734),(0,1)],[(0,0),(0,2342),(0,109432),(0,386852),(0,208632),(0,12742)],[(0,0),(0,3144),(0,122449),(0,391889),(0,192299),(0,10219)],[(0,0),(0,4151),(0,136236),(0,395186),(0,176316),(0,8111)],[(0,0),(0,5401),(0,150731),(0,396701),(0,160801),(0,6366)],[(0,0),(0,6934),(0,165864),(0,396404),(0,145864),(0,4934)],[(0,0),(0,8797),(0,181537),(0,394307),(0,131587),(0,3772)],[(0,0),(0,11039),(0,197644),(0,390434),(0,118044),(0,2839)],[(0,1),(0,13711),(0,214061),(0,384841),(0,105286),(0,2100)],[(0,3),(0,16871),(0,230646),(0,377606),(0,93351),(0,1523)],[(0,9),(0,20569),(0,247259),(0,368819),(0,82264),(0,1080)],[(0,21),(0,24862),(0,263742),(0,358592),(0,72037),(0,746)],[(0,44),(0,29799),(0,279939),(0,347049),(0,62669),(0,500)],[(0,83),(0,35431),(0,295686),(0,334326),(0,54151),(0,323)],[(0,146),(0,41801),(0,310821),(0,320571),(0,46461),(0,200)],[(0,242),(0,48949),(0,325184),(0,305934),(0,39574),(0,117)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i<;>rfl
theorem rK4(n i:ℕ):rK3 n i=arS 5 n [[(0,0),(0,0),(338,0),(9023,0),(22203,0),(8173,0),(263,0)],[(0,0),(0,0),(549,0),(10804,0),(21894,0),(6604,0),(149,0)],[(0,0),(0,0),(853,0),(12663,0),(21193,0),(5213,0),(78,0)],[(0,0),(0,0),(1277,0),(14532,0),(20142,0),(4012,0),(37,0)],[(0,0),(2,0),(1842,0),(16347,0),(18787,0),(3007,0),(15,0)],[(0,0),(8,0),(2573,0),(18028,0),(17198,0),(2188,0),(5,0)],[(0,0),(23,0),(3484,0),(19509,0),(15439,0),(1544,0),(1,0)],[(0,0),(53,0),(4588,0),(20718,0),(13588,0),(1053,0)],[(0,0),(107,0),(5887,0),(21597,0),(11717,0),(692,0)],[(0,0),(197,0),(7372,0),(22102,0),(9892,0),(437,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|_|_|_|_|i<;>rfl
theorem rK6(n i:ℕ):rK5 n i=arS 5 n [[(0,0),(0,0),(0,0),(0,0),(0,0),(0,4),(0,60),(0,60),(0,4)],[(0,0),(0,0),(0,0),(0,0),(0,0),(0,11),(0,75),(0,41),(0,1)],[(0,0),(0,0),(0,0),(0,0),(0,0),(0,24),(0,80),(0,24)],[(0,0),(0,0),(0,0),(0,0),(0,1),(0,41),(0,75),(0,11)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|i<;>rfl
theorem rJX(n m:ℕ):nQ7 n m=ash n m atq:=by
 unfold nQ7
 simp only[rKW,rKY,rK0,rK2,rK4,rK6]
 rfl
end aaa.Biv
end
end
section
noncomputable section
namespace aaa.Biv
def nSZ(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*11+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*75+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*41+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*1+0))))),0)
  | 1=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*24+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*80+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*24+0)))),0)
  | 2=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*41+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*75+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*11+0)))),0)
  | 3=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*4+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*60+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*60+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*4+0)))),0)
  | _=>quiet
 | _=>arS 5 n [[(0,0),(11,0),(75,0),(41,0),(1,0)],[(0,0),(24,0),(80,0),(24,0)],[(1,0),(41,0),(75,0),(11,0)],[(4,0),(60,0),(60,0),(4,0)]] i
def rJZ(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*549+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*10804+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*21894+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*6604+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*149+0)))))))
  | 1=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*853+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*12663+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*21193+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*5213+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*78+0)))))))
  | 2=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*1277+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*14532+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*20142+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*4012+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*37+0)))))))
  | 3=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*2+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*1842+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*16347+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*18787+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*3007+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*15+0)))))))
  | 4=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*8+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*2573+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*18028+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*17198+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*2188+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*5+0)))))))
  | 5=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*23+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*3484+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*19509+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*15439+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*1544+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1+0)))))))
  | 6=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*53+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*4588+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*20718+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*13588+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*1053+0))))))
  | 7=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*107+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*5887+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*21597+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*11717+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*692+0))))))
  | 8=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*197+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*7372+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*22102+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*9892+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*437+0))))))
  | 9=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*338+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*9023+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*22203+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*8173+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*263+0))))))
  | _=>quiet
 | _=>arS 5 n [[(0,0),(0,549),(0,10804),(0,21894),(0,6604),(0,149)],[(0,0),(0,853),(0,12663),(0,21193),(0,5213),(0,78)],[(0,0),(0,1277),(0,14532),(0,20142),(0,4012),(0,37)],[(0,2),(0,1842),(0,16347),(0,18787),(0,3007),(0,15)],[(0,8),(0,2573),(0,18028),(0,17198),(0,2188),(0,5)],[(0,23),(0,3484),(0,19509),(0,15439),(0,1544),(0,1)],[(0,53),(0,4588),(0,20718),(0,13588),(0,1053)],[(0,107),(0,5887),(0,21597),(0,11717),(0,692)],[(0,197),(0,7372),(0,22102),(0,9892),(0,437)],[(0,338),(0,9023),(0,22203),(0,8173),(0,263)]] i
def rJ1(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*6934+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*165864+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*396404+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*145864+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*4934+0)))))),0)
  | 1=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*8797+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*181537+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*394307+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*131587+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*3772+0)))))),0)
  | 2=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*11039+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*197644+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*390434+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*118044+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*2839+0)))))),0)
  | 3=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*13711+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*214061+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*384841+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*105286+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*2100+0)))))),0)
  | 4=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*3+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*16871+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*230646+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*377606+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*93351+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1523+0)))))),0)
  | 5=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*9+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*20569+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*247259+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*368819+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*82264+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1080+0)))))),0)
  | 6=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*21+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*24862+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*263742+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*358592+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*72037+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*746+0)))))),0)
  | 7=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*44+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*29799+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*279939+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*347049+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*62669+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*500+0)))))),0)
  | 8=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*83+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*35431+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*295686+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*334326+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*54151+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*323+0)))))),0)
  | 9=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*146+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*41801+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*310821+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*320571+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*46461+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*200+0)))))),0)
  | 10=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*242+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*48949+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*325184+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*305934+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*39574+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*117+0)))))),0)
  | 11=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*383+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*56907+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*338617+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*290577+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*33452+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*64+0)))))),0)
  | 12=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*582+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*65704+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*350964+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*274664+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*28054+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*32+0)))))),0)
  | 13=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*857+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*75351+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*362091+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*258351+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*23336+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*14+0)))))),0)
  | 14=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1226+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*85861+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*371856+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*241806+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*19246+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*5+0)))))),0)
  | 15=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1713+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*97224+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*380149+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*225179+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*15734+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1+0)))))),0)
  | 16=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*2342+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*109432+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*386852+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*208632+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*12742+0))))),0)
  | 17=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*3144+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*122449+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*391889+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*192299+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*10219+0))))),0)
  | 18=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*4151+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*136236+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*395186+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*176316+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*8111+0))))),0)
  | 19=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*5401+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*150731+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*396701+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*160801+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*6366+0))))),0)
  | _=>quiet
 | _=>arS 5 n [[(0,0),(6934,0),(165864,0),(396404,0),(145864,0),(4934,0)],[(0,0),(8797,0),(181537,0),(394307,0),(131587,0),(3772,0)],[(0,0),(11039,0),(197644,0),(390434,0),(118044,0),(2839,0)],[(1,0),(13711,0),(214061,0),(384841,0),(105286,0),(2100,0)],[(3,0),(16871,0),(230646,0),(377606,0),(93351,0),(1523,0)],[(9,0),(20569,0),(247259,0),(368819,0),(82264,0),(1080,0)],[(21,0),(24862,0),(263742,0),(358592,0),(72037,0),(746,0)],[(44,0),(29799,0),(279939,0),(347049,0),(62669,0),(500,0)],[(83,0),(35431,0),(295686,0),(334326,0),(54151,0),(323,0)],[(146,0),(41801,0),(310821,0),(320571,0),(46461,0),(200,0)],[(242,0),(48949,0),(325184,0),(305934,0),(39574,0),(117,0)],[(383,0),(56907,0),(338617,0),(290577,0),(33452,0),(64,0)],[(582,0),(65704,0),(350964,0),(274664,0),(28054,0),(32,0)],[(857,0),(75351,0),(362091,0),(258351,0),(23336,0),(14,0)],[(1226,0),(85861,0),(371856,0),(241806,0),(19246,0),(5,0)],[(1713,0),(97224,0),(380149,0),(225179,0),(15734,0),(1,0)],[(2342,0),(109432,0),(386852,0),(208632,0),(12742,0)],[(3144,0),(122449,0),(391889,0),(192299,0),(10219,0)],[(4151,0),(136236,0),(395186,0),(176316,0),(8111,0)],[(5401,0),(150731,0),(396701,0),(160801,0),(6366,0)]] i
def rJ3(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*3772+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*131587+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*394307+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*181537+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*8797+0)))))))
  | 1=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*4934+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*145864+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*396404+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*165864+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*6934+0)))))))
  | 2=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*6366+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*160801+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*396701+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*150731+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*5401+0)))))))
  | 3=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*8111+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*176316+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*395186+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*136236+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*4151+0)))))))
  | 4=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*10219+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*192299+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*391889+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*122449+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*3144+0)))))))
  | 5=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*12742+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*208632+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*386852+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*109432+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*2342+0)))))))
  | 6=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*15734+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*225179+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*380149+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*97224+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1713+0)))))))
  | 7=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*5+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*19246+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*241806+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*371856+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*85861+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1226+0)))))))
  | 8=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*14+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*23336+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*258351+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*362091+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*75351+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*857+0)))))))
  | 9=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*32+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*28054+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*274664+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*350964+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*65704+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*582+0)))))))
  | 10=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*64+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*33452+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*290577+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*338617+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*56907+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*383+0)))))))
  | 11=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*117+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*39574+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*305934+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*325184+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*48949+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*242+0)))))))
  | 12=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*200+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*46461+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*320571+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*310821+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*41801+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*146+0)))))))
  | 13=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*323+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*54151+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*334326+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*295686+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*35431+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*83+0)))))))
  | 14=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*500+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*62669+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*347049+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*279939+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*29799+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*44+0)))))))
  | 15=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*746+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*72037+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*358592+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*263742+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*24862+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*21+0)))))))
  | 16=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1080+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*82264+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*368819+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*247259+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*20569+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*9+0)))))))
  | 17=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1523+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*93351+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*377606+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*230646+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*16871+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*3+0)))))))
  | 18=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*2100+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*105286+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*384841+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*214061+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*13711+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1+0)))))))
  | 19=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*2839+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*118044+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*390434+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*197644+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*11039+0))))))
  | _=>quiet
 | _=>arS 5 n [[(0,0),(0,3772),(0,131587),(0,394307),(0,181537),(0,8797)],[(0,0),(0,4934),(0,145864),(0,396404),(0,165864),(0,6934)],[(0,0),(0,6366),(0,160801),(0,396701),(0,150731),(0,5401)],[(0,0),(0,8111),(0,176316),(0,395186),(0,136236),(0,4151)],[(0,0),(0,10219),(0,192299),(0,391889),(0,122449),(0,3144)],[(0,0),(0,12742),(0,208632),(0,386852),(0,109432),(0,2342)],[(0,1),(0,15734),(0,225179),(0,380149),(0,97224),(0,1713)],[(0,5),(0,19246),(0,241806),(0,371856),(0,85861),(0,1226)],[(0,14),(0,23336),(0,258351),(0,362091),(0,75351),(0,857)],[(0,32),(0,28054),(0,274664),(0,350964),(0,65704),(0,582)],[(0,64),(0,33452),(0,290577),(0,338617),(0,56907),(0,383)],[(0,117),(0,39574),(0,305934),(0,325184),(0,48949),(0,242)],[(0,200),(0,46461),(0,320571),(0,310821),(0,41801),(0,146)],[(0,323),(0,54151),(0,334326),(0,295686),(0,35431),(0,83)],[(0,500),(0,62669),(0,347049),(0,279939),(0,29799),(0,44)],[(0,746),(0,72037),(0,358592),(0,263742),(0,24862),(0,21)],[(0,1080),(0,82264),(0,368819),(0,247259),(0,20569),(0,9)],[(0,1523),(0,93351),(0,377606),(0,230646),(0,16871),(0,3)],[(0,2100),(0,105286),(0,384841),(0,214061),(0,13711),(0,1)],[(0,2839),(0,118044),(0,390434),(0,197644),(0,11039)]] i
def rJ5(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*78+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*5213+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*21193+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*12663+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*853+0)))))),0)
  | 1=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*149+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*6604+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*21894+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*10804+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*549+0)))))),0)
  | 2=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*263+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*8173+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*22203+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*9023+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*338+0)))))),0)
  | 3=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*437+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*9892+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*22102+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*7372+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*197+0)))))),0)
  | 4=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*692+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*11717+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*21597+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*5887+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*107+0)))))),0)
  | 5=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*1053+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*13588+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*20718+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*4588+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*53+0)))))),0)
  | 6=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*1544+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*15439+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*19509+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*3484+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*23+0)))))),0)
  | 7=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*5+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*2188+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*17198+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*18028+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*2573+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*8+0)))))),0)
  | 8=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*15+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*3007+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*18787+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*16347+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*1842+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*2+0)))))),0)
  | 9=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*37+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*4012+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*20142+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*14532+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*1277+0))))),0)
  | _=>quiet
 | _=>arS 5 n [[(0,0),(78,0),(5213,0),(21193,0),(12663,0),(853,0)],[(0,0),(149,0),(6604,0),(21894,0),(10804,0),(549,0)],[(0,0),(263,0),(8173,0),(22203,0),(9023,0),(338,0)],[(0,0),(437,0),(9892,0),(22102,0),(7372,0),(197,0)],[(0,0),(692,0),(11717,0),(21597,0),(5887,0),(107,0)],[(0,0),(1053,0),(13588,0),(20718,0),(4588,0),(53,0)],[(1,0),(1544,0),(15439,0),(19509,0),(3484,0),(23,0)],[(5,0),(2188,0),(17198,0),(18028,0),(2573,0),(8,0)],[(15,0),(3007,0),(18787,0),(16347,0),(1842,0),(2,0)],[(37,0),(4012,0),(20142,0),(14532,0),(1277,0)]] i
def rJ7(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>(0,(0+(0+(0+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*24+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*80+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*24+0)))))))
  | 1=>(0,(0+(0+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*1+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*41+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*75+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*11+0)))))))
  | 2=>(0,(0+(0+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*4+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*60+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*60+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*4+0)))))))
  | 3=>(0,(0+(0+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*11+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*75+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*41+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1+0)))))))
  | _=>quiet
 | _=>arS 5 n [[(0,0),(0,0),(0,0),(0,24),(0,80),(0,24)],[(0,0),(0,0),(0,1),(0,41),(0,75),(0,11)],[(0,0),(0,0),(0,4),(0,60),(0,60),(0,4)],[(0,0),(0,0),(0,11),(0,75),(0,41),(0,1)]] i
def nQ2(n m:ℕ):=
 (aax (if 0*n≤m then ap2 (aqb 0 n) (nSZ ((m-0*n)/4) ((m-0*n)%4)) else quiet) (aax (if 3*n≤m then ap2 (aqb 0 n) (rJZ ((m-3*n)/10) ((m-3*n)%10)) else quiet) (aax (if 4*n≤m then ap2 (aqb 0 n) (rJ1 ((m-4*n)/20) ((m-4*n)%20)) else quiet) (aax (if 8*n≤m then ap2 (aqb 0 n) (rJ3 ((m-8*n)/20) ((m-8*n)%20)) else quiet) (aax (if 9*n≤m then ap2 (aqb 0 n) (rJ5 ((m-9*n)/10) ((m-9*n)%10)) else quiet) (aax (if 12*n≤m then ap2 (aqb 0 n) (rJ7 ((m-12*n)/4) ((m-12*n)%4)) else quiet) quiet))))))
theorem rJY(n i:ℕ):nSZ n i=arS 5 n [[(0,0),(11,0),(75,0),(41,0),(1,0)],[(0,0),(24,0),(80,0),(24,0)],[(1,0),(41,0),(75,0),(11,0)],[(4,0),(60,0),(60,0),(4,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|i<;>rfl
theorem rJ0(n i:ℕ):rJZ n i=arS 5 n [[(0,0),(0,549),(0,10804),(0,21894),(0,6604),(0,149)],[(0,0),(0,853),(0,12663),(0,21193),(0,5213),(0,78)],[(0,0),(0,1277),(0,14532),(0,20142),(0,4012),(0,37)],[(0,2),(0,1842),(0,16347),(0,18787),(0,3007),(0,15)],[(0,8),(0,2573),(0,18028),(0,17198),(0,2188),(0,5)],[(0,23),(0,3484),(0,19509),(0,15439),(0,1544),(0,1)],[(0,53),(0,4588),(0,20718),(0,13588),(0,1053)],[(0,107),(0,5887),(0,21597),(0,11717),(0,692)],[(0,197),(0,7372),(0,22102),(0,9892),(0,437)],[(0,338),(0,9023),(0,22203),(0,8173),(0,263)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|_|_|_|_|i<;>rfl
theorem rJ2(n i:ℕ):rJ1 n i=arS 5 n [[(0,0),(6934,0),(165864,0),(396404,0),(145864,0),(4934,0)],[(0,0),(8797,0),(181537,0),(394307,0),(131587,0),(3772,0)],[(0,0),(11039,0),(197644,0),(390434,0),(118044,0),(2839,0)],[(1,0),(13711,0),(214061,0),(384841,0),(105286,0),(2100,0)],[(3,0),(16871,0),(230646,0),(377606,0),(93351,0),(1523,0)],[(9,0),(20569,0),(247259,0),(368819,0),(82264,0),(1080,0)],[(21,0),(24862,0),(263742,0),(358592,0),(72037,0),(746,0)],[(44,0),(29799,0),(279939,0),(347049,0),(62669,0),(500,0)],[(83,0),(35431,0),(295686,0),(334326,0),(54151,0),(323,0)],[(146,0),(41801,0),(310821,0),(320571,0),(46461,0),(200,0)],[(242,0),(48949,0),(325184,0),(305934,0),(39574,0),(117,0)],[(383,0),(56907,0),(338617,0),(290577,0),(33452,0),(64,0)],[(582,0),(65704,0),(350964,0),(274664,0),(28054,0),(32,0)],[(857,0),(75351,0),(362091,0),(258351,0),(23336,0),(14,0)],[(1226,0),(85861,0),(371856,0),(241806,0),(19246,0),(5,0)],[(1713,0),(97224,0),(380149,0),(225179,0),(15734,0),(1,0)],[(2342,0),(109432,0),(386852,0),(208632,0),(12742,0)],[(3144,0),(122449,0),(391889,0),(192299,0),(10219,0)],[(4151,0),(136236,0),(395186,0),(176316,0),(8111,0)],[(5401,0),(150731,0),(396701,0),(160801,0),(6366,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i<;>rfl
theorem rJ4(n i:ℕ):rJ3 n i=arS 5 n [[(0,0),(0,3772),(0,131587),(0,394307),(0,181537),(0,8797)],[(0,0),(0,4934),(0,145864),(0,396404),(0,165864),(0,6934)],[(0,0),(0,6366),(0,160801),(0,396701),(0,150731),(0,5401)],[(0,0),(0,8111),(0,176316),(0,395186),(0,136236),(0,4151)],[(0,0),(0,10219),(0,192299),(0,391889),(0,122449),(0,3144)],[(0,0),(0,12742),(0,208632),(0,386852),(0,109432),(0,2342)],[(0,1),(0,15734),(0,225179),(0,380149),(0,97224),(0,1713)],[(0,5),(0,19246),(0,241806),(0,371856),(0,85861),(0,1226)],[(0,14),(0,23336),(0,258351),(0,362091),(0,75351),(0,857)],[(0,32),(0,28054),(0,274664),(0,350964),(0,65704),(0,582)],[(0,64),(0,33452),(0,290577),(0,338617),(0,56907),(0,383)],[(0,117),(0,39574),(0,305934),(0,325184),(0,48949),(0,242)],[(0,200),(0,46461),(0,320571),(0,310821),(0,41801),(0,146)],[(0,323),(0,54151),(0,334326),(0,295686),(0,35431),(0,83)],[(0,500),(0,62669),(0,347049),(0,279939),(0,29799),(0,44)],[(0,746),(0,72037),(0,358592),(0,263742),(0,24862),(0,21)],[(0,1080),(0,82264),(0,368819),(0,247259),(0,20569),(0,9)],[(0,1523),(0,93351),(0,377606),(0,230646),(0,16871),(0,3)],[(0,2100),(0,105286),(0,384841),(0,214061),(0,13711),(0,1)],[(0,2839),(0,118044),(0,390434),(0,197644),(0,11039)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i<;>rfl
theorem rJ6(n i:ℕ):rJ5 n i=arS 5 n [[(0,0),(78,0),(5213,0),(21193,0),(12663,0),(853,0)],[(0,0),(149,0),(6604,0),(21894,0),(10804,0),(549,0)],[(0,0),(263,0),(8173,0),(22203,0),(9023,0),(338,0)],[(0,0),(437,0),(9892,0),(22102,0),(7372,0),(197,0)],[(0,0),(692,0),(11717,0),(21597,0),(5887,0),(107,0)],[(0,0),(1053,0),(13588,0),(20718,0),(4588,0),(53,0)],[(1,0),(1544,0),(15439,0),(19509,0),(3484,0),(23,0)],[(5,0),(2188,0),(17198,0),(18028,0),(2573,0),(8,0)],[(15,0),(3007,0),(18787,0),(16347,0),(1842,0),(2,0)],[(37,0),(4012,0),(20142,0),(14532,0),(1277,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|_|_|_|_|i<;>rfl
theorem rJ8(n i:ℕ):rJ7 n i=arS 5 n [[(0,0),(0,0),(0,0),(0,24),(0,80),(0,24)],[(0,0),(0,0),(0,1),(0,41),(0,75),(0,11)],[(0,0),(0,0),(0,4),(0,60),(0,60),(0,4)],[(0,0),(0,0),(0,11),(0,75),(0,41),(0,1)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|i<;>rfl
theorem rJS(n m:ℕ):nQ2 n m=ash n m atl:=by
 unfold nQ2
 simp only[rJY,rJ0,rJ2,rJ4,rJ6,rJ8]
 rfl
def rJ9(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*11+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*75+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*41+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*1+0))))),0)
  | 1=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*24+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*80+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*24+0)))),0)
  | 2=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*41+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*75+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*11+0)))),0)
  | 3=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*4+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*60+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*60+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*4+0)))),0)
  | _=>quiet
 | _=>arS 5 n [[(0,0),(11,0),(75,0),(41,0),(1,0)],[(0,0),(24,0),(80,0),(24,0)],[(1,0),(41,0),(75,0),(11,0)],[(4,0),(60,0),(60,0),(4,0)]] i
def rKb(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*437+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*9892+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*22102+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*7372+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*197+0)))))))
  | 1=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*692+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*11717+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*21597+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*5887+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*107+0)))))))
  | 2=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*1053+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*13588+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*20718+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*4588+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*53+0)))))))
  | 3=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*1544+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*15439+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*19509+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*3484+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*23+0)))))))
  | 4=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*5+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*2188+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*17198+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*18028+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*2573+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*8+0)))))))
  | 5=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*15+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*3007+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*18787+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*16347+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*1842+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*2+0)))))))
  | 6=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*37+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*4012+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*20142+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*14532+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*1277+0))))))
  | 7=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*78+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*5213+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*21193+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*12663+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*853+0))))))
  | 8=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*149+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*6604+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*21894+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*10804+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*549+0))))))
  | 9=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*263+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*8173+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*22203+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*9023+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*338+0))))))
  | _=>quiet
 | _=>arS 5 n [[(0,0),(0,437),(0,9892),(0,22102),(0,7372),(0,197)],[(0,0),(0,692),(0,11717),(0,21597),(0,5887),(0,107)],[(0,0),(0,1053),(0,13588),(0,20718),(0,4588),(0,53)],[(0,1),(0,1544),(0,15439),(0,19509),(0,3484),(0,23)],[(0,5),(0,2188),(0,17198),(0,18028),(0,2573),(0,8)],[(0,15),(0,3007),(0,18787),(0,16347),(0,1842),(0,2)],[(0,37),(0,4012),(0,20142),(0,14532),(0,1277)],[(0,78),(0,5213),(0,21193),(0,12663),(0,853)],[(0,149),(0,6604),(0,21894),(0,10804),(0,549)],[(0,263),(0,8173),(0,22203),(0,9023),(0,338)]] i
def rKd(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*5867+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*155732+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*396802+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*155732+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*5867+0)))))),0)
  | 1=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*7504+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*171059+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*395899+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*141009+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*4529+0)))))),0)
  | 2=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*9486+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*186896+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*393196+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*126976+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*3446+0)))))),0)
  | 3=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*11866+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*203121+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*388741+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*113691+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*2581+0)))))),0)
  | 4=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*14694+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*219614+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*382584+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*101209+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1898+0)))))),0)
  | 5=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*4+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*18027+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*236227+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*374817+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*89557+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1368+0)))))),0)
  | 6=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*11+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*21919+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*252814+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*365534+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*78759+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*963+0)))))),0)
  | 7=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*26+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*26421+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*269221+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*354851+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*68821+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*660+0)))))),0)
  | 8=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*53+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*31586+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*285286+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*342896+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*59741+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*438+0)))))),0)
  | 9=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*99+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*37459+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*300849+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*329809+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*51504+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*280+0)))))),0)
  | 10=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*171+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*44087+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*315742+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*315742+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*44087+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*171+0)))))),0)
  | 11=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*280+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*51504+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*329809+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*300849+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*37459+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*99+0)))))),0)
  | 12=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*438+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*59741+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*342896+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*285286+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*31586+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*53+0)))))),0)
  | 13=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*660+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*68821+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*354851+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*269221+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*26421+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*26+0)))))),0)
  | 14=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*963+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*78759+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*365534+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*252814+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*21919+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*11+0)))))),0)
  | 15=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1368+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*89557+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*374817+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*236227+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*18027+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*4+0)))))),0)
  | 16=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1898+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*101209+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*382584+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*219614+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*14694+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1+0)))))),0)
  | 17=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*2581+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*113691+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*388741+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*203121+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*11866+0))))),0)
  | 18=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*3446+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*126976+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*393196+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*186896+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*9486+0))))),0)
  | 19=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*4529+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*141009+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*395899+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*171059+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*7504+0))))),0)
  | _=>quiet
 | _=>arS 5 n [[(0,0),(5867,0),(155732,0),(396802,0),(155732,0),(5867,0)],[(0,0),(7504,0),(171059,0),(395899,0),(141009,0),(4529,0)],[(0,0),(9486,0),(186896,0),(393196,0),(126976,0),(3446,0)],[(0,0),(11866,0),(203121,0),(388741,0),(113691,0),(2581,0)],[(1,0),(14694,0),(219614,0),(382584,0),(101209,0),(1898,0)],[(4,0),(18027,0),(236227,0),(374817,0),(89557,0),(1368,0)],[(11,0),(21919,0),(252814,0),(365534,0),(78759,0),(963,0)],[(26,0),(26421,0),(269221,0),(354851,0),(68821,0),(660,0)],[(53,0),(31586,0),(285286,0),(342896,0),(59741,0),(438,0)],[(99,0),(37459,0),(300849,0),(329809,0),(51504,0),(280,0)],[(171,0),(44087,0),(315742,0),(315742,0),(44087,0),(171,0)],[(280,0),(51504,0),(329809,0),(300849,0),(37459,0),(99,0)],[(438,0),(59741,0),(342896,0),(285286,0),(31586,0),(53,0)],[(660,0),(68821,0),(354851,0),(269221,0),(26421,0),(26,0)],[(963,0),(78759,0),(365534,0),(252814,0),(21919,0),(11,0)],[(1368,0),(89557,0),(374817,0),(236227,0),(18027,0),(4,0)],[(1898,0),(101209,0),(382584,0),(219614,0),(14694,0),(1,0)],[(2581,0),(113691,0),(388741,0),(203121,0),(11866,0)],[(3446,0),(126976,0),(393196,0),(186896,0),(9486,0)],[(4529,0),(141009,0),(395899,0),(171059,0),(7504,0)]] i
def rKf(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*2581+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*113691+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*388741+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*203121+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*11866+0)))))))
  | 1=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*3446+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*126976+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*393196+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*186896+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*9486+0)))))))
  | 2=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*4529+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*141009+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*395899+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*171059+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*7504+0)))))))
  | 3=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*5867+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*155732+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*396802+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*155732+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*5867+0)))))))
  | 4=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*7504+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*171059+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*395899+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*141009+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*4529+0)))))))
  | 5=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*9486+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*186896+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*393196+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*126976+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*3446+0)))))))
  | 6=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*11866+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*203121+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*388741+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*113691+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*2581+0)))))))
  | 7=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*14694+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*219614+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*382584+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*101209+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1898+0)))))))
  | 8=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*4+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*18027+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*236227+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*374817+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*89557+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1368+0)))))))
  | 9=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*11+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*21919+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*252814+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*365534+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*78759+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*963+0)))))))
  | 10=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*26+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*26421+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*269221+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*354851+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*68821+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*660+0)))))))
  | 11=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*53+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*31586+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*285286+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*342896+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*59741+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*438+0)))))))
  | 12=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*99+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*37459+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*300849+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*329809+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*51504+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*280+0)))))))
  | 13=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*171+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*44087+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*315742+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*315742+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*44087+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*171+0)))))))
  | 14=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*280+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*51504+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*329809+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*300849+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*37459+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*99+0)))))))
  | 15=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*438+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*59741+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*342896+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*285286+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*31586+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*53+0)))))))
  | 16=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*660+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*68821+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*354851+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*269221+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*26421+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*26+0)))))))
  | 17=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*963+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*78759+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*365534+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*252814+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*21919+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*11+0)))))))
  | 18=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1368+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*89557+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*374817+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*236227+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*18027+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*4+0)))))))
  | 19=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1898+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*101209+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*382584+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*219614+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*14694+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1+0)))))))
  | _=>quiet
 | _=>arS 5 n [[(0,0),(0,2581),(0,113691),(0,388741),(0,203121),(0,11866)],[(0,0),(0,3446),(0,126976),(0,393196),(0,186896),(0,9486)],[(0,0),(0,4529),(0,141009),(0,395899),(0,171059),(0,7504)],[(0,0),(0,5867),(0,155732),(0,396802),(0,155732),(0,5867)],[(0,0),(0,7504),(0,171059),(0,395899),(0,141009),(0,4529)],[(0,0),(0,9486),(0,186896),(0,393196),(0,126976),(0,3446)],[(0,0),(0,11866),(0,203121),(0,388741),(0,113691),(0,2581)],[(0,1),(0,14694),(0,219614),(0,382584),(0,101209),(0,1898)],[(0,4),(0,18027),(0,236227),(0,374817),(0,89557),(0,1368)],[(0,11),(0,21919),(0,252814),(0,365534),(0,78759),(0,963)],[(0,26),(0,26421),(0,269221),(0,354851),(0,68821),(0,660)],[(0,53),(0,31586),(0,285286),(0,342896),(0,59741),(0,438)],[(0,99),(0,37459),(0,300849),(0,329809),(0,51504),(0,280)],[(0,171),(0,44087),(0,315742),(0,315742),(0,44087),(0,171)],[(0,280),(0,51504),(0,329809),(0,300849),(0,37459),(0,99)],[(0,438),(0,59741),(0,342896),(0,285286),(0,31586),(0,53)],[(0,660),(0,68821),(0,354851),(0,269221),(0,26421),(0,26)],[(0,963),(0,78759),(0,365534),(0,252814),(0,21919),(0,11)],[(0,1368),(0,89557),(0,374817),(0,236227),(0,18027),(0,4)],[(0,1898),(0,101209),(0,382584),(0,219614),(0,14694),(0,1)]] i
def rKh(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*23+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*3484+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*19509+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*15439+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1544+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*1+0))))))),0)
  | 1=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*53+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*4588+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*20718+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*13588+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1053+0)))))),0)
  | 2=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*107+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*5887+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*21597+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*11717+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*692+0)))))),0)
  | 3=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*197+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*7372+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*22102+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*9892+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*437+0)))))),0)
  | 4=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*338+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*9023+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*22203+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*8173+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*263+0)))))),0)
  | 5=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*549+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*10804+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*21894+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*6604+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*149+0)))))),0)
  | 6=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*853+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*12663+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*21193+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*5213+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*78+0)))))),0)
  | 7=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*1277+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*14532+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*20142+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*4012+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*37+0)))))),0)
  | 8=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*2+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*1842+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*16347+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*18787+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*3007+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*15+0)))))),0)
  | 9=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*8+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*2573+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*18028+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*17198+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*2188+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*5+0)))))),0)
  | _=>quiet
 | _=>arS 5 n [[(0,0),(23,0),(3484,0),(19509,0),(15439,0),(1544,0),(1,0)],[(0,0),(53,0),(4588,0),(20718,0),(13588,0),(1053,0)],[(0,0),(107,0),(5887,0),(21597,0),(11717,0),(692,0)],[(0,0),(197,0),(7372,0),(22102,0),(9892,0),(437,0)],[(0,0),(338,0),(9023,0),(22203,0),(8173,0),(263,0)],[(0,0),(549,0),(10804,0),(21894,0),(6604,0),(149,0)],[(0,0),(853,0),(12663,0),(21193,0),(5213,0),(78,0)],[(0,0),(1277,0),(14532,0),(20142,0),(4012,0),(37,0)],[(2,0),(1842,0),(16347,0),(18787,0),(3007,0),(15,0)],[(8,0),(2573,0),(18028,0),(17198,0),(2188,0),(5,0)]] i
def rKj(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>(0,(0+(0+(0+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*4+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*60+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*60+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*4+0))))))))
  | 1=>(0,(0+(0+(0+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*11+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*75+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*41+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*1+0))))))))
  | 2=>(0,(0+(0+(0+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*24+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*80+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*24+0)))))))
  | 3=>(0,(0+(0+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*1+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*41+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*75+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*11+0)))))))
  | _=>quiet
 | _=>arS 5 n [[(0,0),(0,0),(0,0),(0,4),(0,60),(0,60),(0,4)],[(0,0),(0,0),(0,0),(0,11),(0,75),(0,41),(0,1)],[(0,0),(0,0),(0,0),(0,24),(0,80),(0,24)],[(0,0),(0,0),(0,1),(0,41),(0,75),(0,11)]] i
def nQ3(n m:ℕ):=
 (aax (if 0*n≤m then ap2 (aqb 0 n) (rJ9 ((m-0*n)/4) ((m-0*n)%4)) else quiet) (aax (if 3*n≤m then ap2 (aqb 0 n) (rKb ((m-3*n)/10) ((m-3*n)%10)) else quiet) (aax (if 4*n≤m then ap2 (aqb 0 n) (rKd ((m-4*n)/20) ((m-4*n)%20)) else quiet) (aax (if 8*n≤m then ap2 (aqb 0 n) (rKf ((m-8*n)/20) ((m-8*n)%20)) else quiet) (aax (if 9*n≤m then ap2 (aqb 0 n) (rKh ((m-9*n)/10) ((m-9*n)%10)) else quiet) (aax (if 12*n≤m then ap2 (aqb 0 n) (rKj ((m-12*n)/4) ((m-12*n)%4)) else quiet) quiet))))))
theorem rKa(n i:ℕ):rJ9 n i=arS 5 n [[(0,0),(11,0),(75,0),(41,0),(1,0)],[(0,0),(24,0),(80,0),(24,0)],[(1,0),(41,0),(75,0),(11,0)],[(4,0),(60,0),(60,0),(4,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|i<;>rfl
theorem rKc(n i:ℕ):rKb n i=arS 5 n [[(0,0),(0,437),(0,9892),(0,22102),(0,7372),(0,197)],[(0,0),(0,692),(0,11717),(0,21597),(0,5887),(0,107)],[(0,0),(0,1053),(0,13588),(0,20718),(0,4588),(0,53)],[(0,1),(0,1544),(0,15439),(0,19509),(0,3484),(0,23)],[(0,5),(0,2188),(0,17198),(0,18028),(0,2573),(0,8)],[(0,15),(0,3007),(0,18787),(0,16347),(0,1842),(0,2)],[(0,37),(0,4012),(0,20142),(0,14532),(0,1277)],[(0,78),(0,5213),(0,21193),(0,12663),(0,853)],[(0,149),(0,6604),(0,21894),(0,10804),(0,549)],[(0,263),(0,8173),(0,22203),(0,9023),(0,338)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|_|_|_|_|i<;>rfl
theorem rKe(n i:ℕ):rKd n i=arS 5 n [[(0,0),(5867,0),(155732,0),(396802,0),(155732,0),(5867,0)],[(0,0),(7504,0),(171059,0),(395899,0),(141009,0),(4529,0)],[(0,0),(9486,0),(186896,0),(393196,0),(126976,0),(3446,0)],[(0,0),(11866,0),(203121,0),(388741,0),(113691,0),(2581,0)],[(1,0),(14694,0),(219614,0),(382584,0),(101209,0),(1898,0)],[(4,0),(18027,0),(236227,0),(374817,0),(89557,0),(1368,0)],[(11,0),(21919,0),(252814,0),(365534,0),(78759,0),(963,0)],[(26,0),(26421,0),(269221,0),(354851,0),(68821,0),(660,0)],[(53,0),(31586,0),(285286,0),(342896,0),(59741,0),(438,0)],[(99,0),(37459,0),(300849,0),(329809,0),(51504,0),(280,0)],[(171,0),(44087,0),(315742,0),(315742,0),(44087,0),(171,0)],[(280,0),(51504,0),(329809,0),(300849,0),(37459,0),(99,0)],[(438,0),(59741,0),(342896,0),(285286,0),(31586,0),(53,0)],[(660,0),(68821,0),(354851,0),(269221,0),(26421,0),(26,0)],[(963,0),(78759,0),(365534,0),(252814,0),(21919,0),(11,0)],[(1368,0),(89557,0),(374817,0),(236227,0),(18027,0),(4,0)],[(1898,0),(101209,0),(382584,0),(219614,0),(14694,0),(1,0)],[(2581,0),(113691,0),(388741,0),(203121,0),(11866,0)],[(3446,0),(126976,0),(393196,0),(186896,0),(9486,0)],[(4529,0),(141009,0),(395899,0),(171059,0),(7504,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i<;>rfl
theorem rKg(n i:ℕ):rKf n i=arS 5 n [[(0,0),(0,2581),(0,113691),(0,388741),(0,203121),(0,11866)],[(0,0),(0,3446),(0,126976),(0,393196),(0,186896),(0,9486)],[(0,0),(0,4529),(0,141009),(0,395899),(0,171059),(0,7504)],[(0,0),(0,5867),(0,155732),(0,396802),(0,155732),(0,5867)],[(0,0),(0,7504),(0,171059),(0,395899),(0,141009),(0,4529)],[(0,0),(0,9486),(0,186896),(0,393196),(0,126976),(0,3446)],[(0,0),(0,11866),(0,203121),(0,388741),(0,113691),(0,2581)],[(0,1),(0,14694),(0,219614),(0,382584),(0,101209),(0,1898)],[(0,4),(0,18027),(0,236227),(0,374817),(0,89557),(0,1368)],[(0,11),(0,21919),(0,252814),(0,365534),(0,78759),(0,963)],[(0,26),(0,26421),(0,269221),(0,354851),(0,68821),(0,660)],[(0,53),(0,31586),(0,285286),(0,342896),(0,59741),(0,438)],[(0,99),(0,37459),(0,300849),(0,329809),(0,51504),(0,280)],[(0,171),(0,44087),(0,315742),(0,315742),(0,44087),(0,171)],[(0,280),(0,51504),(0,329809),(0,300849),(0,37459),(0,99)],[(0,438),(0,59741),(0,342896),(0,285286),(0,31586),(0,53)],[(0,660),(0,68821),(0,354851),(0,269221),(0,26421),(0,26)],[(0,963),(0,78759),(0,365534),(0,252814),(0,21919),(0,11)],[(0,1368),(0,89557),(0,374817),(0,236227),(0,18027),(0,4)],[(0,1898),(0,101209),(0,382584),(0,219614),(0,14694),(0,1)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i<;>rfl
theorem rKi(n i:ℕ):rKh n i=arS 5 n [[(0,0),(23,0),(3484,0),(19509,0),(15439,0),(1544,0),(1,0)],[(0,0),(53,0),(4588,0),(20718,0),(13588,0),(1053,0)],[(0,0),(107,0),(5887,0),(21597,0),(11717,0),(692,0)],[(0,0),(197,0),(7372,0),(22102,0),(9892,0),(437,0)],[(0,0),(338,0),(9023,0),(22203,0),(8173,0),(263,0)],[(0,0),(549,0),(10804,0),(21894,0),(6604,0),(149,0)],[(0,0),(853,0),(12663,0),(21193,0),(5213,0),(78,0)],[(0,0),(1277,0),(14532,0),(20142,0),(4012,0),(37,0)],[(2,0),(1842,0),(16347,0),(18787,0),(3007,0),(15,0)],[(8,0),(2573,0),(18028,0),(17198,0),(2188,0),(5,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|_|_|_|_|i<;>rfl
theorem rKk(n i:ℕ):rKj n i=arS 5 n [[(0,0),(0,0),(0,0),(0,4),(0,60),(0,60),(0,4)],[(0,0),(0,0),(0,0),(0,11),(0,75),(0,41),(0,1)],[(0,0),(0,0),(0,0),(0,24),(0,80),(0,24)],[(0,0),(0,0),(0,1),(0,41),(0,75),(0,11)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|i<;>rfl
theorem rJT(n m:ℕ):nQ3 n m=ash n m atm:=by
 unfold nQ3
 simp only[rKa,rKc,rKe,rKg,rKi,rKk]
 rfl
def rKl(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*11+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*75+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*41+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*1+0))))),0)
  | 1=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*24+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*80+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*24+0)))),0)
  | 2=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*41+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*75+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*11+0)))),0)
  | 3=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*4+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*60+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*60+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*4+0)))),0)
  | _=>quiet
 | _=>arS 5 n [[(0,0),(11,0),(75,0),(41,0),(1,0)],[(0,0),(24,0),(80,0),(24,0)],[(1,0),(41,0),(75,0),(11,0)],[(4,0),(60,0),(60,0),(4,0)]] i
def rKn(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*338+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*9023+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*22203+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*8173+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*263+0)))))))
  | 1=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*549+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*10804+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*21894+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*6604+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*149+0)))))))
  | 2=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*853+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*12663+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*21193+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*5213+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*78+0)))))))
  | 3=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*1277+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*14532+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*20142+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*4012+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*37+0)))))))
  | 4=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*2+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*1842+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*16347+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*18787+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*3007+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*15+0)))))))
  | 5=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*8+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*2573+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*18028+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*17198+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*2188+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*5+0)))))))
  | 6=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*23+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*3484+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*19509+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*15439+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*1544+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1+0)))))))
  | 7=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*53+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*4588+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*20718+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*13588+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*1053+0))))))
  | 8=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*107+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*5887+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*21597+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*11717+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*692+0))))))
  | 9=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*197+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*7372+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*22102+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*9892+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*437+0))))))
  | _=>quiet
 | _=>arS 5 n [[(0,0),(0,338),(0,9023),(0,22203),(0,8173),(0,263)],[(0,0),(0,549),(0,10804),(0,21894),(0,6604),(0,149)],[(0,0),(0,853),(0,12663),(0,21193),(0,5213),(0,78)],[(0,0),(0,1277),(0,14532),(0,20142),(0,4012),(0,37)],[(0,2),(0,1842),(0,16347),(0,18787),(0,3007),(0,15)],[(0,8),(0,2573),(0,18028),(0,17198),(0,2188),(0,5)],[(0,23),(0,3484),(0,19509),(0,15439),(0,1544),(0,1)],[(0,53),(0,4588),(0,20718),(0,13588),(0,1053)],[(0,107),(0,5887),(0,21597),(0,11717),(0,692)],[(0,197),(0,7372),(0,22102),(0,9892),(0,437)]] i
def rKp(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*4934+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*145864+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*396404+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*165864+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*6934+0)))))),0)
  | 1=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*6366+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*160801+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*396701+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*150731+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*5401+0)))))),0)
  | 2=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*8111+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*176316+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*395186+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*136236+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*4151+0)))))),0)
  | 3=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*10219+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*192299+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*391889+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*122449+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*3144+0)))))),0)
  | 4=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*12742+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*208632+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*386852+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*109432+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*2342+0)))))),0)
  | 5=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*15734+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*225179+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*380149+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*97224+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1713+0)))))),0)
  | 6=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*5+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*19246+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*241806+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*371856+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*85861+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1226+0)))))),0)
  | 7=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*14+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*23336+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*258351+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*362091+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*75351+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*857+0)))))),0)
  | 8=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*32+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*28054+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*274664+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*350964+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*65704+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*582+0)))))),0)
  | 9=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*64+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*33452+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*290577+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*338617+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*56907+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*383+0)))))),0)
  | 10=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*117+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*39574+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*305934+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*325184+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*48949+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*242+0)))))),0)
  | 11=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*200+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*46461+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*320571+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*310821+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*41801+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*146+0)))))),0)
  | 12=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*323+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*54151+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*334326+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*295686+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*35431+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*83+0)))))),0)
  | 13=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*500+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*62669+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*347049+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*279939+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*29799+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*44+0)))))),0)
  | 14=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*746+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*72037+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*358592+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*263742+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*24862+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*21+0)))))),0)
  | 15=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1080+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*82264+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*368819+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*247259+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*20569+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*9+0)))))),0)
  | 16=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1523+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*93351+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*377606+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*230646+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*16871+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*3+0)))))),0)
  | 17=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*2100+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*105286+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*384841+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*214061+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*13711+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1+0)))))),0)
  | 18=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*2839+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*118044+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*390434+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*197644+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*11039+0))))),0)
  | 19=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*3772+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*131587+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*394307+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*181537+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*8797+0))))),0)
  | _=>quiet
 | _=>arS 5 n [[(0,0),(4934,0),(145864,0),(396404,0),(165864,0),(6934,0)],[(0,0),(6366,0),(160801,0),(396701,0),(150731,0),(5401,0)],[(0,0),(8111,0),(176316,0),(395186,0),(136236,0),(4151,0)],[(0,0),(10219,0),(192299,0),(391889,0),(122449,0),(3144,0)],[(0,0),(12742,0),(208632,0),(386852,0),(109432,0),(2342,0)],[(1,0),(15734,0),(225179,0),(380149,0),(97224,0),(1713,0)],[(5,0),(19246,0),(241806,0),(371856,0),(85861,0),(1226,0)],[(14,0),(23336,0),(258351,0),(362091,0),(75351,0),(857,0)],[(32,0),(28054,0),(274664,0),(350964,0),(65704,0),(582,0)],[(64,0),(33452,0),(290577,0),(338617,0),(56907,0),(383,0)],[(117,0),(39574,0),(305934,0),(325184,0),(48949,0),(242,0)],[(200,0),(46461,0),(320571,0),(310821,0),(41801,0),(146,0)],[(323,0),(54151,0),(334326,0),(295686,0),(35431,0),(83,0)],[(500,0),(62669,0),(347049,0),(279939,0),(29799,0),(44,0)],[(746,0),(72037,0),(358592,0),(263742,0),(24862,0),(21,0)],[(1080,0),(82264,0),(368819,0),(247259,0),(20569,0),(9,0)],[(1523,0),(93351,0),(377606,0),(230646,0),(16871,0),(3,0)],[(2100,0),(105286,0),(384841,0),(214061,0),(13711,0),(1,0)],[(2839,0),(118044,0),(390434,0),(197644,0),(11039,0)],[(3772,0),(131587,0),(394307,0),(181537,0),(8797,0)]] i
def rKr(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*1713+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*97224+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*380149+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*225179+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*15734+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*1+0))))))))
  | 1=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*2342+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*109432+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*386852+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*208632+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*12742+0)))))))
  | 2=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*3144+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*122449+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*391889+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*192299+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*10219+0)))))))
  | 3=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*4151+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*136236+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*395186+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*176316+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*8111+0)))))))
  | 4=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*5401+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*150731+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*396701+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*160801+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*6366+0)))))))
  | 5=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*6934+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*165864+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*396404+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*145864+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*4934+0)))))))
  | 6=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*8797+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*181537+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*394307+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*131587+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*3772+0)))))))
  | 7=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*11039+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*197644+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*390434+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*118044+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*2839+0)))))))
  | 8=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*13711+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*214061+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*384841+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*105286+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*2100+0)))))))
  | 9=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*3+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*16871+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*230646+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*377606+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*93351+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1523+0)))))))
  | 10=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*9+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*20569+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*247259+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*368819+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*82264+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1080+0)))))))
  | 11=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*21+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*24862+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*263742+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*358592+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*72037+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*746+0)))))))
  | 12=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*44+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*29799+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*279939+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*347049+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*62669+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*500+0)))))))
  | 13=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*83+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*35431+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*295686+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*334326+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*54151+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*323+0)))))))
  | 14=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*146+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*41801+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*310821+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*320571+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*46461+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*200+0)))))))
  | 15=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*242+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*48949+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*325184+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*305934+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*39574+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*117+0)))))))
  | 16=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*383+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*56907+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*338617+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*290577+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*33452+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*64+0)))))))
  | 17=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*582+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*65704+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*350964+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*274664+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*28054+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*32+0)))))))
  | 18=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*857+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*75351+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*362091+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*258351+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*23336+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*14+0)))))))
  | 19=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1226+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*85861+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*371856+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*241806+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*19246+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*5+0)))))))
  | _=>quiet
 | _=>arS 5 n [[(0,0),(0,1713),(0,97224),(0,380149),(0,225179),(0,15734),(0,1)],[(0,0),(0,2342),(0,109432),(0,386852),(0,208632),(0,12742)],[(0,0),(0,3144),(0,122449),(0,391889),(0,192299),(0,10219)],[(0,0),(0,4151),(0,136236),(0,395186),(0,176316),(0,8111)],[(0,0),(0,5401),(0,150731),(0,396701),(0,160801),(0,6366)],[(0,0),(0,6934),(0,165864),(0,396404),(0,145864),(0,4934)],[(0,0),(0,8797),(0,181537),(0,394307),(0,131587),(0,3772)],[(0,0),(0,11039),(0,197644),(0,390434),(0,118044),(0,2839)],[(0,1),(0,13711),(0,214061),(0,384841),(0,105286),(0,2100)],[(0,3),(0,16871),(0,230646),(0,377606),(0,93351),(0,1523)],[(0,9),(0,20569),(0,247259),(0,368819),(0,82264),(0,1080)],[(0,21),(0,24862),(0,263742),(0,358592),(0,72037),(0,746)],[(0,44),(0,29799),(0,279939),(0,347049),(0,62669),(0,500)],[(0,83),(0,35431),(0,295686),(0,334326),(0,54151),(0,323)],[(0,146),(0,41801),(0,310821),(0,320571),(0,46461),(0,200)],[(0,242),(0,48949),(0,325184),(0,305934),(0,39574),(0,117)],[(0,383),(0,56907),(0,338617),(0,290577),(0,33452),(0,64)],[(0,582),(0,65704),(0,350964),(0,274664),(0,28054),(0,32)],[(0,857),(0,75351),(0,362091),(0,258351),(0,23336),(0,14)],[(0,1226),(0,85861),(0,371856),(0,241806),(0,19246),(0,5)]] i
def rKt(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*5+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*2188+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*17198+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*18028+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*2573+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*8+0))))))),0)
  | 1=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*15+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*3007+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*18787+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*16347+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1842+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*2+0))))))),0)
  | 2=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*37+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*4012+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*20142+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*14532+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1277+0)))))),0)
  | 3=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*78+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*5213+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*21193+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*12663+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*853+0)))))),0)
  | 4=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*149+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*6604+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*21894+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*10804+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*549+0)))))),0)
  | 5=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*263+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*8173+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*22203+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*9023+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*338+0)))))),0)
  | 6=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*437+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*9892+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*22102+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*7372+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*197+0)))))),0)
  | 7=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*692+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*11717+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*21597+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*5887+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*107+0)))))),0)
  | 8=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*1053+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*13588+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*20718+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*4588+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*53+0)))))),0)
  | 9=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*1544+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*15439+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*19509+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*3484+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*23+0)))))),0)
  | _=>quiet
 | _=>arS 5 n [[(0,0),(5,0),(2188,0),(17198,0),(18028,0),(2573,0),(8,0)],[(0,0),(15,0),(3007,0),(18787,0),(16347,0),(1842,0),(2,0)],[(0,0),(37,0),(4012,0),(20142,0),(14532,0),(1277,0)],[(0,0),(78,0),(5213,0),(21193,0),(12663,0),(853,0)],[(0,0),(149,0),(6604,0),(21894,0),(10804,0),(549,0)],[(0,0),(263,0),(8173,0),(22203,0),(9023,0),(338,0)],[(0,0),(437,0),(9892,0),(22102,0),(7372,0),(197,0)],[(0,0),(692,0),(11717,0),(21597,0),(5887,0),(107,0)],[(0,0),(1053,0),(13588,0),(20718,0),(4588,0),(53,0)],[(1,0),(1544,0),(15439,0),(19509,0),(3484,0),(23,0)]] i
def rKv(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>(0,(0+(0+(0+(0+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*24+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*80+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*24+0))))))))
  | 1=>(0,(0+(0+(0+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*1+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*41+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*75+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*11+0))))))))
  | 2=>(0,(0+(0+(0+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*4+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*60+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*60+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*4+0))))))))
  | 3=>(0,(0+(0+(0+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*11+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*75+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*41+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*1+0))))))))
  | _=>quiet
 | _=>arS 5 n [[(0,0),(0,0),(0,0),(0,0),(0,24),(0,80),(0,24)],[(0,0),(0,0),(0,0),(0,1),(0,41),(0,75),(0,11)],[(0,0),(0,0),(0,0),(0,4),(0,60),(0,60),(0,4)],[(0,0),(0,0),(0,0),(0,11),(0,75),(0,41),(0,1)]] i
def nQ4(n m:ℕ):=
 (aax (if 0*n≤m then ap2 (aqb 0 n) (rKl ((m-0*n)/4) ((m-0*n)%4)) else quiet) (aax (if 3*n≤m then ap2 (aqb 0 n) (rKn ((m-3*n)/10) ((m-3*n)%10)) else quiet) (aax (if 4*n≤m then ap2 (aqb 0 n) (rKp ((m-4*n)/20) ((m-4*n)%20)) else quiet) (aax (if 8*n≤m then ap2 (aqb 0 n) (rKr ((m-8*n)/20) ((m-8*n)%20)) else quiet) (aax (if 9*n≤m then ap2 (aqb 0 n) (rKt ((m-9*n)/10) ((m-9*n)%10)) else quiet) (aax (if 12*n≤m then ap2 (aqb 0 n) (rKv ((m-12*n)/4) ((m-12*n)%4)) else quiet) quiet))))))
theorem rKm(n i:ℕ):rKl n i=arS 5 n [[(0,0),(11,0),(75,0),(41,0),(1,0)],[(0,0),(24,0),(80,0),(24,0)],[(1,0),(41,0),(75,0),(11,0)],[(4,0),(60,0),(60,0),(4,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|i<;>rfl
theorem rKo(n i:ℕ):rKn n i=arS 5 n [[(0,0),(0,338),(0,9023),(0,22203),(0,8173),(0,263)],[(0,0),(0,549),(0,10804),(0,21894),(0,6604),(0,149)],[(0,0),(0,853),(0,12663),(0,21193),(0,5213),(0,78)],[(0,0),(0,1277),(0,14532),(0,20142),(0,4012),(0,37)],[(0,2),(0,1842),(0,16347),(0,18787),(0,3007),(0,15)],[(0,8),(0,2573),(0,18028),(0,17198),(0,2188),(0,5)],[(0,23),(0,3484),(0,19509),(0,15439),(0,1544),(0,1)],[(0,53),(0,4588),(0,20718),(0,13588),(0,1053)],[(0,107),(0,5887),(0,21597),(0,11717),(0,692)],[(0,197),(0,7372),(0,22102),(0,9892),(0,437)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|_|_|_|_|i<;>rfl
theorem rKq(n i:ℕ):rKp n i=arS 5 n [[(0,0),(4934,0),(145864,0),(396404,0),(165864,0),(6934,0)],[(0,0),(6366,0),(160801,0),(396701,0),(150731,0),(5401,0)],[(0,0),(8111,0),(176316,0),(395186,0),(136236,0),(4151,0)],[(0,0),(10219,0),(192299,0),(391889,0),(122449,0),(3144,0)],[(0,0),(12742,0),(208632,0),(386852,0),(109432,0),(2342,0)],[(1,0),(15734,0),(225179,0),(380149,0),(97224,0),(1713,0)],[(5,0),(19246,0),(241806,0),(371856,0),(85861,0),(1226,0)],[(14,0),(23336,0),(258351,0),(362091,0),(75351,0),(857,0)],[(32,0),(28054,0),(274664,0),(350964,0),(65704,0),(582,0)],[(64,0),(33452,0),(290577,0),(338617,0),(56907,0),(383,0)],[(117,0),(39574,0),(305934,0),(325184,0),(48949,0),(242,0)],[(200,0),(46461,0),(320571,0),(310821,0),(41801,0),(146,0)],[(323,0),(54151,0),(334326,0),(295686,0),(35431,0),(83,0)],[(500,0),(62669,0),(347049,0),(279939,0),(29799,0),(44,0)],[(746,0),(72037,0),(358592,0),(263742,0),(24862,0),(21,0)],[(1080,0),(82264,0),(368819,0),(247259,0),(20569,0),(9,0)],[(1523,0),(93351,0),(377606,0),(230646,0),(16871,0),(3,0)],[(2100,0),(105286,0),(384841,0),(214061,0),(13711,0),(1,0)],[(2839,0),(118044,0),(390434,0),(197644,0),(11039,0)],[(3772,0),(131587,0),(394307,0),(181537,0),(8797,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i<;>rfl
theorem rKs(n i:ℕ):rKr n i=arS 5 n [[(0,0),(0,1713),(0,97224),(0,380149),(0,225179),(0,15734),(0,1)],[(0,0),(0,2342),(0,109432),(0,386852),(0,208632),(0,12742)],[(0,0),(0,3144),(0,122449),(0,391889),(0,192299),(0,10219)],[(0,0),(0,4151),(0,136236),(0,395186),(0,176316),(0,8111)],[(0,0),(0,5401),(0,150731),(0,396701),(0,160801),(0,6366)],[(0,0),(0,6934),(0,165864),(0,396404),(0,145864),(0,4934)],[(0,0),(0,8797),(0,181537),(0,394307),(0,131587),(0,3772)],[(0,0),(0,11039),(0,197644),(0,390434),(0,118044),(0,2839)],[(0,1),(0,13711),(0,214061),(0,384841),(0,105286),(0,2100)],[(0,3),(0,16871),(0,230646),(0,377606),(0,93351),(0,1523)],[(0,9),(0,20569),(0,247259),(0,368819),(0,82264),(0,1080)],[(0,21),(0,24862),(0,263742),(0,358592),(0,72037),(0,746)],[(0,44),(0,29799),(0,279939),(0,347049),(0,62669),(0,500)],[(0,83),(0,35431),(0,295686),(0,334326),(0,54151),(0,323)],[(0,146),(0,41801),(0,310821),(0,320571),(0,46461),(0,200)],[(0,242),(0,48949),(0,325184),(0,305934),(0,39574),(0,117)],[(0,383),(0,56907),(0,338617),(0,290577),(0,33452),(0,64)],[(0,582),(0,65704),(0,350964),(0,274664),(0,28054),(0,32)],[(0,857),(0,75351),(0,362091),(0,258351),(0,23336),(0,14)],[(0,1226),(0,85861),(0,371856),(0,241806),(0,19246),(0,5)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i<;>rfl
theorem rKu(n i:ℕ):rKt n i=arS 5 n [[(0,0),(5,0),(2188,0),(17198,0),(18028,0),(2573,0),(8,0)],[(0,0),(15,0),(3007,0),(18787,0),(16347,0),(1842,0),(2,0)],[(0,0),(37,0),(4012,0),(20142,0),(14532,0),(1277,0)],[(0,0),(78,0),(5213,0),(21193,0),(12663,0),(853,0)],[(0,0),(149,0),(6604,0),(21894,0),(10804,0),(549,0)],[(0,0),(263,0),(8173,0),(22203,0),(9023,0),(338,0)],[(0,0),(437,0),(9892,0),(22102,0),(7372,0),(197,0)],[(0,0),(692,0),(11717,0),(21597,0),(5887,0),(107,0)],[(0,0),(1053,0),(13588,0),(20718,0),(4588,0),(53,0)],[(1,0),(1544,0),(15439,0),(19509,0),(3484,0),(23,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|_|_|_|_|i<;>rfl
theorem rKw(n i:ℕ):rKv n i=arS 5 n [[(0,0),(0,0),(0,0),(0,0),(0,24),(0,80),(0,24)],[(0,0),(0,0),(0,0),(0,1),(0,41),(0,75),(0,11)],[(0,0),(0,0),(0,0),(0,4),(0,60),(0,60),(0,4)],[(0,0),(0,0),(0,0),(0,11),(0,75),(0,41),(0,1)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|i<;>rfl
theorem rJU(n m:ℕ):nQ4 n m=ash n m atn:=by
 unfold nQ4
 simp only[rKm,rKo,rKq,rKs,rKu,rKw]
 rfl
end aaa.Biv
end
end
section
noncomputable section
namespace aaa.Biv
def nSN(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>((((q+10)*(q+11)*(q+12)/6)*16+(((q+9)*(q+10)*(q+11)/6)*304+(((q+8)*(q+9)*(q+10)/6)*256+0))),0)
  | 1=>((((q+10)*(q+11)*(q+12)/6)*32+(((q+9)*(q+10)*(q+11)/6)*368+(((q+8)*(q+9)*(q+10)/6)*176+0))),0)
  | 2=>((((q+10)*(q+11)*(q+12)/6)*64+(((q+9)*(q+10)*(q+11)/6)*400+(((q+8)*(q+9)*(q+10)/6)*112+0))),0)
  | 3=>((((q+10)*(q+11)*(q+12)/6)*112+(((q+9)*(q+10)*(q+11)/6)*400+(((q+8)*(q+9)*(q+10)/6)*64+0))),0)
  | 4=>((((q+10)*(q+11)*(q+12)/6)*176+(((q+9)*(q+10)*(q+11)/6)*368+(((q+8)*(q+9)*(q+10)/6)*32+0))),0)
  | 5=>((((q+10)*(q+11)*(q+12)/6)*256+(((q+9)*(q+10)*(q+11)/6)*304+(((q+8)*(q+9)*(q+10)/6)*16+0))),0)
  | _=>quiet
 | _=>arS 3 n [[(16,0),(304,0),(256,0)],[(32,0),(368,0),(176,0)],[(64,0),(400,0),(112,0)],[(112,0),(400,0),(64,0)],[(176,0),(368,0),(32,0)],[(256,0),(304,0),(16,0)]] i
def nSO(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>((0+(0+(0+(((q+7)*(q+8)*(q+9)*(q+10)/24)*8+0)))),(((q+10)*(q+11)*(q+12)*(q+13)/24)*22+(((q+9)*(q+10)*(q+11)*(q+12)/24)*656+(((q+8)*(q+9)*(q+10)*(q+11)/24)*914+0))))
  | 1=>((0+(0+(0+(((q+7)*(q+8)*(q+9)*(q+10)/24)*26+0)))),(((q+10)*(q+11)*(q+12)*(q+13)/24)*48+(((q+9)*(q+10)*(q+11)*(q+12)/24)*850+(((q+8)*(q+9)*(q+10)*(q+11)/24)*712+0))))
  | 2=>((0+(0+(0+(((q+7)*(q+8)*(q+9)*(q+10)/24)*30+0)))),(((q+10)*(q+11)*(q+12)*(q+13)/24)*104+(((q+9)*(q+10)*(q+11)*(q+12)/24)*998+(((q+8)*(q+9)*(q+10)*(q+11)/24)*512+0))))
  | 3=>((0+(0+(0+(((q+7)*(q+8)*(q+9)*(q+10)/24)*24+0)))),(((q+10)*(q+11)*(q+12)*(q+13)/24)*194+(((q+9)*(q+10)*(q+11)*(q+12)/24)*1088+(((q+8)*(q+9)*(q+10)*(q+11)/24)*326+0))))
  | 4=>((0+(0+(0+(((q+7)*(q+8)*(q+9)*(q+10)/24)*16+0)))),(((q+10)*(q+11)*(q+12)*(q+13)/24)*326+(((q+9)*(q+10)*(q+11)*(q+12)/24)*1096+(((q+8)*(q+9)*(q+10)*(q+11)/24)*178+0))))
  | 5=>((0+(0+(0+(((q+7)*(q+8)*(q+9)*(q+10)/24)*10+0)))),(((q+10)*(q+11)*(q+12)*(q+13)/24)*504+(((q+9)*(q+10)*(q+11)*(q+12)/24)*1010+(((q+8)*(q+9)*(q+10)*(q+11)/24)*80+0))))
  | _=>quiet
 | _=>arS 4 n [[(0,22),(0,656),(0,914),(8,0)],[(0,48),(0,850),(0,712),(26,0)],[(0,104),(0,998),(0,512),(30,0)],[(0,194),(0,1088),(0,326),(24,0)],[(0,326),(0,1096),(0,178),(16,0)],[(0,504),(0,1010),(0,80),(10,0)]] i
def nSP(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*6+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*567+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*2558+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*1589+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*104+0))))),0)
  | 1=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*17+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*855+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*2698+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*1205+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*49+0))))),0)
  | 2=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*46+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*1198+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*2699+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*862+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*19+0))))),0)
  | 3=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*101+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*1580+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*2561+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*576+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*6+0))))),0)
  | 4=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*199+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*1959+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*2308+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*357+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*1+0))))),0)
  | 5=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*352+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*2303+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*1964+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*205+0)))),0)
  | _=>quiet
 | _=>arS 5 n [[(6,0),(567,0),(2558,0),(1589,0),(104,0)],[(17,0),(855,0),(2698,0),(1205,0),(49,0)],[(46,0),(1198,0),(2699,0),(862,0),(19,0)],[(101,0),(1580,0),(2561,0),(576,0),(6,0)],[(199,0),(1959,0),(2308,0),(357,0),(1,0)],[(352,0),(2303,0),(1964,0),(205,0)]] i
def rJl(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)/24)*20+(((q+8)*(q+9)*(q+10)*(q+11)/24)*44+(((q+7)*(q+8)*(q+9)*(q+10)/24)*8+0)))))
  | 1=>(0,(((q+10)*(q+11)*(q+12)*(q+13)/24)*2+(((q+9)*(q+10)*(q+11)*(q+12)/24)*34+(((q+8)*(q+9)*(q+10)*(q+11)/24)*34+(((q+7)*(q+8)*(q+9)*(q+10)/24)*2+0)))))
  | 2=>(0,(((q+10)*(q+11)*(q+12)*(q+13)/24)*8+(((q+9)*(q+10)*(q+11)*(q+12)/24)*44+(((q+8)*(q+9)*(q+10)*(q+11)/24)*20+0))))
  | _=>quiet
 | _=>arS 4 n [[(0,0),(0,20),(0,44),(0,8)],[(0,2),(0,34),(0,34),(0,2)],[(0,8),(0,44),(0,20)]] i
def rJn(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*4+0)),(0+(0+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*37+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*52+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*5+0))))))
  | 1=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1+0),(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*1+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*56+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*33+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*1+0))))))
  | 2=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*3+0),(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*16+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*61+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*16+0)))))
  | _=>quiet
 | _=>arS 5 n [[(0,0),(4,0),(0,37),(0,52),(0,5)],[(1,0),(0,1),(0,56),(0,33),(0,1)],[(3,0),(0,16),(0,61),(0,16)]] i
def rJp(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*1+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*4+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*3+0)))))
  | 1=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*3+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*4+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*1+0)))))
  | _=>quiet
 | _=>arS 5 n [[(0,0),(0,1),(0,4),(0,3)],[(0,0),(0,3),(0,4),(0,1)]] i
def nQW(n m:ℕ):=
 (aax (if 0*n≤m then ap2 (aqb 2 n) (nSN ((m-0*n)/6) ((m-0*n)%6)) else quiet) (aax (if 0*n≤m then ap2 (aqb 1 n) (nSO ((m-0*n)/6) ((m-0*n)%6)) else quiet) (aax (if 0*n≤m then ap2 (aqb 0 n) (nSP ((m-0*n)/6) ((m-0*n)%6)) else quiet) (aax (if 3*n≤m then ap2 (aqb 1 n) (rJl ((m-3*n)/3) ((m-3*n)%3)) else quiet) (aax (if 3*n≤m then ap2 (aqb 0 n) (rJn ((m-3*n)/3) ((m-3*n)%3)) else quiet) (aax (if 4*n≤m then ap2 (aqb 0 n) (rJp ((m-4*n)/2) ((m-4*n)%2)) else quiet) quiet))))))
theorem rJi(n i:ℕ):nSN n i=arS 3 n [[(16,0),(304,0),(256,0)],[(32,0),(368,0),(176,0)],[(64,0),(400,0),(112,0)],[(112,0),(400,0),(64,0)],[(176,0),(368,0),(32,0)],[(256,0),(304,0),(16,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|i<;>rfl
theorem rJj(n i:ℕ):nSO n i=arS 4 n [[(0,22),(0,656),(0,914),(8,0)],[(0,48),(0,850),(0,712),(26,0)],[(0,104),(0,998),(0,512),(30,0)],[(0,194),(0,1088),(0,326),(24,0)],[(0,326),(0,1096),(0,178),(16,0)],[(0,504),(0,1010),(0,80),(10,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|i<;>rfl
theorem rJk(n i:ℕ):nSP n i=arS 5 n [[(6,0),(567,0),(2558,0),(1589,0),(104,0)],[(17,0),(855,0),(2698,0),(1205,0),(49,0)],[(46,0),(1198,0),(2699,0),(862,0),(19,0)],[(101,0),(1580,0),(2561,0),(576,0),(6,0)],[(199,0),(1959,0),(2308,0),(357,0),(1,0)],[(352,0),(2303,0),(1964,0),(205,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|i<;>rfl
theorem rJm(n i:ℕ):rJl n i=arS 4 n [[(0,0),(0,20),(0,44),(0,8)],[(0,2),(0,34),(0,34),(0,2)],[(0,8),(0,44),(0,20)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|i<;>rfl
theorem rJo(n i:ℕ):rJn n i=arS 5 n [[(0,0),(4,0),(0,37),(0,52),(0,5)],[(1,0),(0,1),(0,56),(0,33),(0,1)],[(3,0),(0,16),(0,61),(0,16)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|i<;>rfl
theorem rJq(n i:ℕ):rJp n i=arS 5 n [[(0,0),(0,1),(0,4),(0,3)],[(0,0),(0,3),(0,4),(0,1)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|i<;>rfl
theorem rJe(n m:ℕ):nQW n m=ash n m asJ:=by
 unfold nQW
 simp only[rJi,rJj,rJk,rJm,rJo,rJq]
 rfl
def nSQ(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>((((q+10)*(q+11)*(q+12)/6)*16+(((q+9)*(q+10)*(q+11)/6)*304+(((q+8)*(q+9)*(q+10)/6)*256+0))),0)
  | 1=>((((q+10)*(q+11)*(q+12)/6)*32+(((q+9)*(q+10)*(q+11)/6)*368+(((q+8)*(q+9)*(q+10)/6)*176+0))),0)
  | 2=>((((q+10)*(q+11)*(q+12)/6)*64+(((q+9)*(q+10)*(q+11)/6)*400+(((q+8)*(q+9)*(q+10)/6)*112+0))),0)
  | 3=>((((q+10)*(q+11)*(q+12)/6)*112+(((q+9)*(q+10)*(q+11)/6)*400+(((q+8)*(q+9)*(q+10)/6)*64+0))),0)
  | 4=>((((q+10)*(q+11)*(q+12)/6)*176+(((q+9)*(q+10)*(q+11)/6)*368+(((q+8)*(q+9)*(q+10)/6)*32+0))),0)
  | 5=>((((q+10)*(q+11)*(q+12)/6)*256+(((q+9)*(q+10)*(q+11)/6)*304+(((q+8)*(q+9)*(q+10)/6)*16+0))),0)
  | _=>quiet
 | _=>arS 3 n [[(16,0),(304,0),(256,0)],[(32,0),(368,0),(176,0)],[(64,0),(400,0),(112,0)],[(112,0),(400,0),(64,0)],[(176,0),(368,0),(32,0)],[(256,0),(304,0),(16,0)]] i
def nSR(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>(0,(((q+10)*(q+11)*(q+12)*(q+13)/24)*18+(((q+9)*(q+10)*(q+11)*(q+12)/24)*584+(((q+8)*(q+9)*(q+10)*(q+11)/24)*926+(((q+7)*(q+8)*(q+9)*(q+10)/24)*56+0)))))
  | 1=>(0,(((q+10)*(q+11)*(q+12)*(q+13)/24)*40+(((q+9)*(q+10)*(q+11)*(q+12)/24)*766+(((q+8)*(q+9)*(q+10)*(q+11)/24)*760+(((q+7)*(q+8)*(q+9)*(q+10)/24)*18+0)))))
  | 2=>((0+(0+(0+(((q+7)*(q+8)*(q+9)*(q+10)/24)*2+0)))),(((q+10)*(q+11)*(q+12)*(q+13)/24)*88+(((q+9)*(q+10)*(q+11)*(q+12)/24)*914+(((q+8)*(q+9)*(q+10)*(q+11)/24)*584+0))))
  | 3=>((0+(0+(0+(((q+7)*(q+8)*(q+9)*(q+10)/24)*8+0)))),(((q+10)*(q+11)*(q+12)*(q+13)/24)*166+(((q+9)*(q+10)*(q+11)*(q+12)/24)*1016+(((q+8)*(q+9)*(q+10)*(q+11)/24)*410+0))))
  | 4=>((0+(0+(0+(((q+7)*(q+8)*(q+9)*(q+10)/24)*8+0)))),(((q+10)*(q+11)*(q+12)*(q+13)/24)*282+(((q+9)*(q+10)*(q+11)*(q+12)/24)*1048+(((q+8)*(q+9)*(q+10)*(q+11)/24)*262+0))))
  | 5=>((0+(0+(0+(((q+7)*(q+8)*(q+9)*(q+10)/24)*6+0)))),(((q+10)*(q+11)*(q+12)*(q+13)/24)*440+(((q+9)*(q+10)*(q+11)*(q+12)/24)*998+(((q+8)*(q+9)*(q+10)*(q+11)/24)*152+0))))
  | _=>quiet
 | _=>arS 4 n [[(0,18),(0,584),(0,926),(0,56)],[(0,40),(0,766),(0,760),(0,18)],[(0,88),(0,914),(0,584),(2,0)],[(0,166),(0,1016),(0,410),(8,0)],[(0,282),(0,1048),(0,262),(8,0)],[(0,440),(0,998),(0,152),(6,0)]] i
def nSS(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*3+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*451+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*2441+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*1787+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*142+0))))),0)
  | 1=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*10+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*702+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*2650+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*1392+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*70+0))))),0)
  | 2=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*30+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*1017+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*2723+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*1025+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*29+0))))),0)
  | 3=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*70+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*1384+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*2654+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*706+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*10+0))))),0)
  | 4=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*145+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*1769+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*2455+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*453+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*2+0))))),0)
  | 5=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*266+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*2144+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*2144+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*270+0)))),0)
  | _=>quiet
 | _=>arS 5 n [[(3,0),(451,0),(2441,0),(1787,0),(142,0)],[(10,0),(702,0),(2650,0),(1392,0),(70,0)],[(30,0),(1017,0),(2723,0),(1025,0),(29,0)],[(70,0),(1384,0),(2654,0),(706,0),(10,0)],[(145,0),(1769,0),(2455,0),(453,0),(2,0)],[(266,0),(2144,0),(2144,0),(270,0)]] i
def rJu(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)/24)*8+(((q+8)*(q+9)*(q+10)*(q+11)/24)*50+(((q+7)*(q+8)*(q+9)*(q+10)/24)*14+0)))))
  | 1=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)/24)*22+(((q+8)*(q+9)*(q+10)*(q+11)/24)*46+(((q+7)*(q+8)*(q+9)*(q+10)/24)*4+0)))))
  | 2=>(0,(((q+10)*(q+11)*(q+12)*(q+13)/24)*2+(((q+9)*(q+10)*(q+11)*(q+12)/24)*38+(((q+8)*(q+9)*(q+10)*(q+11)/24)*32+0))))
  | _=>quiet
 | _=>arS 4 n [[(0,0),(0,8),(0,50),(0,14)],[(0,0),(0,22),(0,46),(0,4)],[(0,2),(0,38),(0,32)]] i
def rJw(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*32+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*744+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*1616+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*480+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*8+0)))))))
  | 1=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*67+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*977+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*1519+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*315+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*2+0)))))))
  | 2=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*128+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*1208+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*1352+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*192+0))))))
  | 3=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*225+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*1403+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*1147+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*104+0))))))
  | 4=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*4+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*360+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*1552+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*912+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*52+0))))))
  | 5=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*12+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*537+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*1625+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*683+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*23+0))))))
  | _=>quiet
 | _=>arS 5 n [[(0,0),(0,32),(0,744),(0,1616),(0,480),(0,8)],[(0,0),(0,67),(0,977),(0,1519),(0,315),(0,2)],[(0,0),(0,128),(0,1208),(0,1352),(0,192)],[(0,1),(0,225),(0,1403),(0,1147),(0,104)],[(0,4),(0,360),(0,1552),(0,912),(0,52)],[(0,12),(0,537),(0,1625),(0,683),(0,23)]] i
def rJy(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>(0,(0+(0+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*2+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*6+0)))))
  | 1=>(0,(0+(0+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*6+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*2+0)))))
  | _=>quiet
 | _=>arS 5 n [[(0,0),(0,0),(0,2),(0,6)],[(0,0),(0,0),(0,6),(0,2)]] i
def nQX(n m:ℕ):=
 (aax (if 0*n≤m then ap2 (aqb 2 n) (nSQ ((m-0*n)/6) ((m-0*n)%6)) else quiet) (aax (if 0*n≤m then ap2 (aqb 1 n) (nSR ((m-0*n)/6) ((m-0*n)%6)) else quiet) (aax (if 0*n≤m then ap2 (aqb 0 n) (nSS ((m-0*n)/6) ((m-0*n)%6)) else quiet) (aax (if 3*n≤m then ap2 (aqb 1 n) (rJu ((m-3*n)/3) ((m-3*n)%3)) else quiet) (aax (if 3*n≤m then ap2 (aqb 0 n) (rJw ((m-3*n)/6) ((m-3*n)%6)) else quiet) (aax (if 4*n≤m then ap2 (aqb 0 n) (rJy ((m-4*n)/2) ((m-4*n)%2)) else quiet) quiet))))))
theorem rJr(n i:ℕ):nSQ n i=arS 3 n [[(16,0),(304,0),(256,0)],[(32,0),(368,0),(176,0)],[(64,0),(400,0),(112,0)],[(112,0),(400,0),(64,0)],[(176,0),(368,0),(32,0)],[(256,0),(304,0),(16,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|i<;>rfl
theorem rJs(n i:ℕ):nSR n i=arS 4 n [[(0,18),(0,584),(0,926),(0,56)],[(0,40),(0,766),(0,760),(0,18)],[(0,88),(0,914),(0,584),(2,0)],[(0,166),(0,1016),(0,410),(8,0)],[(0,282),(0,1048),(0,262),(8,0)],[(0,440),(0,998),(0,152),(6,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|i<;>rfl
theorem rJt(n i:ℕ):nSS n i=arS 5 n [[(3,0),(451,0),(2441,0),(1787,0),(142,0)],[(10,0),(702,0),(2650,0),(1392,0),(70,0)],[(30,0),(1017,0),(2723,0),(1025,0),(29,0)],[(70,0),(1384,0),(2654,0),(706,0),(10,0)],[(145,0),(1769,0),(2455,0),(453,0),(2,0)],[(266,0),(2144,0),(2144,0),(270,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|i<;>rfl
theorem rJv(n i:ℕ):rJu n i=arS 4 n [[(0,0),(0,8),(0,50),(0,14)],[(0,0),(0,22),(0,46),(0,4)],[(0,2),(0,38),(0,32)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|i<;>rfl
theorem rJx(n i:ℕ):rJw n i=arS 5 n [[(0,0),(0,32),(0,744),(0,1616),(0,480),(0,8)],[(0,0),(0,67),(0,977),(0,1519),(0,315),(0,2)],[(0,0),(0,128),(0,1208),(0,1352),(0,192)],[(0,1),(0,225),(0,1403),(0,1147),(0,104)],[(0,4),(0,360),(0,1552),(0,912),(0,52)],[(0,12),(0,537),(0,1625),(0,683),(0,23)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|i<;>rfl
theorem rJz(n i:ℕ):rJy n i=arS 5 n [[(0,0),(0,0),(0,2),(0,6)],[(0,0),(0,0),(0,6),(0,2)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|i<;>rfl
theorem rJf(n m:ℕ):nQX n m=ash n m asK:=by
 unfold nQX
 simp only[rJr,rJs,rJt,rJv,rJx,rJz]
 rfl
def nST(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>((((q+10)*(q+11)*(q+12)/6)*16+(((q+9)*(q+10)*(q+11)/6)*304+(((q+8)*(q+9)*(q+10)/6)*256+0))),0)
  | 1=>((((q+10)*(q+11)*(q+12)/6)*32+(((q+9)*(q+10)*(q+11)/6)*368+(((q+8)*(q+9)*(q+10)/6)*176+0))),0)
  | 2=>((((q+10)*(q+11)*(q+12)/6)*64+(((q+9)*(q+10)*(q+11)/6)*400+(((q+8)*(q+9)*(q+10)/6)*112+0))),0)
  | 3=>((((q+10)*(q+11)*(q+12)/6)*112+(((q+9)*(q+10)*(q+11)/6)*400+(((q+8)*(q+9)*(q+10)/6)*64+0))),0)
  | 4=>((((q+10)*(q+11)*(q+12)/6)*176+(((q+9)*(q+10)*(q+11)/6)*368+(((q+8)*(q+9)*(q+10)/6)*32+0))),0)
  | 5=>((((q+10)*(q+11)*(q+12)/6)*256+(((q+9)*(q+10)*(q+11)/6)*304+(((q+8)*(q+9)*(q+10)/6)*16+0))),0)
  | _=>quiet
 | _=>arS 3 n [[(16,0),(304,0),(256,0)],[(32,0),(368,0),(176,0)],[(64,0),(400,0),(112,0)],[(112,0),(400,0),(64,0)],[(176,0),(368,0),(32,0)],[(256,0),(304,0),(16,0)]] i
def nSU(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>(0,(((q+10)*(q+11)*(q+12)*(q+13)/24)*14+(((q+9)*(q+10)*(q+11)*(q+12)/24)*512+(((q+8)*(q+9)*(q+10)*(q+11)/24)*938+(((q+7)*(q+8)*(q+9)*(q+10)/24)*120+0)))))
  | 1=>(0,(((q+10)*(q+11)*(q+12)*(q+13)/24)*32+(((q+9)*(q+10)*(q+11)*(q+12)/24)*682+(((q+8)*(q+9)*(q+10)*(q+11)/24)*808+(((q+7)*(q+8)*(q+9)*(q+10)/24)*62+0)))))
  | 2=>(0,(((q+10)*(q+11)*(q+12)*(q+13)/24)*72+(((q+9)*(q+10)*(q+11)*(q+12)/24)*830+(((q+8)*(q+9)*(q+10)*(q+11)/24)*656+(((q+7)*(q+8)*(q+9)*(q+10)/24)*26+0)))))
  | 3=>(0,(((q+10)*(q+11)*(q+12)*(q+13)/24)*138+(((q+9)*(q+10)*(q+11)*(q+12)/24)*944+(((q+8)*(q+9)*(q+10)*(q+11)/24)*494+(((q+7)*(q+8)*(q+9)*(q+10)/24)*8+0)))))
  | 4=>(0,(((q+10)*(q+11)*(q+12)*(q+13)/24)*238+(((q+9)*(q+10)*(q+11)*(q+12)/24)*1000+(((q+8)*(q+9)*(q+10)*(q+11)/24)*346+0))))
  | 5=>((0+(0+(0+(((q+7)*(q+8)*(q+9)*(q+10)/24)*2+0)))),(((q+10)*(q+11)*(q+12)*(q+13)/24)*376+(((q+9)*(q+10)*(q+11)*(q+12)/24)*986+(((q+8)*(q+9)*(q+10)*(q+11)/24)*224+0))))
  | _=>quiet
 | _=>arS 4 n [[(0,14),(0,512),(0,938),(0,120)],[(0,32),(0,682),(0,808),(0,62)],[(0,72),(0,830),(0,656),(0,26)],[(0,138),(0,944),(0,494),(0,8)],[(0,238),(0,1000),(0,346)],[(0,376),(0,986),(0,224),(2,0)]] i
def nSV(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*352+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*2303+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*1972+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*196+0))))),0)
  | 1=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*5+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*568+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*2569+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*1580+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*102+0))))),0)
  | 2=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*18+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*853+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*2708+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*1199+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*46+0))))),0)
  | 3=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*46+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*1199+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*2708+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*853+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*18+0))))),0)
  | 4=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*102+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*1580+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*2569+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*568+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*5+0))))),0)
  | 5=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*196+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*1972+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*2303+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*352+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*1+0))))),0)
  | _=>quiet
 | _=>arS 5 n [[(1,0),(352,0),(2303,0),(1972,0),(196,0)],[(5,0),(568,0),(2569,0),(1580,0),(102,0)],[(18,0),(853,0),(2708,0),(1199,0),(46,0)],[(46,0),(1199,0),(2708,0),(853,0),(18,0)],[(102,0),(1580,0),(2569,0),(568,0),(5,0)],[(196,0),(1972,0),(2303,0),(352,0),(1,0)]] i
def rJD(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)/24)*2+(((q+8)*(q+9)*(q+10)*(q+11)/24)*44+(((q+7)*(q+8)*(q+9)*(q+10)/24)*26+0)))))
  | 1=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)/24)*10+(((q+8)*(q+9)*(q+10)*(q+11)/24)*52+(((q+7)*(q+8)*(q+9)*(q+10)/24)*10+0)))))
  | 2=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)/24)*26+(((q+8)*(q+9)*(q+10)*(q+11)/24)*44+(((q+7)*(q+8)*(q+9)*(q+10)/24)*2+0)))))
  | _=>quiet
 | _=>arS 4 n [[(0,0),(0,2),(0,44),(0,26)],[(0,0),(0,10),(0,52),(0,10)],[(0,0),(0,26),(0,44),(0,2)]] i
def rJF(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*1+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*25+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*52+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*12+0))))))
  | 1=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*4+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*41+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*41+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*4+0))))))
  | 2=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*12+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*52+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*25+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*1+0))))))
  | _=>quiet
 | _=>arS 5 n [[(0,0),(0,1),(0,25),(0,52),(0,12)],[(0,0),(0,4),(0,41),(0,41),(0,4)],[(0,0),(0,12),(0,52),(0,25),(0,1)]] i
def rJH(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*6+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*336+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*1107+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*480+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*15+0)))))))
  | 1=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*15+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*480+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*1107+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*336+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*6+0)))))))
  | 2=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*37+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*635+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*1050+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*221+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1+0)))))))
  | 3=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*72+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*801+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*936+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*135+0))))))
  | 4=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*135+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*936+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*801+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*72+0))))))
  | 5=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*221+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*1050+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*635+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*37+0))))))
  | _=>quiet
 | _=>arS 5 n [[(0,0),(0,6),(0,336),(0,1107),(0,480),(0,15)],[(0,0),(0,15),(0,480),(0,1107),(0,336),(0,6)],[(0,0),(0,37),(0,635),(0,1050),(0,221),(0,1)],[(0,0),(0,72),(0,801),(0,936),(0,135)],[(0,0),(0,135),(0,936),(0,801),(0,72)],[(0,1),(0,221),(0,1050),(0,635),(0,37)]] i
def nQY(n m:ℕ):=
 (aax (if 0*n≤m then ap2 (aqb 2 n) (nST ((m-0*n)/6) ((m-0*n)%6)) else quiet) (aax (if 0*n≤m then ap2 (aqb 1 n) (nSU ((m-0*n)/6) ((m-0*n)%6)) else quiet) (aax (if 0*n≤m then ap2 (aqb 0 n) (nSV ((m-0*n)/6) ((m-0*n)%6)) else quiet) (aax (if 3*n≤m then ap2 (aqb 1 n) (rJD ((m-3*n)/3) ((m-3*n)%3)) else quiet) (aax (if 3*n≤m then ap2 (aqb 0 n) (rJF ((m-3*n)/3) ((m-3*n)%3)) else quiet) (aax (if 4*n≤m then ap2 (aqb 0 n) (rJH ((m-4*n)/6) ((m-4*n)%6)) else quiet) quiet))))))
theorem rJA(n i:ℕ):nST n i=arS 3 n [[(16,0),(304,0),(256,0)],[(32,0),(368,0),(176,0)],[(64,0),(400,0),(112,0)],[(112,0),(400,0),(64,0)],[(176,0),(368,0),(32,0)],[(256,0),(304,0),(16,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|i<;>rfl
theorem rJB(n i:ℕ):nSU n i=arS 4 n [[(0,14),(0,512),(0,938),(0,120)],[(0,32),(0,682),(0,808),(0,62)],[(0,72),(0,830),(0,656),(0,26)],[(0,138),(0,944),(0,494),(0,8)],[(0,238),(0,1000),(0,346)],[(0,376),(0,986),(0,224),(2,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|i<;>rfl
theorem rJC(n i:ℕ):nSV n i=arS 5 n [[(1,0),(352,0),(2303,0),(1972,0),(196,0)],[(5,0),(568,0),(2569,0),(1580,0),(102,0)],[(18,0),(853,0),(2708,0),(1199,0),(46,0)],[(46,0),(1199,0),(2708,0),(853,0),(18,0)],[(102,0),(1580,0),(2569,0),(568,0),(5,0)],[(196,0),(1972,0),(2303,0),(352,0),(1,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|i<;>rfl
theorem rJE(n i:ℕ):rJD n i=arS 4 n [[(0,0),(0,2),(0,44),(0,26)],[(0,0),(0,10),(0,52),(0,10)],[(0,0),(0,26),(0,44),(0,2)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|i<;>rfl
theorem rJG(n i:ℕ):rJF n i=arS 5 n [[(0,0),(0,1),(0,25),(0,52),(0,12)],[(0,0),(0,4),(0,41),(0,41),(0,4)],[(0,0),(0,12),(0,52),(0,25),(0,1)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|i<;>rfl
theorem rJI(n i:ℕ):rJH n i=arS 5 n [[(0,0),(0,6),(0,336),(0,1107),(0,480),(0,15)],[(0,0),(0,15),(0,480),(0,1107),(0,336),(0,6)],[(0,0),(0,37),(0,635),(0,1050),(0,221),(0,1)],[(0,0),(0,72),(0,801),(0,936),(0,135)],[(0,0),(0,135),(0,936),(0,801),(0,72)],[(0,1),(0,221),(0,1050),(0,635),(0,37)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|i<;>rfl
theorem rJg(n m:ℕ):nQY n m=ash n m asL:=by
 unfold nQY
 simp only[rJA,rJB,rJC,rJE,rJG,rJI]
 rfl
def nSW(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>((((q+10)*(q+11)*(q+12)/6)*16+(((q+9)*(q+10)*(q+11)/6)*304+(((q+8)*(q+9)*(q+10)/6)*256+0))),0)
  | 1=>((((q+10)*(q+11)*(q+12)/6)*32+(((q+9)*(q+10)*(q+11)/6)*368+(((q+8)*(q+9)*(q+10)/6)*176+0))),0)
  | 2=>((((q+10)*(q+11)*(q+12)/6)*64+(((q+9)*(q+10)*(q+11)/6)*400+(((q+8)*(q+9)*(q+10)/6)*112+0))),0)
  | 3=>((((q+10)*(q+11)*(q+12)/6)*112+(((q+9)*(q+10)*(q+11)/6)*400+(((q+8)*(q+9)*(q+10)/6)*64+0))),0)
  | 4=>((((q+10)*(q+11)*(q+12)/6)*176+(((q+9)*(q+10)*(q+11)/6)*368+(((q+8)*(q+9)*(q+10)/6)*32+0))),0)
  | 5=>((((q+10)*(q+11)*(q+12)/6)*256+(((q+9)*(q+10)*(q+11)/6)*304+(((q+8)*(q+9)*(q+10)/6)*16+0))),0)
  | _=>quiet
 | _=>arS 3 n [[(16,0),(304,0),(256,0)],[(32,0),(368,0),(176,0)],[(64,0),(400,0),(112,0)],[(112,0),(400,0),(64,0)],[(176,0),(368,0),(32,0)],[(256,0),(304,0),(16,0)]] i
def nSX(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>(0,(((q+10)*(q+11)*(q+12)*(q+13)/24)*10+(((q+9)*(q+10)*(q+11)*(q+12)/24)*440+(((q+8)*(q+9)*(q+10)*(q+11)/24)*950+(((q+7)*(q+8)*(q+9)*(q+10)/24)*184+0)))))
  | 1=>(0,(((q+10)*(q+11)*(q+12)*(q+13)/24)*24+(((q+9)*(q+10)*(q+11)*(q+12)/24)*598+(((q+8)*(q+9)*(q+10)*(q+11)/24)*856+(((q+7)*(q+8)*(q+9)*(q+10)/24)*106+0)))))
  | 2=>(0,(((q+10)*(q+11)*(q+12)*(q+13)/24)*56+(((q+9)*(q+10)*(q+11)*(q+12)/24)*746+(((q+8)*(q+9)*(q+10)*(q+11)/24)*728+(((q+7)*(q+8)*(q+9)*(q+10)/24)*54+0)))))
  | 3=>(0,(((q+10)*(q+11)*(q+12)*(q+13)/24)*110+(((q+9)*(q+10)*(q+11)*(q+12)/24)*872+(((q+8)*(q+9)*(q+10)*(q+11)/24)*578+(((q+7)*(q+8)*(q+9)*(q+10)/24)*24+0)))))
  | 4=>(0,(((q+10)*(q+11)*(q+12)*(q+13)/24)*194+(((q+9)*(q+10)*(q+11)*(q+12)/24)*952+(((q+8)*(q+9)*(q+10)*(q+11)/24)*430+(((q+7)*(q+8)*(q+9)*(q+10)/24)*8+0)))))
  | 5=>(0,(((q+10)*(q+11)*(q+12)*(q+13)/24)*312+(((q+9)*(q+10)*(q+11)*(q+12)/24)*974+(((q+8)*(q+9)*(q+10)*(q+11)/24)*296+(((q+7)*(q+8)*(q+9)*(q+10)/24)*2+0)))))
  | _=>quiet
 | _=>arS 4 n [[(0,10),(0,440),(0,950),(0,184)],[(0,24),(0,598),(0,856),(0,106)],[(0,56),(0,746),(0,728),(0,54)],[(0,110),(0,872),(0,578),(0,24)],[(0,194),(0,952),(0,430),(0,8)],[(0,312),(0,974),(0,296),(0,2)]] i
def nSY(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*270+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*2144+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*2144+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*266+0))))),0)
  | 1=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*2+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*453+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*2455+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*1769+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*145+0))))),0)
  | 2=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*10+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*706+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*2654+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*1384+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*70+0))))),0)
  | 3=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*29+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*1025+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*2723+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*1017+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*30+0))))),0)
  | 4=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*70+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*1392+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*2650+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*702+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*10+0))))),0)
  | 5=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*142+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*1787+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*2441+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*451+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*3+0))))),0)
  | _=>quiet
 | _=>arS 5 n [[(0,0),(270,0),(2144,0),(2144,0),(266,0)],[(2,0),(453,0),(2455,0),(1769,0),(145,0)],[(10,0),(706,0),(2654,0),(1384,0),(70,0)],[(29,0),(1025,0),(2723,0),(1017,0),(30,0)],[(70,0),(1392,0),(2650,0),(702,0),(10,0)],[(142,0),(1787,0),(2441,0),(451,0),(3,0)]] i
def rJM(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>(0,(0+(0+(((q+8)*(q+9)*(q+10)*(q+11)/24)*32+(((q+7)*(q+8)*(q+9)*(q+10)/24)*38+(((q+6)*(q+7)*(q+8)*(q+9)/24)*2+0))))))
  | 1=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)/24)*4+(((q+8)*(q+9)*(q+10)*(q+11)/24)*46+(((q+7)*(q+8)*(q+9)*(q+10)/24)*22+0)))))
  | 2=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)/24)*14+(((q+8)*(q+9)*(q+10)*(q+11)/24)*50+(((q+7)*(q+8)*(q+9)*(q+10)/24)*8+0)))))
  | _=>quiet
 | _=>arS 4 n [[(0,0),(0,0),(0,32),(0,38),(0,2)],[(0,0),(0,4),(0,46),(0,22)],[(0,0),(0,14),(0,50),(0,8)]] i
def rJO(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*23+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*683+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*1625+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*537+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*12+0)))))))
  | 1=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*52+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*912+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*1552+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*360+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*4+0)))))))
  | 2=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*104+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*1147+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*1403+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*225+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1+0)))))))
  | 3=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*192+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*1352+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*1208+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*128+0))))))
  | 4=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*2+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*315+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*1519+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*977+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*67+0))))))
  | 5=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*8+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*480+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*1616+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*744+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*32+0))))))
  | _=>quiet
 | _=>arS 5 n [[(0,0),(0,23),(0,683),(0,1625),(0,537),(0,12)],[(0,0),(0,52),(0,912),(0,1552),(0,360),(0,4)],[(0,0),(0,104),(0,1147),(0,1403),(0,225),(0,1)],[(0,0),(0,192),(0,1352),(0,1208),(0,128)],[(0,2),(0,315),(0,1519),(0,977),(0,67)],[(0,8),(0,480),(0,1616),(0,744),(0,32)]] i
def rJQ(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>(0,(0+(0+(0+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*2+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*6+0))))))
  | 1=>(0,(0+(0+(0+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*6+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*2+0))))))
  | _=>quiet
 | _=>arS 5 n [[(0,0),(0,0),(0,0),(0,2),(0,6)],[(0,0),(0,0),(0,0),(0,6),(0,2)]] i
def nQZ(n m:ℕ):=
 (aax (if 0*n≤m then ap2 (aqb 2 n) (nSW ((m-0*n)/6) ((m-0*n)%6)) else quiet) (aax (if 0*n≤m then ap2 (aqb 1 n) (nSX ((m-0*n)/6) ((m-0*n)%6)) else quiet) (aax (if 0*n≤m then ap2 (aqb 0 n) (nSY ((m-0*n)/6) ((m-0*n)%6)) else quiet) (aax (if 3*n≤m then ap2 (aqb 1 n) (rJM ((m-3*n)/3) ((m-3*n)%3)) else quiet) (aax (if 3*n≤m then ap2 (aqb 0 n) (rJO ((m-3*n)/6) ((m-3*n)%6)) else quiet) (aax (if 4*n≤m then ap2 (aqb 0 n) (rJQ ((m-4*n)/2) ((m-4*n)%2)) else quiet) quiet))))))
theorem rJJ(n i:ℕ):nSW n i=arS 3 n [[(16,0),(304,0),(256,0)],[(32,0),(368,0),(176,0)],[(64,0),(400,0),(112,0)],[(112,0),(400,0),(64,0)],[(176,0),(368,0),(32,0)],[(256,0),(304,0),(16,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|i<;>rfl
theorem rJK(n i:ℕ):nSX n i=arS 4 n [[(0,10),(0,440),(0,950),(0,184)],[(0,24),(0,598),(0,856),(0,106)],[(0,56),(0,746),(0,728),(0,54)],[(0,110),(0,872),(0,578),(0,24)],[(0,194),(0,952),(0,430),(0,8)],[(0,312),(0,974),(0,296),(0,2)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|i<;>rfl
theorem rJL(n i:ℕ):nSY n i=arS 5 n [[(0,0),(270,0),(2144,0),(2144,0),(266,0)],[(2,0),(453,0),(2455,0),(1769,0),(145,0)],[(10,0),(706,0),(2654,0),(1384,0),(70,0)],[(29,0),(1025,0),(2723,0),(1017,0),(30,0)],[(70,0),(1392,0),(2650,0),(702,0),(10,0)],[(142,0),(1787,0),(2441,0),(451,0),(3,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|i<;>rfl
theorem rJN(n i:ℕ):rJM n i=arS 4 n [[(0,0),(0,0),(0,32),(0,38),(0,2)],[(0,0),(0,4),(0,46),(0,22)],[(0,0),(0,14),(0,50),(0,8)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|i<;>rfl
theorem rJP(n i:ℕ):rJO n i=arS 5 n [[(0,0),(0,23),(0,683),(0,1625),(0,537),(0,12)],[(0,0),(0,52),(0,912),(0,1552),(0,360),(0,4)],[(0,0),(0,104),(0,1147),(0,1403),(0,225),(0,1)],[(0,0),(0,192),(0,1352),(0,1208),(0,128)],[(0,2),(0,315),(0,1519),(0,977),(0,67)],[(0,8),(0,480),(0,1616),(0,744),(0,32)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|i<;>rfl
theorem rJR(n i:ℕ):rJQ n i=arS 5 n [[(0,0),(0,0),(0,0),(0,2),(0,6)],[(0,0),(0,0),(0,0),(0,6),(0,2)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|i<;>rfl
theorem rJh(n m:ℕ):nQZ n m=ash n m asM:=by
 unfold nQZ
 simp only[rJJ,rJK,rJL,rJN,rJP,rJR]
 rfl
end aaa.Biv
end
end
section
noncomputable section
namespace aaa.Biv
def aFZ(x m:ℕ):=
 match x%4 with
 | 0=>nQW (x/4) m
 | 1=>nQX (x/4) m
 | 2=>nQY (x/4) m
 | 3=>nQZ (x/4) m
 | _=>quiet
theorem aF0(x m:ℕ):aFZ x m=report 4 asN x m:=by
 unfold aFZ report
 have h:=Nat.mod_lt x (by decide:0<4)
 generalize x%4=i at *
 interval_cases i
 · exact rJe _ _
 · exact rJf _ _
 · exact rJg _ _
 · exact rJh _ _
def aF1(x m:ℕ):=
 match x%6 with
 | 0=>nQ2 (x/6) m
 | 1=>nQ3 (x/6) m
 | 2=>nQ4 (x/6) m
 | 3=>nQ5 (x/6) m
 | 4=>nQ6 (x/6) m
 | 5=>nQ7 (x/6) m
 | _=>quiet
theorem aF2(x m:ℕ):aF1 x m=report 6 atr x m:=by
 unfold aF1 report
 have h:=Nat.mod_lt x (by decide:0<6)
 generalize x%6=i at *
 interval_cases i
 · exact rJS _ _
 · exact rJT _ _
 · exact rJU _ _
 · exact rJV _ _
 · exact rJW _ _
 · exact rJX _ _
end aaa.Biv
end
end
