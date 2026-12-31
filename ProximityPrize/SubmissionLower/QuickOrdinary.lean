import ProximityPrize.SubmissionLower.BevelGridTwo
import ProximityPrize.SubmissionLower.BevelSelectD
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
section
section OrdinaryGrid
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset Contact Biv Koala73.Geometry.Halyard71
open scoped Classical
variable{a b c d e h i j k l m n p q r s t u v w x y z:ℕ}

/-- Clear the denominator in the ordinary volume before summing its row progression. -/
def plainEval(a w q t:ℕ):ℤ:=
 if q≤t then
  let z:=t-q
  ↑(3*((w+1-z)*num z*(2*a+1+z%2+num z-w)))
 else 0

theorem plainEval_eq(ha:w≤a)(q t:ℕ):
  plainEval a w q t=6*((Banner.row a w q t).card:ℤ):=by
 rw[slices,plainEval]
 split
 · rw[tail_sum]
   have he (t:ℕ):
     2*(∑i∈range (num t),∑j∈range (w+1-t),(a+1-(j+second t i+third t i))) =
      (w+1-t)*(num t)*(2*a+1+t%2+num t-w):=by
    rw[mul_sum,sum_congr rfl (fun i hi=>cross ha (mem_range.mp hi)),←mul_sum,ascending,
     mul_assoc,show 2*a+1+t%2-w+num t=2*a+1+t%2+num t-w by omega]
   dsimp only
   rw[←he]
   push_cast
   ring
 simp

def ordinarySlice(w q i j:ℕ):=decide (j≤q∨q+w< i∨(q≤ i∧j≤q+w+1))

theorem ordinary_eval_series(ha:w≤a)(hc:ordinarySlice w q i j=true):
  Series (plainEval a w q) 6 i j:=by
 intro r hr
 have reach (k:ℕ) (hk:k< many (j-i) 6 r):i+r+6*k<j:=by
  have:=(within (by decide:0<6) hr).mp hk
  omega
 rw[ordinarySlice,decide_eq_true_eq] at hc
 rcases hc with h|h|⟨hi,hj⟩
 · refine Cubic.zero fun k hk=> ?_
   have:=reach k hk
   simp[plainEval,show ¬ q≤ i+r+6*k by omega]
 · refine Cubic.zero fun k hk=> ?_
   simp[plainEval,show q≤ i+r+6*k by omega,show w+1-(i+r+6*k-q)=0 by omega]
 let z:=i+r-q
 let A:ℤ:= ↑(w+1-z)
 let B:ℤ:= ↑(num z)
 let C:ℤ:= ↑(2*a+1+z%2+num z-w)
 refine⟨3*A*B*C,3*(A*(B+C)-6*B*C),3*(A-6*(B+C)),-18,?_⟩
 intro k hk
 have ht:=reach k hk
 have hz:i+r+6*k-q=z+6*k:=by unfold z;omega
 have hm:num (z+6*k)=num z+k:=by unfold num;omega
 have hw:(↑(w+1-(z+6*k)):ℤ)=A-6*k:=by unfold A z;omega
 have ht':(↑(2*a+1+(z+6*k)%2+num (z+6*k)-w):ℤ)=C+k:=by
  rw[hm]
  unfold C
  omega
 simp only[plainEval,ite_eq_left (by omega:q≤ i+r+6*k),hz,Nat.cast_mul,hw,ht']
 rw[hm,Nat.cast_add]
 unfold B
 ring

theorem shift_order(hb:b≤a)(hu:u≤w)(hq:q≤u)
  (h:∃c d:ℕ,2*c+3*d=q∧c+d≤b)(t:ℕ):
  (Banner.row (a-b) (w-u) q t).card≤(Banner.row a w 0 t).card:=by
 obtain⟨c,d,he,hd⟩:=h
 let y:Shape:=Finsupp.single 2 c+Finsupp.single 3 d
 refine card_le_card_of_injOn (fun x=>x+y) ?_ (fun x _ x' _ he=>add_right_cancel he)
 intro x hx
 change x∈Banner.row (a-b) (w-u) q t at hx
 rw[Banner.row,mem_filter,entry,ord_eq,deg_eq,Banner.tail_eq] at hx
 change x+y∈Banner.row a w 0 t
 rw[Banner.row,mem_filter,entry,ord_eq,deg_eq,Banner.tail_eq]
 simp only[y,Finsupp.add_apply,Finsupp.single_apply]
 norm_num at *
 omega

def ordinaryPlan(a w b u q:ℕ):RowPlan where
 eval:=fun t=>plainEval a w 0 t-plainEval (a-b) (w-u) q t
 stride:=6
 valid:=fun i j=>ordinarySlice w 0 i j && ordinarySlice (w-u) q i j
 breaks:=[q,w-u+q+1]

theorem ordinaryPlan_sound(ha:w≤a)(ht:w-u≤a-b)(hb:b≤a)(hu:u≤w)
  (hq:q≤u)(h:∃c d:ℕ,2*c+3*d=q∧c+d≤b):
  (ordinaryPlan a w b u q).Sound (Banner.increment a w b u q):=by
 refine⟨by exact Nat.succ_pos 5,?_,?_⟩
 · intro t
   simp only[ordinaryPlan,plainEval_eq ha,plainEval_eq ht,Banner.increment,
    Nat.cast_sub (shift_order hb hu hq h t),mul_sub]
 intro i j hh
 simp only[ordinaryPlan,Bool.and_eq_true] at hh ⊢
 exact(ordinary_eval_series ha hh.1).sub (ordinary_eval_series ht hh.2)

end Aster71.Swell
end
end OrdinaryGrid

section ScaledMarch
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e h i j k l m n p q r s t u v w x y z:ℕ}
namespace RowPlan
variable{P:RowPlan}{g:ℕ→ℕ}{xs:List Node}

def ramp(P:RowPlan)(s t q d i x j y:ℕ):=
 let a:=min t (max s ((i*d+q-1)/q))
 let den:=(j-i)*d
 let b:=y-x
 add (P.constantSum s a x) (P.splitSum t ((x:ℤ)*den-(i:ℤ)*d*b) (q*b) den a P.breaks)

theorem threshold(hq:0<q)(hd:0<d):
  (i*d+q-1)/q≤k↔i≤q*k/d:=by
 rw[Nat.le_div_iff_mul_le hd,←Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul hq,
  Nat.succ_mul,Nat.mul_comm k q]
 omega

theorem ramp_sound(h:P.Sound g)(hs:s≤t)(hi:i<j)(hq:0<q)(hd:0<d)
  (hh:P.ramp s t q d i x j y=some c):
  (∑k∈Ico s t,g k*(x+(q*k/d-i)*(y-x)/(j-i)))≤c:=by
 let a:=min t (max s ((i*d+q-1)/q))
 obtain⟨m,n,hm,hn,rfl⟩:=add_some hh
 have ha:s≤a:=le_min hs (le_max_left ..)
 have ht:a≤t:=min_le_left ..
 rw[←sum_Ico_consecutive _ ha ht]
 refine add_le_add ?_ (split_sound h (Nat.mul_pos (Nat.sub_pos_of_lt hi) hd) hn ?_)
 · refine le_trans (le_of_eq ?_) (constant_sound h hm)
   refine sum_congr rfl fun k hk=> ?_
   rw[mem_Ico] at hk
   have hh:¬i≤q*k/d:=by
    rw[←threshold hq hd]
    try dsimp only[a] at hk
    omega
   simp[show q*k/d-i=0 by omega]
 intro k hk
 rw[mem_Ico] at hk
 have hi':i≤q*k/d:=by rw[←threshold hq hd];dsimp only[a] at hk;omega
 have hb:(↑((q*k/d-i)*(y-x)/(j-i)):ℤ)*↑(j-i)≤(↑(q*k/d-i):ℤ)*↑(y-x):=by
  exact_mod_cast Nat.div_mul_le_self ((q*k/d-i)*(y-x)) (j-i)
 have hc:(↑(q*k/d):ℤ)*d≤ ↑q*k:=by exact_mod_cast Nat.div_mul_le_self (q*k) d
 rw[Nat.cast_sub hi'] at hb
 rw[Nat.cast_add,Nat.cast_mul]
 have h₁:=mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α:=ℤ) d)
 have h₂:=mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℤ) (y-x))
 linear_combination h₁+h₂

def scaled(P:RowPlan)(w u q s i x:ℕ):List Node→Option ℕ
 | []=>P.constantSum s (w+1) x
 | ⟨j,y⟩::xs=>
  let r:=max s (stop w u q j)
  if i<j then add (P.ramp s r q (6*radius u) i x j y) (P.scaled w u q r j y xs) else none

theorem scaled_sound(h:P.Sound g)(hs:s≤w+1)(hq:0<q)
  (hh:P.scaled w u q s i x xs=some c):
  (∑k∈Ico s (w+1),g k*bdr u q i x xs k)≤c:=by
 induction xs generalizing c s i x with
 | nil=>
  simp only[bdr,march]
  exact constant_sound h hh
 | cons p xs ih=>
  rcases p with ⟨j,y⟩
  rw[scaled] at hh
  split at hh
  · rename_i hi
    let r:=max s (stop w u q j)
    obtain⟨m,n,hm,hn,rfl⟩:=add_some hh
    have ha:s≤r:=le_max_left ..
    have ht:r≤w+1:=max_le hs (min_le_left ..)
    have hd:0<6*radius u:=by unfold radius;split<;>decide
    rw[←sum_Ico_consecutive _ ha ht]
    refine add_le_add (le_trans (le_of_eq ?_) (ramp_sound h ha hi hq hd hm)) (le_trans (le_of_eq ?_) (ih ht hn))
    · refine sum_congr rfl fun k hk=> ?_
      rw[mem_Ico] at hk
      have ht':=(stop_iff (j:=j) (u:=u) hq (hk.2.trans_le ht)).mp (by dsimp only[r] at hk;omega)
      rw[bdr,march,ite_eq_left ht']
    refine sum_congr rfl fun k hk=> ?_
    rw[mem_Ico] at hk
    have ht':=mt (stop_iff (j:=j) (u:=u) hq hk.2).mpr (by dsimp only[r] at hk;omega)
    rw[bdr,march,ite_eq_right ht',bdr]
  contradiction

end RowPlan
end Aster71.Swell
end
end ScaledMarch

section
set_option maxHeartbeats 8000000
set_option maxRecDepth 22000
set_option linter.all false
noncomputable section
namespace Aster71.Swell
namespace Prefix71
open Finset
variable {a b c d e g h i j k l m n p q r s t u v w x y z:ℕ}


local infixl:65 " +ₚ " => Nat.add
local infixl:65 " -ₚ " => Nat.sub
local infixl:70 " *ₚ " => Nat.mul
local infixl:70 " /ₚ " => Nat.div
local infixl:70 " %ₚ " => Nat.mod
private theorem addEq (a b:ℕ): Nat.add a b=a+b:=rfl
private theorem mulEq (a b:ℕ): Nat.mul a b=a*b:=rfl
private theorem subEq (a b:ℕ): Nat.sub a b=a-b:=rfl
private theorem divEq (a b:ℕ): Nat.div a b=a/b:=rfl
private theorem modEq (a b:ℕ): Nat.mod a b=a%b:=rfl
private def atom {α:Sort _}(n:ℕ)(f:ℕ→α):α:=Nat.casesOn (Nat.add n 1) (f 0) f
private theorem atomEq {α:Sort _}(n:ℕ)(f:ℕ→α):atom n f=f n:=rfl
private def tally(h m:ℕ): ℕ→ℕ×ℕ×ℕ
 | 0=>(h*ₚ(30+ₚm*ₚ(90+ₚm*ₚ(90)))+ₚ(30+ₚm*ₚ(105+ₚm*ₚ(135+ₚm*ₚ(60)))),
    h*ₚ(m*ₚ(105+ₚm*ₚ(315+ₚm*ₚ(360))))+ₚ(m*ₚ(120+ₚm*ₚ(420+ₚm*ₚ(570+ₚm*ₚ(270))))),
    h*ₚ(m*ₚ(75+ₚm*ₚ(645+ₚm*ₚ(1440+ₚm*ₚ(1620)))))+ₚ(m*ₚ(74+ₚm*ₚ(780+ₚm*ₚ(2110+ₚm*ₚ(2700+ₚm*ₚ(1296)))))))
 | 1=>(h*ₚ(30+ₚm*ₚ(120+ₚm*ₚ(90)))+ₚ(30+ₚm*ₚ(135+ₚm*ₚ(165+ₚm*ₚ(60)))),
    h*ₚ(m*ₚ(135+ₚm*ₚ(495+ₚm*ₚ(360))))+ₚ(m*ₚ(150+ₚm*ₚ(630+ₚm*ₚ(750+ₚm*ₚ(270))))),
    h*ₚ(m*ₚ(105+ₚm*ₚ(1005+ₚm*ₚ(2520+ₚm*ₚ(1620)))))+ₚ(m*ₚ(104+ₚm*ₚ(1170+ₚm*ₚ(3550+ₚm*ₚ(3780+ₚm*ₚ(1296)))))))
 | 2=>(h*ₚ(60+ₚm*ₚ(150+ₚm*ₚ(90)))+ₚ(60+ₚm*ₚ(195+ₚm*ₚ(195+ₚm*ₚ(60)))),
    h*ₚ(60+ₚm*ₚ(375+ₚm*ₚ(675+ₚm*ₚ(360))))+ₚ(60+ₚm*ₚ(450+ₚm*ₚ(1050+ₚm*ₚ(930+ₚm*ₚ(270))))),
    h*ₚ(120+ₚm*ₚ(945+ₚm*ₚ(2805+ₚm*ₚ(3600+ₚm*ₚ(1620)))))+ₚ(120+ₚm*ₚ(1064+ₚm*ₚ(3810+ₚm*ₚ(6430+ₚm*ₚ(4860+ₚm*ₚ(1296)))))))
 | 3=>(h*ₚ(90+ₚm*ₚ(180+ₚm*ₚ(90)))+ₚ(120+ₚm*ₚ(285+ₚm*ₚ(225+ₚm*ₚ(60)))),
    h*ₚ(150+ₚm*ₚ(645+ₚm*ₚ(855+ₚm*ₚ(360))))+ₚ(240+ₚm*ₚ(1080+ₚm*ₚ(1680+ₚm*ₚ(1110+ₚm*ₚ(270))))),
    h*ₚ(390+ₚm*ₚ(2295+ₚm*ₚ(4965+ₚm*ₚ(4680+ₚm*ₚ(1620)))))+ₚ(660+ₚm*ₚ(4034+ₚm*ₚ(9480+ₚm*ₚ(10750+ₚm*ₚ(5940+ₚm*ₚ(1296)))))))
 | 4=>(h*ₚ(120+ₚm*ₚ(210+ₚm*ₚ(90)))+ₚ(150+ₚm*ₚ(345+ₚm*ₚ(255+ₚm*ₚ(60)))),
    h*ₚ(270+ₚm*ₚ(945+ₚm*ₚ(1035+ₚm*ₚ(360))))+ₚ(360+ₚm*ₚ(1500+ₚm*ₚ(2160+ₚm*ₚ(1290+ₚm*ₚ(270))))),
    h*ₚ(870+ₚm*ₚ(4215+ₚm*ₚ(7485+ₚm*ₚ(5760+ₚm*ₚ(1620)))))+ₚ(1140+ₚm*ₚ(6434+ₚm*ₚ(13920+ₚm*ₚ(14350+ₚm*ₚ(7020+ₚm*ₚ(1296)))))))
 | 5=>(h*ₚ(150+ₚm*ₚ(240+ₚm*ₚ(90)))+ₚ(210+ₚm*ₚ(435+ₚm*ₚ(285+ₚm*ₚ(60)))),
    h*ₚ(420+ₚm*ₚ(1275+ₚm*ₚ(1215+ₚm*ₚ(360))))+ₚ(660+ₚm*ₚ(2310+ₚm*ₚ(2850+ₚm*ₚ(1470+ₚm*ₚ(270))))),
    h*ₚ(1620+ₚm*ₚ(6765+ₚm*ₚ(10365+ₚm*ₚ(6840+ₚm*ₚ(1620)))))+ₚ(2640+ₚm*ₚ(12284+ₚm*ₚ(22230+ₚm*ₚ(19390+ₚm*ₚ(8100+ₚm*ₚ(1296)))))))
 | _=>(0,0,0)

private def S(h:ℕ):ℕ→ℕ×ℕ×ℕ
 | 0=>(0,0,0)
 | n+1=>tally h (n/6) (n%6)

private def gain(h n:ℕ):=30*num n*(h+n%2+num n)

private theorem sweep(h n:ℕ):
 S h (n+1)=((S h n).1+gain h n,(S h n).2.1+n*gain h n,(S h n).2.2+n*(n*gain h n)):=by
 cases n with
 | zero=>simp only[S,tally,gain,num];norm_num[addEq,mulEq];ring
 | succ n=>
  have h0:(n+1)%2=(n%6+1)%2:=by omega
  have h1:num (n+1)=n/6+(if n%6=0 then 0 else if n%6=5 then 2 else 1):=by unfold num;split_ifs <;> omega
  have h2:(n+1)/6=n/6+(if n%6=5 then 1 else 0):=by split <;>omega
  have h3:(n+1)%6=(n%6+1)%6:=by omega
  rw[S,S,gain,h1,h0,h2,h3]
  have hd:n=6*(n/6)+n%6:=by omega
  have hi:n%6<6:=by omega
  generalize n/6=m at *
  generalize n%6=k at *
  rw[hd]
  interval_cases k <;> norm_num [tally,addEq,mulEq] <;> constructor <;> first | ring1 | constructor <;> ring1
private def pair(a w n:ℕ):ℕ×ℕ:=
 atom n fun n=>
 let t:=S (2*ₚa+ₚ1-ₚw) (min n (w+ₚ1))
 (((w+ₚ1)*ₚt.1-ₚt.2.1)/ₚ60,((w+ₚ1)*ₚt.2.1-ₚt.2.2)/ₚ60)

private def shape(a w b u q n:ℕ):ℕ×ℕ:=
 atom n fun n=>
 let p:=pair a w n
 let r:=pair (a-ₚb) (w-ₚu) (n-ₚq)
 (p.1-ₚr.1,p.2-ₚ(r.2+ₚq*ₚr.1))

private def sail(F:ℕ→ℕ×ℕ)(q d i x j y s t:ℕ):ℕ:=
 let p:=F t
 let r:=F s
 let c:=p.1-ₚr.1
 c*ₚx+ₚ(q*ₚ(p.2-ₚr.2)-ₚi*ₚd*ₚc)*ₚ(y-ₚx)/ₚ((j-ₚi)*ₚd)

private def cut(G:ℕ→ℕ→ℕ)(k s t:ℕ):=
 bif Nat.ble (s+ₚ1) k && Nat.ble (k+ₚ1) t then G s k +ₚ G k t else G s t

private def road(F:ℕ→ℕ×ℕ)(w u q s i x:ℕ):List Node→ℕ
 | []=>((F (w+ₚ1)).1-ₚ(F s).1)*ₚx
 | ⟨j,y⟩::xs=>
  let t:=max s (stop w u q j)
  let G:=sail F q (6*ₚradius u) i x j y
  (bif Nat.beq s t then 0 else cut (cut G (w-ₚu+ₚq+ₚ1)) q s t) +ₚ road F w u q t j y xs

def rapid(a w b u q i x c:ℕ)(xs:List Node):=
 Nat.ble (road (shape a w b u q) w u q 0 i x xs) c

private theorem gain_vol (ha:w≤a) (ht:t≤w+1):
 (w+1)*gain (2*a+1-w) t=t*gain (2*a+1-w) t+60*vol a w t:=by
 let f:=w+1-t
 let h:=2*a+1+t%2+num t-w
 have hv:f%2=0 ∨ num t%2=0 ∨ h%2=0:=by unfold f h;omega
 have he:(f*num t*h)%2=0:=by
  rw[Nat.mul_mod,Nat.mul_mod f]
  rcases hv with h|h|h <;>simp[h]
 have hd:f*num t*h=2*vol a w t:=by
  change _=2*(f*num t*h/2)
  omega
 rw[show 60*vol a w t=30*(2*vol a w t) by ring,←hd]
 rw[gain,show 2*a+1-w+t%2+num t=h by unfold h;omega]
 nth_rw 1 [show w+1=t+f by unfold f;omega]
 ring

private theorem balance (ha:w≤a) (hn:n≤w+1):
 let p:=S (2*a+1-w) n
 (w+1)*p.1=p.2.1+60*(∑k∈range n,vol a w k) ∧
 (w+1)*p.2.1=p.2.2+60*(∑k∈range n,k*vol a w k):=by
 induction n with
 | zero=>simp[S]
 | succ n ih=>
  specialize ih (by omega)
  let H:=2*a+1-w
  have hv:=gain_vol ha (t:=n) (by omega)
  dsimp only at ih ⊢
  rw[sweep,sum_range_succ,sum_range_succ]
  dsimp only
  constructor
  · rw[mul_add,ih.1,hv]
    ring
  · rw[mul_add,ih.2,show (w+1)*(n*gain H n)=n*((w+1)*gain H n) by ring]
    unfold H
    rw[hv]
    ring

private theorem pair_spec (ha:w≤a) (n:ℕ):
 pair a w n=(∑k∈range n,vol a w k,∑k∈range n,k*vol a w k):=by
 by_cases hn:n≤w+1
 · have hp:=balance ha hn
   dsimp only at hp
   simp only[pair,atomEq,addEq,mulEq,subEq,divEq,min_eq_left hn,hp.1,hp.2]
   congr 1 <;>omega
 · have ht:n=w+1+(n-(w+1)):=by omega
   have hp:=balance ha (le_refl (w+1))
   dsimp only at hp
   simp only[pair,atomEq,addEq,mulEq,subEq,divEq,min_eq_right (le_of_not_ge hn),hp.1,hp.2]
   have hz(k:ℕ):vol a w (w+1+k)=0:=by
    simp[vol,show w+1-(w+1+k)=0 by omega]
   rw[ht,sum_range_add _ (w+1) (n-(w+1)),sum_range_add _ (w+1) (n-(w+1))]
   simp only[hz,mul_zero,sum_const_zero,add_zero]
   congr 1 <;>omega

private def shifted(a w q t:ℕ):=if q≤t then vol a w (t-q) else 0
private theorem shift_spec(a w q n:ℕ):
 (∑k∈range n,shifted a w q k)=(∑k∈range (n-q),vol a w k) ∧
 (∑k∈range n,k*shifted a w q k)=(∑k∈range (n-q),k*vol a w k)+q*(∑k∈range (n-q),vol a w k):=by
 have hz(m:ℕ)(hm:m≤q):
   (∑k∈range m,shifted a w q k)=0 ∧ (∑k∈range m,k*shifted a w q k)=0:=by
  have he(k:ℕ)(hk:k∈range m):shifted a w q k=0:=by
   rw[mem_range] at hk
   simp[shifted,show ¬ q≤k by omega]
  exact ⟨sum_eq_zero he,sum_eq_zero fun k hk=>by rw[he k hk,mul_zero]⟩
 rcases le_total n q with h|h
 · simp [Nat.sub_eq_zero_of_le h,(hz n h).1,(hz n h).2]
 obtain ⟨m,rfl⟩:=Nat.exists_eq_add_of_le h
 rw[sum_range_add,sum_range_add]
 have hs(k:ℕ):shifted a w q (q+k)=vol a w k:=by simp[shifted]
 simp only[(hz q le_rfl).1,(hz q le_rfl).2,hs,Nat.add_sub_cancel_left,add_mul,
   sum_add_distrib,←mul_sum,zero_add,add_comm,true_and]

private theorem shape_spec (ha:w≤a) (ht:w-u≤a-b)
 (hl:∀k,shifted (a-b) (w-u) q k≤vol a w k) (n:ℕ):
 shape a w b u q n=(∑k∈range n,count a w b u q k,∑k∈range n,k*count a w b u q k):=by
 have he(k:ℕ):count a w b u q k=vol a w k-shifted (a-b) (w-u) q k:=rfl
 simp only[shape,atomEq,addEq,mulEq,subEq,pair_spec ha,pair_spec ht,he,mul_tsub]
 rw[sum_tsub_distrib _ (fun k _=>hl k),sum_tsub_distrib _ (fun k _=>Nat.mul_le_mul_left k (hl k))]
 rw[(shift_spec _ _ _ _).1,(shift_spec _ _ _ _).2]

variable {F:ℕ→ℕ×ℕ} {f:ℕ→ℕ}
private theorem span (f:ℕ→ℕ) (h:s≤t):
 (∑k∈range t,f k)-(∑k∈range s,f k)=∑k∈Ico s t,f k:=by
 have hs:=sum_Ico_consecutive f (Nat.zero_le s) h
 rw[←range_eq_Ico,←range_eq_Ico] at hs
 omega

private theorem slope (hd:0<d) (hi:∀k∈Ico s t,i≤q*k/d) (f:ℕ→ℕ) (e v:ℕ):
 (∑k∈Ico s t,f k*((q*k/d-i)*e/v)) ≤
 (q*(∑k∈Ico s t,k*f k)-i*d*(∑k∈Ico s t,f k))*e/(v*d):=by
 by_cases h:v=0
 · simp[h]
 apply (Nat.le_div_iff_mul_le (Nat.mul_pos (Nat.pos_of_ne_zero h) hd)).mpr
 rw[Nat.sub_mul]
 apply Nat.le_sub_of_add_le'
 simp only[mul_sum,sum_mul,←sum_add_distrib]
 refine sum_le_sum fun k hk=> ?_
 have he:=Nat.div_mul_le_self ((q*k/d-i)*e) v
 have hm: (q*k/d-i)*d+i*d≤q*k:=by
  rw[←add_mul,Nat.sub_add_cancel (hi k hk)]
  exact Nat.div_mul_le_self _ _
 calc
  _=f k*d*((q*k/d-i)*e/v*v)+i*d*f k*e:=by ring
  _≤f k*d*((q*k/d-i)*e)+i*d*f k*e:=Nat.add_le_add_right (Nat.mul_le_mul_left _ he) _
  _= ((q*k/d-i)*d+i*d)*(f k*e):=by ring
  _≤q*k*(f k*e):=Nat.mul_le_mul_right _ hm
  _= _:=by ring

private theorem sail_le(hF:∀ n,F n=(∑k∈range n,f k,∑k∈range n,k*f k))
 (h:s≤t)(hd:0<d)(hi:∀k∈Ico s t,i≤q*k/d):
 (∑k∈Ico s t,f k*(x+(q*k/d-i)*(y-x)/(j-i)))≤sail F q d i x j y s t:=by
 simp only[sail,hF,addEq,mulEq,subEq,divEq,span _ h,mul_add,sum_add_distrib]
 rw[←sum_mul]
 exact Nat.add_le_add_left (slope hd hi f (y-x) (j-i)) _

private theorem cut_le {G:ℕ→ℕ→ℕ} (hG:∀ r l, s ≤ r → r ≤ l → l ≤ t → (∑i∈Ico r l,f i)≤G r l)
 (k:ℕ)(hr:s≤r)(hrl:r≤l)(hl:l≤t):(∑i∈Ico r l,f i)≤cut G k r l:=by
 unfold cut
 cases h:(Nat.ble (r+ₚ1) k && Nat.ble (k+ₚ1) l)
 · exact hG r l hr hrl hl
 · simp only[Bool.and_eq_true,Nat.ble_eq,addEq] at h
   have h₁:r≤k:=by omega
   have h₂:k≤l:=by omega
   rw[←sum_Ico_consecutive f h₁ h₂]
   exact Nat.add_le_add (hG r k hr h₁ (by omega)) (hG k l (by omega) h₂ hl)

private theorem road_bound(hF:∀ n,F n=(∑k∈range n,f k,∑k∈range n,k*f k))
 (hq:0<q)(hs:s≤w+1)(hi:∀k∈Ico s (w+1),i≤q*k/(6*radius u)) (x:ℕ)(xs:List Node):
 (∑k∈Ico s (w+1),f k*bdr u q i x xs k)≤road F w u q s i x xs:=by
 induction xs generalizing s i x with
 | nil=>
  simp only[road,bdr,march,hF,addEq,subEq,mulEq,span f hs,←sum_mul]
  exact le_rfl
 | cons a xs ih=>
  rcases a with ⟨j,y⟩
  let t:=max s (stop w u q j)
  have ht:s≤t:=le_max_left ..
  have ht':t≤w+1:=max_le hs (min_le_left ..)
  have hpart(k:ℕ)(hk:k<w+1): k<stop w u q j ↔ q*k/(6*radius u)≤j:=
   stop_iff hq hk
  rw[road,←sum_Ico_consecutive _ ht ht']
  apply Nat.add_le_add
  · let g:=fun k=>f k*(x+(q*k/(6*radius u)-i)*(y-x)/(j-i))
    have hb(r l:ℕ)(hr:s≤r)(hrl:r≤l)(hl:l≤t):
      (∑k∈Ico r l,g k)≤sail F q (6*radius u) i x j y r l:=by
     have hd:0<6*radius u:=by unfold radius;split<;>decide
     exact sail_le hF hrl hd fun k hk=>hi k (Ico_subset_Ico hr (hl.trans ht') hk)
    by_cases h:s=t
    · rw[h,Ico_self,sum_empty];exact Nat.zero_le _
    have hz:Nat.beq s t=false:=Bool.eq_false_iff.mpr fun hh=>h (Nat.beq_eq.mp hh)
    refine le_trans (le_of_eq ?_) (show (∑k∈Ico s t,g k)≤_ from ?_)
    · exact sum_congr rfl fun k hk=>by
       rw[mem_Ico] at hk
       have he: q*k/(6*radius u)≤j:=(hpart k (hk.2.trans_le ht')).mp (by unfold t at hk;omega)
       rw[bdr,march,if_pos he]
    change _≤(bif Nat.beq s t then 0 else cut (cut _ _) _ s t)
    rw[hz]
    exact cut_le (s:=s) (t:=t) (fun r l=>cut_le hb (w-u+q+1)) q le_rfl ht le_rfl
  · have hy(k:ℕ)(hk:k∈Ico t (w+1)):¬q*k/(6*radius u)≤j:=by
     rw[mem_Ico] at hk
     rw[←hpart k hk.2]
     exact not_lt_of_ge ((le_max_right _ _).trans hk.1)
    refine le_trans (le_of_eq ?_) (ih ht' (fun k hk=>le_of_not_ge (hy k hk)) y)
    exact sum_congr rfl fun k hk=>by rw[bdr,march,if_neg (hy k hk),bdr]

theorem driven {xs:List Node} (ha:w≤a) (ht:w-u≤a-b) (hq:0<q)
 (hl:∀k,(if q≤k then vol (a-b) (w-u) (k-q) else 0)≤vol a w k)
 (hok:rapid a w b u q 0 x c xs=true):
 (∑k∈Ico 0 (w+1),count a w b u q k*bdr u q 0 x xs k)≤c:=by
 exact (road_bound (shape_spec ha ht (q:=q) hl) hq (Nat.zero_le _)
   (fun _ _=>Nat.zero_le _) x xs).trans (Nat.ble_eq.mp hok)

end Prefix71
end Aster71.Swell
end
end

section OrdinaryBank
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset Banner
open scoped Classical
variable{a b c d e h i j k l m n p q r s t u v w x y z:ℕ}{xs:List Node}

def plainCheck(a w b u q i x c:ℕ)(xs:List Node):Bool:=
 if i=0 then Prefix71.rapid a w b u q 0 x c xs else
 match (ordinaryPlan a w b u q).scaled w u q 0 i x xs with
 | none=>false
 | some v=>Nat.ble v c

theorem plain_bound(ha:w≤a)(ht:w-u≤a-b)(hb:b≤a)(hu:u≤w)
  (hq:0<q)(hq':q≤u)(he:∃c d:ℕ,2*c+3*d=q∧c+d≤b)
  (hok:plainCheck a w b u q i x c xs=true):
  rowSeries (count a w b u q) w u q 0 i x xs≤c:=by
 rw[rowSeries_eq _ hq (Nat.zero_le _)]
 by_cases hi:i=0
 · subst i
   rw[plainCheck,if_pos rfl] at hok
   refine Prefix71.driven ha ht hq (fun k=>?_) hok
   have h:=shift_order hb hu hq' he k
   rw[slices,slices,ite_eq_left (Nat.zero_le _),Nat.sub_zero,volume ha,volume ht] at h
   exact h
 rw[plainCheck,if_neg hi] at hok
 split at hok
 · contradiction
 rename_i z hz
 have hs:=RowPlan.scaled_sound (ordinaryPlan_sound ha ht hb hu hq' he) (Nat.zero_le _) hq hz
 simp_rw [count_eq ha ht] at hs
 exact hs.trans (Nat.ble_eq.mp hok)

theorem plainCard(hp:pageMix b u a w l e i x xs=true)(hb:b≤a)(hu:u≤w)
  (hs:2≤ start u)(hd:u≤3*b)
  (hc:∀q,start u≤q→ q≤u→plainCheck a w b u q i x c xs=true):
  Card b u a w l e c:=by
 have hp':=hp
 simp only[pageMix,Bool.and_eq_true,decide_eq_true_eq] at hp'
 obtain⟨⟨_,_,_,_,_,ha,ht⟩,_⟩:=hp'
 refine card hp ?_
 intro q hq hk
 refine plain_bound ha ht hb hu (by omega) hk ?_ (hc q hq hk)
 rcases (show q%3=0∨q%3=1∨q%3=2 by omega) with h|h|h
 · exact⟨0,q/3,by omega⟩
 · exact⟨2,q/3-1,by omega⟩
 exact⟨1,q/3,by omega⟩

end Aster71.Swell
end
end OrdinaryBank
end
set_option maxHeartbeats 6000000
set_option maxRecDepth 38000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset Banner
open scoped Classical
variable{a b c d e h i j k l m n p q r s t u v w x y z:ℕ}{xs:List Node}
def naturalRule(n a b c d e:ℕ):ℕ:=
 let g:=n*(n-1)
 let h:=g*(n-2)
 let l:=h*(n-3)
 let m:=l*(n-4)
 (120*n*a+60*g*b+20*h*(c+a)+5*l*(d+3*b)+m*(e+6*c+a)) -
  (60*g*a+20*h*(2*b)+5*l*(3*c+a)+m*(4*d+4*b))

def naturalPanel(f:ℕ→ℕ)(n:ℕ):=
 naturalRule n (f 0) (f 1) (f 2) (f 3) (f 4)

def foldGrid(f:ℕ→ℕ):ℕ→ℕ
 | 0=>0
 | k+1=>foldGrid f k+f k

def naturalPlain(a w q t:ℕ):=
 if q≤t then
  let z:=t-q
  3*((w+1-z)*num z*(2*a+1+z%2+num z-w))
 else 0

def paidRows(a w b u q t:ℕ):=
 naturalPlain a w 0 t-naturalPlain (a-b) (w-u) q t

theorem naturalRule_eq(n a b c d e:ℕ):
  naturalRule n a b c d e=(newtonSum n a b c d e).toNat:=by
 unfold naturalRule newtonSum
 have sub (p q:ℕ):p-q=((p:ℤ)-q).toNat:=by omega
 rw[sub]
 apply congrArg Int.toNat
 by_cases hn:4≤n
 · push_cast [Nat.cast_sub (show 1≤n by omega),Nat.cast_sub (show 2≤n by omega),
    Nat.cast_sub (show 3≤n by omega),Nat.cast_sub hn]
   ring
 interval_cases n<;>norm_num<;>ring

theorem panel_upper{f:ℕ→ℤ}{F:ℕ→ℕ}
  (he:∀k<n,f k=F k):quadrature f n≤naturalPanel F n:=by
 rw[naturalPanel,naturalRule_eq]
 suffices h:quadrature f n=newtonSum n (F 0) (F 1) (F 2) (F 3) (F 4) by
  rw[h]
  exact Int.self_le_toNat _
 unfold quadrature
 by_cases hn:4<n
 · rw[he 0 (by omega),he 1 (by omega),he 2 (by omega),he 3 (by omega),he 4 hn]
 interval_cases n<;>norm_num[newtonSum] <;>
  (try rw[he 0 (by decide)])<;>(try rw[he 1 (by decide)]) <;>
  (try rw[he 2 (by decide)])<;>(try rw[he 3 (by decide)])<;>ring

theorem foldGrid_eq(f:ℕ→ℕ)(n:ℕ):foldGrid f n= ∑k∈range n,f k:=by
 induction n with
 | zero=>simp[foldGrid]
 | succ n ih=>rw[foldGrid,ih,sum_range_succ]

theorem paidRows_clear(ha:w≤a)(ht:w-u≤a-b)(hb:b≤a)(hu:u≤w)
  (hq:q≤u)(hf:∃c d:ℕ,2*c+3*d=q∧c+d≤b)(t:ℕ):
  (ordinaryPlan a w b u q).eval t=(paidRows a w b u q t:ℤ):=by
 have hn:0≤(ordinaryPlan a w b u q).eval t:=by
  rw[(ordinaryPlan_sound ha ht hb hu hq hf).clear]
  positivity
 have aux (a w q t:ℕ):plainEval a w q t=(naturalPlain a w q t:ℤ):=by
  unfold plainEval naturalPlain
  split<;>simp
 simp only[ordinaryPlan,paidRows,aux] at hn ⊢
 omega

namespace RowPlan
variable{F:ℕ→ℕ}{P:RowPlan}{g:ℕ→ℕ}{A B:ℤ}{ks:List ℕ}

def cheapLeaf(P:RowPlan)(F:ℕ→ℕ)(i j:ℕ)(A B:ℤ)(d:ℕ):=
 (foldGrid (fun r=>naturalPanel (fun k=>
  let t:=i+r+P.stride*k
  F t*((A.toNat+B.toNat*t)-(-A).toNat)) (many (j-i) P.stride r)) P.stride)/(720*d)

variable{R:ℕ→ℕ}
theorem cheapLeaf_sound(h:P.Sound g)(he:∀t,P.eval t=(F t:ℤ))
  (hc:P.valid i j=true)(hd:0<d)(hb:0≤B)
  (ht:∀t∈Ico i j,(R t:ℤ)*d≤A+B*t):
  (∑t∈Ico i j,g t*R t)≤P.cheapLeaf F i j A B d:=by
 refine(leaf_sound h hc hd ht).trans ?_
 unfold leaf cheapLeaf
 apply Nat.div_le_div_right
 rw[Int.toNat_le]
 rw[gridSum,quadratureFast_eq,iSum_eq,foldGrid_eq,Nat.cast_sum]
 apply sum_le_sum
 intro r hr
 apply panel_upper
 intro k hk
 have h₁:=(within h.pos (mem_range.mp hr)).mp hk
 let t:=i+r+P.stride*k
 have hv:t∈Ico i j:=by rw[mem_Ico];unfold t;omega
 have hn:=(show(0:ℤ)≤R t*(d:ℤ) by positivity).trans (ht t hv)
 dsimp only
 rw[he,Nat.cast_mul]
 congr 1
 change A+B*(t:ℤ)=((A.toNat+B.toNat*t-(-A).toNat:ℕ):ℤ)
 have hh:(↑(B.toNat*t):ℤ)=B*t:=by rw[Nat.cast_mul,Int.toNat_of_nonneg hb]
 omega

def quickSplit(P:RowPlan)(F:ℕ→ℕ)(j:ℕ)(A B:ℤ)(d:ℕ):ℕ→ List ℕ→Option ℕ
 | i,[]=>if i=j then some 0 else if P.valid i j then some (P.cheapLeaf F i j A B d) else none
 | i,k::ks=>
  if i=j then some 0 else
  if P.valid i j then some (P.cheapLeaf F i j A B d) else
  if i<k∧k<j then
   if P.valid i k then (P.quickSplit F j A B d k ks).map (P.cheapLeaf F i k A B d + ·) else none
  else P.quickSplit F j A B d i ks

theorem quickSplit_sound(h:P.Sound g)(hf:∀t,P.eval t=(F t:ℤ))(hd:0<d)(hb₀:0≤B)(hh:P.quickSplit F j A B d i ks=some c)
  (ht:∀t∈Ico i j,(R t:ℤ)*d≤A+B*t):
  (∑t∈Ico i j,g t*R t)≤c:=by
 induction ks generalizing i c with
 | nil=>
  rw[quickSplit] at hh
  split at hh
  · subst i;simp
  split at hh
  · cases hh;exact cheapLeaf_sound h hf ‹_› hd hb₀ ht
  contradiction
 | cons k ks ih=>
  rw[quickSplit] at hh
  split at hh
  · subst i;simp
  split at hh
  · cases hh;exact cheapLeaf_sound h hf ‹_› hd hb₀ ht
  split at hh
  · rename_i hv
    split at hh
    · rename_i hk
      obtain⟨b,hb,rfl⟩:=Option.map_eq_some_iff.mp hh
      rw[←sum_Ico_consecutive _ hv.1.le hv.2.le]
      refine add_le_add (cheapLeaf_sound h hf hk hd hb₀ ?_) (ih hb ?_) <;>
       intro t h₁<;>apply ht<;>rw[mem_Ico] at *<;>omega
    contradiction
  exact ih hh ht

def quickConst(P:RowPlan)(F:ℕ→ℕ)(s t x:ℕ):=P.quickSplit F t x 0 1 s P.breaks

theorem quickConst_sound(h:P.Sound g)(hf:∀t,P.eval t=(F t:ℤ))(hh:P.quickConst F s t x=some c):
  (∑k∈Ico s t,g k*x)≤c:=by
 refine quickSplit_sound h hf (by decide:0<1) (by decide:(0:ℤ)≤0) hh (R:=fun _=>x) ?_
 intro k hk
 simp

def quickRamp(P:RowPlan)(F:ℕ→ℕ)(s t q d i x j y:ℕ):=
 let a:=min t (max s ((i*d+q-1)/q))
 let den:=(j-i)*d
 let b:=y-x
 add (P.quickConst F s a x) (P.quickSplit F t ((x:ℤ)*den-(i:ℤ)*d*b) (q*b) den a P.breaks)

theorem quickRamp_sound(h:P.Sound g)(hf:∀t,P.eval t=(F t:ℤ))(hs:s≤t)(hi:i<j)(hq:0<q)(hd:0<d)
  (hh:P.quickRamp F s t q d i x j y=some c):
  (∑k∈Ico s t,g k*(x+(q*k/d-i)*(y-x)/(j-i)))≤c:=by
 let a:=min t (max s ((i*d+q-1)/q))
 obtain⟨m,n,hm,hn,rfl⟩:=add_some hh
 have ha:s≤a:=le_min hs (le_max_left ..)
 have ht:a≤t:=min_le_left ..
 rw[←sum_Ico_consecutive _ ha ht]
 refine add_le_add ?_ (quickSplit_sound h hf (Nat.mul_pos (Nat.sub_pos_of_lt hi) hd) (by positivity) hn ?_)
 · refine le_trans (le_of_eq ?_) (quickConst_sound h hf hm)
   refine sum_congr rfl fun k hk=> ?_
   rw[mem_Ico] at hk
   have hh:¬i≤q*k/d:=by
    rw[←threshold hq hd]
    try dsimp only[a] at hk
    omega
   simp[show q*k/d-i=0 by omega]
 intro k hk
 rw[mem_Ico] at hk
 have hi':i≤q*k/d:=by rw[←threshold hq hd];dsimp only[a] at hk;omega
 have hb:(↑((q*k/d-i)*(y-x)/(j-i)):ℤ)*↑(j-i)≤(↑(q*k/d-i):ℤ)*↑(y-x):=by
  exact_mod_cast Nat.div_mul_le_self ((q*k/d-i)*(y-x)) (j-i)
 have hc:(↑(q*k/d):ℤ)*d≤ ↑q*k:=by exact_mod_cast Nat.div_mul_le_self (q*k) d
 rw[Nat.cast_sub hi'] at hb
 rw[Nat.cast_add,Nat.cast_mul]
 have h₁:=mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α:=ℤ) d)
 have h₂:=mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℤ) (y-x))
 linear_combination h₁+h₂

def quickList(P:RowPlan)(F:ℕ→ℕ)(w u q s i x:ℕ):List Node→Option ℕ
 | []=>P.quickConst F s (w+1) x
 | ⟨j,y⟩::xs=>
  let r:=max s (stop w u q j)
  if i<j then add (P.quickRamp F s r q (6*radius u) i x j y) (P.quickList F w u q r j y xs) else none

theorem quickList_sound(h:P.Sound g)(hf:∀t,P.eval t=(F t:ℤ))(hs:s≤w+1)(hq:0<q)
  (hh:P.quickList F w u q s i x xs=some c):
  (∑k∈Ico s (w+1),g k*bdr u q i x xs k)≤c:=by
 induction xs generalizing c s i x with
 | nil=>
  simp only[bdr,march]
  exact quickConst_sound h hf hh
 | cons p xs ih=>
  rcases p with ⟨j,y⟩
  rw[quickList] at hh
  split at hh
  · rename_i hi
    let r:=max s (stop w u q j)
    obtain⟨m,n,hm,hn,rfl⟩:=add_some hh
    have ha:s≤r:=le_max_left ..
    have ht:r≤w+1:=max_le hs (min_le_left ..)
    have hd:0<6*radius u:=by unfold radius;split<;>decide
    rw[←sum_Ico_consecutive _ ha ht]
    refine add_le_add (le_trans (le_of_eq ?_) (quickRamp_sound h hf ha hi hq hd hm)) (le_trans (le_of_eq ?_) (ih ht hn))
    · refine sum_congr rfl fun k hk=> ?_
      rw[mem_Ico] at hk
      have ht':=(stop_iff (j:=j) (u:=u) hq (hk.2.trans_le ht)).mp (by dsimp only[r] at hk;omega)
      rw[bdr,march,ite_eq_left ht']
    refine sum_congr rfl fun k hk=> ?_
    rw[mem_Ico] at hk
    have ht':=mt (stop_iff (j:=j) (u:=u) hq hk.2).mpr (by dsimp only[r] at hk;omega)
    rw[bdr,march,ite_eq_right ht',bdr]
  contradiction

end RowPlan

def quickCheck(a w b u q i x c:ℕ)(xs:List Node):=
 plainCheck a w b u q i x c xs || match (ordinaryPlan a w b u q).quickList (paidRows a w b u q) w u q 0 i x xs with
 | none=>false
 | some v=>decide (v≤c)

theorem quickBound(ha:w≤a)(ht:w-u≤a-b)(hb:b≤a)(hu:u≤w)
  (hq:0<q)(hq':q≤u)(he:∃c d:ℕ,2*c+3*d=q∧c+d≤b)
  (hok:quickCheck a w b u q i x c xs=true):
  rowSeries (count a w b u q) w u q 0 i x xs≤c:=by
 rw[quickCheck,Bool.or_eq_true] at hok
 rcases hok with hf|hok
 · exact plain_bound ha ht hb hu hq hq' he hf
 split at hok
 · contradiction
 rename_i z hz
 rw[decide_eq_true_eq] at hok
 rw[rowSeries_eq _ hq (Nat.zero_le _)]
 have hs:=RowPlan.quickList_sound (ordinaryPlan_sound ha ht hb hu hq' he) (paidRows_clear ha ht hb hu hq' he) (Nat.zero_le _) hq hz
 simp_rw [count_eq ha ht] at hs
 exact hs.trans hok

theorem quickCard(hp:pageMix b u a w l e i x xs=true)(hb:b≤a)(hu:u≤w)
  (hs:2≤ start u)(hd:u≤3*b)
  (hc:∀q,start u≤q→ q≤u→ quickCheck a w b u q i x c xs=true):
  Card b u a w l e c:=by
 have hp':=hp
 simp only[pageMix,Bool.and_eq_true,decide_eq_true_eq] at hp'
 obtain⟨⟨_,_,_,_,_,ha,ht⟩,_⟩:=hp'
 refine card hp ?_
 intro q hq hk
 refine quickBound ha ht hb hu (by omega) hk ?_ (hc q hq hk)
 rcases (show q%3=0∨q%3=1∨q%3=2 by omega) with h|h|h
 · exact⟨0,q/3,by omega⟩
 · exact⟨2,q/3-1,by omega⟩
 exact⟨1,q/3,by omega⟩

end Aster71.Swell
end
