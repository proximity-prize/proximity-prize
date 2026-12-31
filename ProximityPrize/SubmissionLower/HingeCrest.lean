import ProximityPrize.SubmissionLower.JointReduce
import ProximityPrize.SubmissionLower.CroppedDifference
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
section
section HingeFrame
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace Aster71.Hinge
variable{C R E f B J i j t b:Nat}

def Seat(C R E f J i b j:Nat):Prop:=
 let s:=R+2*f-b
 let r:=min E (J/2)
 j≤3*i∧j≤2*i+r∧j≤3*s∧j≤2*s+r ∧
 j≤ s+b+(C-f)∧j≤ s+b+r∧4*j≤6*s+3*b ∧
 3*j≤4*s+2*b+r∧j≤ i+J∧j≤ s+J∧2*j≤2*s+b+J

structure Phase(C R E f J:Nat):Prop where
 bound:R≤E
 less:E≤C
 set:f≤C
 pos:0<f
 first:f+min E (f-1)≤J
 last:J≤f+min E f

def brim(R f J t:Nat):=min (R+f-t) (2*R+2*f-J-2*t)

theorem advance(h:Phase C R E f J)(hb:b≤R+2*f)
  (hs:Seat C R E f J i b j)(hp:¬ Seat C R E f (J-1) i b j):
  f+J≤j:=by
 rcases h with ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
 simp only[Seat] at hs hp
 apply Classical.byContradiction
 intro h
 apply hp
 obtain⟨_,_,_,_,_,_,_,_,_,_,_⟩:=hs
 refine⟨by omega,by omega,by omega,by omega,by omega,by omega,
  by omega,by omega,by omega,by omega,by omega⟩

theorem Phase.steps(h:Phase C R E f J):
  0<J∧f≤J∧J≤2*f∧f+min E (f-1)≤J∧f=max ((J+1)/2) (J-E):=by
 rcases h with ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
 omega

theorem Phase.lower(h:Phase C R E f J)(hb:b≤R+2*f)
  (hs:Seat C R E f J i b (f+J+t)):
  t≤R∧J+t≤C+R∧f+t≤ i∧b≤brim R f J t:=by
 have hx:=h.steps
 rcases h with ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
 simp only[Seat] at hs
 obtain⟨_,_,_,_,_,_,_,_,_,_,_⟩:=hs
 unfold brim
 exact⟨by omega,by omega,by omega,by omega⟩

theorem Phase.accept(h:Phase C R E f J)
  (ht:t≤R)(hz:J+t≤C+R)
  (hi:f+t≤ i)(hu:b≤brim R f J t):
  Seat C R E f J i b (f+J+t):=by
 rcases h with ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
 unfold brim at hu
 unfold Seat
 refine⟨by omega,by omega,by omega,by omega,by omega,by omega,
  by omega,by omega,by omega,by omega,by omega⟩

theorem Phase.previous(h:Phase C R E f J)
  (ht:t≤R)(hz:J+t≤C+R)
  (hi:f+t< i)(hu:b<brim R f J t):
  Seat C R E f (J-1) i b (f+J+t):=by
 rcases h with ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
 unfold brim at hu
 unfold Seat
 refine⟨by omega,by omega,by omega,by omega,by omega,by omega,
  by omega,by omega,by omega,by omega,by omega⟩

theorem edge(h:Phase C R E f J)(hb:b≤R+2*f):
  Seat C R E f J i b j∧ ¬ Seat C R E f (J-1) i b j↔
   ∃t,j=f+J+t∧t≤R∧J+t≤C+R∧f+t≤ i∧b≤brim R f J t ∧
    (b=brim R f J t∨i=f+t):=by
 constructor
 · rintro ⟨hs,hp⟩
   have he:=advance h hb hs hp
   obtain⟨t,rfl⟩:∃t,j=f+J+t:=⟨j-(f+J),by omega⟩
   obtain⟨ht,hz,hi,hu⟩:=h.lower hb hs
   refine⟨t,rfl,ht,hz,hi,hu,?_⟩
   apply Classical.byContradiction
   intro hn
   exact hp (h.previous ht hz (by omega) (by omega))
 · rintro ⟨t,rfl,ht,hz,hi,hu,he⟩
   refine⟨h.accept ht hz hi hu,?_⟩
   intro hp
   have hx:=h.steps
   simp only[Seat] at hp
   obtain⟨_,_,_,_,_,_,_,_,_,_,_⟩:=hp
   unfold brim at he
   omega

theorem Phase.width(h:Phase C R E f J)(ht:t≤R):
  brim R f J t≤R+2*f ∧
  brim R f J t+2*t+2*J=min (R+f+t+2*J) (2*R+2*f+J):=by
 have hx:=h.steps
 unfold brim
 omega

theorem Phase.count(hC:2≤C)(h:Phase C R E f J)(ht:t≤R)(hz:J+t≤C+R):
  2*(2*f+J+2*t)≤3*(2*C+R) ∧
  brim R f J t+(C-f)+(f+t)≤2*(2*C+R):=by
 rcases h with ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
 unfold brim
 omega

variable{m a d z:Nat}

def active(C R E f J b i:Nat):=
 let s:=R+2*f-b
 let r:=min E (J/2)
 min (min (min (3*i) (2*i+r))
    (min (min (min (3*s) (2*s+r)) (min (s+b+(C-f)) (s+b+r)))
     (min ((6*s+3*b)/4) ((4*s+2*b+r)/3))))
  (min (min (i+J) (s+J)) ((2*s+b+J)/2))

theorem seats:j≤active C R E f J b i↔Seat C R E f J i b j:=by
 unfold active Seat
 simp only[Nat.le_min,Nat.le_div_iff_mul_le (by decide:0<2),
  Nat.le_div_iff_mul_le (by decide:0<3),Nat.le_div_iff_mul_le (by decide:0<4)]
 rw[Nat.mul_comm j 4,Nat.mul_comm j 3,Nat.mul_comm j 2]
 simp only[and_assoc]

theorem Seat.raise(h:Seat C R E f (J-1) i b j):Seat C R E f J i b j:=by
 simp only[Seat] at h ⊢
 obtain⟨_,_,_,_,_,_,_,_,_,_,_⟩:=h
 refine⟨by omega,by omega,by omega,by omega,by omega,by omega,
  by omega,by omega,by omega,by omega,by omega⟩

theorem Phase.either(h:Phase C R E f J):
  f=(J+1)/2∨R+f≤J:=by
 have:=h.steps
 have:=h.bound
 omega

theorem tally_linear(ht:t≤R)(hb:J≤2*f)
  (hf:f=(J+1)/2∨R+f≤J):
  let B:=brim R f J t
  (B=R+f-t∧f=(J+1)/2∧J+2*t≤2*R) ∨
  (B=2*R+2*f-J-2*t∧2*R≤J+2*t):=by
 unfold brim
 omega

theorem tally_one(f J t R m B:Nat)(h1:t≤R)(h2:J≤2*f)
  (h3:f=(J+1)/2∨R+f≤J)(h4:2*f+J+2*t≤ m)
  (h5:B=brim R f J t):
  B+(m-(f+J+t)+1)-(f+t) =
   min (m+1+R-(3*(J+2*t)+1)/2) (m+1+2*R-2*(J+2*t)):=by
 rw[h5]
 rcases tally_linear h1 h2 h3 with h | h<;>omega

theorem tally_two(C d a f J m t B:Nat)(hf:f≤C)
  (hf':B+(C-f)+d+(f+t)≤a)(hm:2*f+J+2*t≤ m):
  B+((min (m-(f+J+t)) (a-B-(C-f)-d)+1)-(f+t)) =
   min (a+1-(C+d)-t) (B+(m-(f+J+t)+1)-(f+t)):=by
 omega

theorem cap_tally(h:Phase C R E f J)
  (ht:t≤R)(hz:J+t≤C+R)(ha:2*(2*C+R+3*d)≤a)
  (hm:3*(2*C+R+3*d)≤2*m)(hC:2≤C):
  brim R f J t +
    ((min (m-(f+J+t)) (a-brim R f J t-(C-f)-d)+1)-(f+t)) =
   min (a+1-(C+d)-t)
    (min (m+1+R-(3*(J+2*t)+1)/2) (m+1+2*R-2*(J+2*t))):=by
 have hy:=h.count hC ht hz
 have h₁:2*f+J+2*t≤ m:=by omega
 have h₂:brim R f J t+(C-f)+d+(f+t)≤a:=by omega
 rw[tally_two C d a f J m t _ h.set h₂ h₁,
  tally_one f J t R m _ ht h.steps.2.2.1 h.either h₁ rfl]


end Aster71.Hinge
end HingeFrame

section HingeEdges
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000
namespace Aster71.Hinge
open Finset
variable{a m C R E d f B J i j t b:ℕ}

def slice(a m C R E d f J:ℕ):=
 ∑b∈range (R+2*f+1), ∑i∈range (a-b-(C-f)-d+1),(m-i-active C R E f J b i)

abbrev Point:=Σ (_:ℕ),Σ (_:ℕ),ℕ

def stepsAt(a m C R E d f J:ℕ):Finset Point:=
 (range (R+2*f+1)).sigma fun b=>(range (a-b-(C-f)-d+1)).sigma fun i=>
  Ioc (active C R E f (J-1) b i) (min (active C R E f J b i) (m-i))

theorem in_steps:
  (⟨b,i,j⟩:Point)∈stepsAt a m C R E d f J↔
  b≤R+2*f∧i≤a-b-(C-f)-d ∧
   (Seat C R E f J i b j∧ ¬ Seat C R E f (J-1) i b j)∧j≤ m-i:=by
 simp only[stepsAt,mem_sigma,mem_range,Nat.lt_succ_iff,mem_Ioc,Nat.le_min,seats,
  show active C R E f (J-1) b i<j↔ ¬ Seat C R E f (J-1) i b j from
   lt_iff_not_ge.trans (not_congr seats)]
 tauto

theorem slice_step(a m C R E d f J:ℕ):
  slice a m C R E d f (J-1) =
   slice a m C R E d f J+(stepsAt a m C R E d f J).card:=by
 simp only[slice,stepsAt,card_sigma,Nat.card_Ioc,←sum_add_distrib]
 apply sum_congr rfl
 intro b _
 apply sum_congr rfl
 intro i _
 have ht:active C R E f (J-1) b i≤active C R E f J b i:=
  seats.mpr (Seat.raise (seats.mp le_rfl))
 omega

def rowTop(a m C R d f J t:ℕ):=
 min (m-(f+J+t)) (a-brim R f J t-(C-f)-d)

def stair(B s n:ℕ):Finset (Σ _:ℕ,ℕ):=
 (range (B+1)).sigma fun b=>Icc s (if b=B then n else s)

theorem stair_card(B s n:ℕ):(stair B s n).card=B+(n+1-s):=by
 rw[stair,card_sigma,sum_range_succ]
 simp only[Nat.card_Icc,ite_true]
 have h:(∑b∈range B,((if b=B then n else s)+1-s))=B:=by
  rw[sum_congr rfl (g:=fun _=>1) (by
   intro b hb
   rw[if_neg (mem_range.mp hb).ne];omega)]
  simp
 rw[h]

def wedge(a m C R d f J:ℕ):Finset Point:=
 ((range (R+1)).filter (fun t=>J+t≤C+R)).sigma fun t=>
  stair (brim R f J t) (f+t) (rowTop a m C R d f J t)

theorem in_wedge(h:Phase C R E f J)(hC:2≤C)
  (ha:2*(2*C+R+3*d)≤a)(hm:3*(2*C+R+3*d)≤2*m):
  (⟨t,b,i⟩:Point)∈wedge a m C R d f J↔
   t≤R∧J+t≤C+R∧b≤brim R f J t∧f+t≤ i ∧
   (b=brim R f J t∨i=f+t)∧i≤a-b-(C-f)-d∧i+(f+J+t)≤m:=by
 simp only[wedge,stair,mem_sigma,mem_filter,mem_range,Nat.lt_succ_iff,mem_Icc,rowTop]
 by_cases ht:t≤R
 · by_cases hz:J+t≤C+R
   · have hx:=h.count hC ht hz
     generalize brim R f J t=B at *
     split<;>omega
   · simp[hz]
 · simp[ht]

def toPoint(f J:ℕ):Point→ Point
 | ⟨t,b,i⟩=>⟨b,i,f+J+t⟩

def fromPoint(f J:ℕ):Point→ Point
 | ⟨b,i,j⟩=>⟨j-(f+J),b,i⟩

theorem steps_wedge(h:Phase C R E f J)(hC:2≤C)
  (ha:2*(2*C+R+3*d)≤a)(hm:3*(2*C+R+3*d)≤2*m):
  (stepsAt a m C R E d f J).card=(wedge a m C R d f J).card:=by
 symm
 refine card_nbij' (toPoint f J) (fromPoint f J) ?_ ?_ ?_ ?_
 · rintro ⟨t,b,i⟩ hx
   obtain⟨ht,hz,hb,hi,he,h₁,h₂⟩:=(in_wedge h hC ha hm).mp hx
   have hb':=hb.trans (h.width ht).1
   exact in_steps.mpr ⟨hb',h₁,(edge h hb').mpr ⟨t,rfl,ht,hz,hi,hb,he⟩,by omega⟩
 · rintro ⟨b,i,j⟩ hx
   obtain⟨hb,hi,hx,hj⟩:=in_steps.mp hx
   obtain⟨t,rfl,ht,hz,hr,hu,he⟩:=(edge h hb).mp hx
   simp only[fromPoint,Nat.add_sub_cancel_left]
   have hpos:=h.pos
   exact(in_wedge h hC ha hm).mpr ⟨ht,hz,hu,hr,he,hi,by omega⟩
 · rintro ⟨t,b,i⟩ _
   simp only[fromPoint,toPoint,Nat.add_sub_cancel_left]
 · rintro ⟨b,i,j⟩ hx
   obtain⟨hb,_,hx,_⟩:=in_steps.mp hx
   obtain⟨t,rfl,_⟩:=(edge h hb).mp hx
   simp only[fromPoint,toPoint,Nat.add_sub_cancel_left]

def payout(a m P R J t:ℕ):=
 min (a+1-P-t) (min (m+1+R-(3*(J+2*t)+1)/2) (m+1+2*R-2*(J+2*t)))

def saving(a m P C R J:ℕ):=
 ∑t∈(range (R+1)).filter (fun t=>J+t≤C+R),payout a m P R J t

theorem slice_fee(h:Phase C R E f J)(hC:2≤C)
  (ha:2*(2*C+R+3*d)≤a)(hm:3*(2*C+R+3*d)≤2*m):
  slice a m C R E d f (J-1) =
   slice a m C R E d f J+saving a m (C+d) C R J:=by
 rw[slice_step,steps_wedge h hC ha hm,wedge,card_sigma,saving]
 congr 1
 refine sum_congr rfl fun t ht=> ?_
 obtain⟨hr,hz⟩:=mem_filter.mp ht
 rw[stair_card]
 exact cap_tally h (Nat.le_of_lt_succ (mem_range.mp hr)) hz ha hm hC

end Aster71.Hinge
end HingeEdges

section HingeLayer
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Aster71.Hinge
open Finset
variable{a m C R E d f B J i j t b:ℕ}

def budget(E f:ℕ):=f+min E f

theorem active_eq(i b C R E f:ℕ):
  active C R E f (budget E f) b i =
   Tickets.pairedGain i b (C-f) (R+2*f-b) E f:=by
 have he:min E (budget E f/2)=min E f:=by
  unfold budget;omega
 unfold active
 dsimp only
 rw[he]
 unfold budget Tickets.pairedGain Tickets.gain Tickets.limit
 dsimp only
 simp only[Nat.add_assoc]

theorem bump(hf:f<C):
  slice a m (C-1) (R+2) E d f (budget E f) =
   slice a m C R E d (f+1) (budget E f):=by
 have e:R+2+2*f=R+2*(f+1):=by omega
 have g:C-1-f=C-(f+1):=by omega
 simp only[slice,active,e,g]

def before(a m P C R J:ℕ):=
 ∑j∈range J,saving a m P C R (j+1)

theorem bump_total(hC:2≤C)(hr:R≤E)(he:E≤C)
  (ha:2*(2*C+R+3*d)≤a)(hm:3*(2*C+R+3*d)≤2*m)
  (hf:f<C):
  slice a m (C-1) (R+2) E d f (budget E f)+before a m (C+d) C R (budget E f) =
  slice a m C R E d (f+1) (budget E (f+1))+before a m (C+d) C R (budget E (f+1)):=by
 rw[bump hf]
 have hj:∀j,budget E f≤j→j<budget E (f+1) →
   slice a m C R E d (f+1) j =
   slice a m C R E d (f+1) (j+1)+saving a m (C+d) C R (j+1):=by
  intro j hl hu
  have phase:Phase C R E (f+1) (j+1):=by
   unfold budget at hl hu
   exact⟨hr,he,by omega,by omega,by omega,by omega⟩
  have hg:=slice_fee phase hC ha hm
  rw[Nat.add_sub_cancel] at hg
  exact hg
 have hx:=hj _ le_rfl (by unfold budget;omega)
 have hp:∀j,before a m (C+d) C R (j+1) =
   before a m (C+d) C R j+saving a m (C+d) C R (j+1):=fun j=>sum_range_succ _ _
 have h₀:budget E (f+1)=budget E f+1∨budget E (f+1)=budget E f+2:=by
  unfold budget;omega
 rcases h₀ with h | h
 · rw[h,hp,hx];omega
 · have hy:=hj (budget E f+1) (by omega) (by omega)
   rw[h,show budget E f+2=budget E f+1+1 by rfl,hp,hp,hx,hy];omega

def total(a m C R E d:ℕ):=
 ∑f∈range (C+1),slice a m C R E d f (budget E f)

theorem total_step(hC:2≤C)(hr:R≤E)(he:E≤C)
  (ha:2*(2*C+R+3*d)≤a)(hm:3*(2*C+R+3*d)≤2*m):
  total a m C R E d+before a m (C+d) C R (budget E C) =
   total a m (C-1) (R+2) E d+slice a m C R E d 0 0:=by
 let G:=fun j=>before a m (C+d) C R (budget E j)
 let B:=fun j=>slice a m (C-1) (R+2) E d j (budget E j)
 let F:=fun j=>slice a m C R E d j (budget E j)
 have aux:∀n≤C,(∑i∈range n,F (i+1))+G n= ∑i∈range n,B i:=by
  intro n
  induction n with
  | zero=>intro _;simp[G,budget,before]
  | succ n ih=>
   intro hn
   have hi:B n+G n=F (n+1)+G (n+1):=bump_total hC hr he ha hm hn
   specialize ih (by omega)
   rw[sum_range_succ,sum_range_succ]
   omega
 have h:=aux C le_rfl
 have h0:budget E 0=0:=by simp[budget]
 unfold total
 rw[sum_range_succ',show C-1+1=C by omega,h0]
 change (∑i∈range C,F (i+1))+_+G C=(∑i∈range C,B i)+_
 omega

theorem before_formula(hr:R≤E)(he:E≤C)(a m P:ℕ):
  before a m P C R (budget E C) =
   ∑t∈range (R+1), ∑x∈range (C+R-t),payout a m P R (x+1) t:=by
 unfold before saving
 simp only[sum_filter]
 rw[sum_comm]
 refine sum_congr rfl ?_
 intro t ht
 rw[←sum_filter]
 have h:(range (budget E C)).filter (fun j=>j+1+t≤C+R)=range (C+R-t):=by
  ext j
  simp only[mem_filter,mem_range,budget]
  omega
 rw[h]
end Aster71.Hinge
end HingeLayer

section HingePulse
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Aster71.Hinge
open Finset

variable{a m P C R d t v w s i j k n:ℕ}

def drop(s i:ℕ):=max ((3*i+1)/2) (2*i-s)
def pulse(s v i:ℕ):ℕ:=(v-i)-(v-drop s i)
def loss(s v:ℕ):ℕ:= ∑i∈range v,pulse s v (i+1)

theorem pulse_add(s v i:ℕ):pulse s v i+(v-drop s i)=v-i:=by
 unfold pulse drop
 omega

theorem pulse_mono(s i:ℕ)(h:w≤v):pulse s w i≤pulse s v i:=by
 unfold pulse drop
 omega

theorem extend(s v n:ℕ)(h:v≤n):
  (∑i∈range n,pulse s v (i+1))=loss s v:=by
 unfold loss
 symm
 refine sum_subset (range_mono h) ?_
 intro i _ hi
 simp only[mem_range] at hi
 unfold pulse
 omega

theorem loss_mono(s:ℕ)(h:w≤v):loss s w≤loss s v:=by
 rw[←extend s w v h,loss]
 exact sum_le_sum fun i _=>pulse_mono _ _ h

theorem loss_lip(s v w:ℕ):loss s v≤loss s w+v*(v-w):=by
 by_cases hv:v≤w
 · exact(loss_mono s hv).trans (Nat.le_add_right _ _)
 rw[←extend s w v (by omega),loss]
 have h:v*(v-w)= ∑_i∈range v,(v-w):=by simp
 rw[h,←sum_add_distrib]
 refine sum_le_sum fun i _=> ?_
 unfold pulse drop
 omega

def triangle(v:ℕ):= ∑i∈range v,(v-i)

theorem triangle_twice(v:ℕ):2*triangle v=v*(v+1):=by
 induction v with
 | zero=>simp[triangle]
 | succ v ih=>
  have h:triangle (v+1)=triangle v+(v+1):=by
   unfold triangle
   rw[sum_range_succ',Nat.add_comm _ (v+1-0),Nat.sub_zero,Nat.add_comm (v+1)]
   simp
  rw[h,Nat.mul_add,ih]
  ring

theorem budget_loss(s v:ℕ):loss s v≤triangle (v-1):=by
 have h:(∑i∈range v,(v-(i+1)))=triangle (v-1):=by
  cases v with
  | zero=>simp[triangle]
  | succ v=>rw[sum_range_succ];simp[triangle]
 rw[←h,loss]
 refine sum_le_sum fun i _=> ?_
 exact Nat.sub_le _ _

theorem loss_split(s v n:ℕ)(hn:v+s≤2*(n+1)):
  loss s v + ∑i∈range n,(v-drop s (i+1))=triangle (v-1):=by
 have hh:(∑i∈range n,(v-drop s (i+1))) =
   ∑i∈range v,(v-drop s (i+1)):=by
  by_cases h:n≤v
  · refine sum_subset (range_mono h) ?_
    intro i _ hi
    simp only[mem_range] at hi
    unfold drop
    omega
  symm
  refine sum_subset (range_mono (show v≤n by omega)) ?_
  intro i _ hi
  simp only[mem_range] at hi
  unfold drop
  omega
 rw[hh,loss,←sum_add_distrib]
 simp only[pulse_add]
 cases v with
 | zero=>simp[triangle]
 | succ v=>rw[sum_range_succ];simp[triangle]

def gross(m R t x:ℕ):=
 min (m+1+R-(3*(x+2*t)+1)/2) (m+1+2*R-2*(x+2*t))

theorem edge_adjust(ht:t≤R)(ha:P+t≤a)(x:ℕ):
  payout a m P R x t+(m+P+R-(a+2*t)-drop (R-t) x) =
   gross m R t x:=by
 unfold payout drop gross
 omega

theorem row_adjust(ht:t≤R)(ha:P+t≤a)
  (hn:m+P+R-(a+2*t)+(R-t)≤2*(C+R-t+1)):
  (∑i∈range (C+R-t),payout a m P R (i+1) t)
    + triangle (m+P+R-(a+2*t)-1) =
   (∑i∈range (C+R-t),gross m R t (i+1))+loss (R-t) (m+P+R-(a+2*t)):=by
 rw[←loss_split (R-t) (m+P+R-(a+2*t)) _ hn,Nat.add_comm (loss _ _),
  ←Nat.add_assoc,←sum_add_distrib]
 simp only[edge_adjust ht ha]

end Aster71.Hinge
end HingePulse

section HingeBase
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Aster71.Hinge
open Finset
variable{a m C R E d f B J i j t b n v P:ℕ}

theorem sum_triangle(m n:ℕ):
  (∑i∈range n,(m-i))+triangle (m-n)=triangle m:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[sum_range_succ,Nat.add_assoc,←Nat.sub_sub]
  have h (x:ℕ):x+triangle (x-1)=triangle x:=by
   cases x with
   | zero=>simp
   | succ x=>
    unfold triangle
    rw[Nat.succ_sub_one,sum_range_succ' (n:=x)]
    simp[Nat.add_comm]
  rw[h,ih]

theorem fixed_row(hm:2*t≤m)(ht:t≤n):
  (∑i∈range (n+1),(m-i-min i t))+triangle (m-t-(n+1)) =
   triangle (m-t)+triangle t:=by
 have h:(∑i∈range (n+1),(m-i-min i t)) =
   ∑i∈range (n+1),(m-t-i+(t-i)):=by
  exact sum_congr rfl fun i _=>by omega
 have hx:=sum_triangle t (n+1)
 rw[show t-(n+1)=0 by omega,show triangle 0=0 by simp[triangle],Nat.add_zero] at hx
 rw[h,sum_add_distrib,hx,add_right_comm,sum_triangle]

theorem origin_active(hb:b≤R):
  active C R E 0 0 b i=min i (R-b):=by
 simp only[active,Nat.mul_zero,Nat.add_zero,Nat.zero_div,Nat.min_zero,
  Nat.sub_zero]
 omega

def head(a m P R t:ℕ):=
 ∑i∈range (a-(R-t)-P+1),(m-i-min i t)

theorem origin_total(a m C R E d:ℕ):
  slice a m C R E d 0 0= ∑t∈range (R+1),head a m (C+d) R t:=by
 simp only[slice,Nat.mul_zero,Nat.add_zero,Nat.sub_zero]
 refine sum_nbij' (fun b=>R-b) (fun t=>R-t) ?_ ?_ ?_ ?_ ?_
 · intro b _
   rw[mem_range];omega
 · intro t _
   rw[mem_range];omega
 · intro b hb
   rw[mem_range] at hb;omega
 · intro t ht
   rw[mem_range] at ht;omega
 · intro b hb
   rw[mem_range] at hb
   unfold head
   rw[show R-(R-b)=b by omega,←Nat.sub_sub]
   refine sum_congr rfl fun i _=> ?_
   rw[origin_active (by omega:b≤R)]

theorem first_row(ht:t≤R)(ha:R+P≤a)(hm:2*R≤m):
  head a m P R t+triangle (m+P+R-(a+2*t)-1)=triangle (m-t)+triangle t:=by
 have h:m+P+R-(a+2*t)-1=m-t-(a-(R-t)-P+1):=by omega
 rw[h,head]
 exact fixed_row (by omega) (by omega)

def countAt(a m C R d:ℕ):=
 ∑t∈range (R+1), ∑i∈range (C+R-t),payout a m (C+d) R (i+1) t

def unsigned(m C R:ℕ):=
 ∑t∈range (R+1), ∑i∈range (C+R-t),gross m R t (i+1)

def whole(m R:ℕ):= ∑t∈range (R+1),(triangle (m-t)+triangle t)

def tailLoss(a m P R:ℕ):= ∑t∈range (R+1),loss (R-t) (m+P+R-(a+2*t))

theorem low_change(hC:2≤C)(hr:R≤E)(he:E≤C)
  (ha:2*(2*C+R+3*d)≤a)(hm:3*(2*C+R+3*d)≤2*m)
  (h₀:m+d≤a+C):
  total a m C R E d+unsigned m C R+tailLoss a m (C+d) R =
   total a m (C-1) (R+2) E d+whole m R:=by
 have h:=total_step hC hr he ha hm
 rw[before_formula hr he,origin_total] at h
 let O:=fun t=>triangle (m+(C+d)+R-(a+2*t)-1)
 have h₁:countAt a m C R d+(∑t∈range (R+1),O t) =
   unsigned m C R+tailLoss a m (C+d) R:=by
  unfold countAt unsigned tailLoss O
  rw[←sum_add_distrib,←sum_add_distrib]
  refine sum_congr rfl fun t ht=> ?_
  rw[mem_range] at ht
  exact row_adjust (by omega) (by omega) (by omega)
 have h₂:(∑t∈range (R+1),head a m (C+d) R t)+(∑t∈range (R+1),O t) =
   whole m R:=by
  rw[←sum_add_distrib,whole]
  refine sum_congr rfl fun t ht=> ?_
  rw[mem_range] at ht
  exact first_row (by omega) (by omega) (by omega)
 unfold countAt at h₁
 rw[Nat.add_assoc,←h₁,←Nat.add_assoc,h,Nat.add_assoc,h₂]
end Aster71.Hinge
end HingeBase

section HingeGross
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Aster71.Hinge
open Finset
variable{C R m n k t d P:ℕ}

theorem front_pairs(h:3*(2*C+R)≤2*m)(hc:R≤C)(hk:k+t≤R):
  (∑i∈range (2*k),(gross m R t (i+1):ℤ)) =
   k*(2*(m:ℤ)+2*R-6*t-3*k):=by
 induction k with
 | zero=>simp
 | succ k ih=>
  have h₁:(gross m R t (2*k+1):ℤ)=(m:ℤ)+1+R-(3*(k:ℤ)+2+3*t):=by
   unfold gross;omega
  have h₂:(gross m R t (2*k+1+1):ℤ)=(m:ℤ)+1+R-(3*(k:ℤ)+3+3*t):=by
   unfold gross;omega
  rw[show 2*(k+1)=2*k+1+1 by omega,sum_range_succ,sum_range_succ,h₁,h₂,ih (by omega)]
  push_cast
  ring

theorem back_pairs(h:3*(2*C+R)≤2*m)(hc:R≤C)(ht:t≤R)(hk:k+R≤C+t):
  (∑i∈range k,(gross m R t (2*(R-t)+i+1):ℤ)) =
   k*((m:ℤ)-2*R-k):=by
 induction k with
 | zero=>simp
 | succ k ih=>
  have h₁:(gross m R t (2*(R-t)+k+1):ℤ)=(m:ℤ)+1-2*R-2*(k+1:ℤ):=by
   unfold gross;omega
  rw[sum_range_succ,h₁,ih (by omega)]
  push_cast
  ring

def quad(m C R t:ℤ):ℤ:=
 (R-t)*(2*m-R-3*t)+(C-R+t)*(m-C-R-t)

theorem gross_sum(hm:3*(2*C+R)≤2*m)(hc:R≤C)(ht:t≤R):
  (∑i∈range (C+R-t),(gross m R t (i+1):ℤ))=quad m C R t:=by
 rw[show C+R-t=2*(R-t)+(C+t-R) by omega,sum_range_add,
  front_pairs hm hc (by omega),back_pairs hm hc ht (by omega)]
 rw[Nat.cast_sub ht,Nat.cast_sub (show R≤C+t by omega),Nat.cast_add,quad]
 ring

def sumPoly(m C R n:ℤ):ℤ:=
 n*(3*(m^2+m-2*(R+C)*m+2*C^2)
  + 6*(C+R)*(n-1)-(n-1)*(2*n-1))

theorem signed_sum(m C R n:ℕ):
  6*(∑i∈range n,(((m:ℤ)-i)*((m:ℤ)-i+1)+(i:ℤ)*(i+1)-2*quad m C R i)) =
   2*sumPoly m C R n:=by
 induction n with
 | zero=>simp[sumPoly]
 | succ n ih=>
  rw[sum_range_succ,mul_add,ih]
  push_cast
  unfold sumPoly quad
  ring

theorem signed_layer(hm:3*(2*C+R)≤2*m)(hc:R≤C):
  6*((whole m R:ℤ)-unsigned m C R)=sumPoly m C R (R+1):=by
 have he:=signed_sum m C R (R+1)
 have ht:2*((whole m R:ℤ)-unsigned m C R) =
   ∑i∈range (R+1),(((m:ℤ)-i)*((m:ℤ)-i+1)+(i:ℤ)*(i+1)-2*quad m C R i):=by
  unfold whole unsigned
  simp only[Nat.cast_sum,←sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun i hi=> ?_
  rw[mem_range] at hi
  have hl:i≤m:=by omega
  have hall (v:ℕ):2*(triangle v:ℤ)=(v:ℤ)*(v+1):=by
   exact_mod_cast triangle_twice v
  rw[gross_sum hm hc (by omega),Nat.cast_add,mul_sub,mul_add,hall,hall,Nat.cast_sub hl]
 rw[←ht,Nat.cast_add,Nat.cast_one] at he
 omega

def stepPoly(m P R:ℤ):ℤ:=
 (R+1)*(R+2)*(2*R^2-2*R*m+2*R+3*m^2-6*m*P+3*m+6*P^2)

def partialPoly(m P R n:ℤ):ℤ:=
 stepPoly m P R-stepPoly m (P-n) (R-n)

end Aster71.Hinge
end HingeGross
end
namespace Aster71.Hinge
open Finset Contact
open scoped Classical
variable{a w k p m d c b i s f e j C R P:ℕ}
set_option maxHeartbeats 800000
set_option maxRecDepth 12000
/-- Outside the removed triangle the additional cap follows from the weight. -/
theorem redundant(hs:s+b≤2*f+1)(h:Tickets.Fits i b c s e j):
  Tickets.Fits i b c s (min e f) j∧j≤ i+f+min e f ∧
  j≤ s+f+min e f∧2*j≤2*s+b+f+min e f:=by
 rcases h with ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩
 have hx:j≤3*f+1:=by omega
 have hy:2*j≤2*s+b+2*f:=by omega
 have hz:2*j≤2*s+b+f+e:=by
  by_cases h:b+e≤f
  · omega
  omega
 refine⟨⟨h₁,?_,h₃,?_,h₅,?_,h₇,?_⟩,?_,?_,?_⟩<;>omega

theorem saturation(hs:s+b≤2*f+1)(i c e:ℕ):
  Tickets.pairedGain i b c s e f=Tickets.gain i b c s e:=by
 obtain⟨⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩,h₉,h₁₀,h₁₁⟩:=
  redundant hs (Tickets.gain_fits i b c s e)
 apply le_antisymm
 · refine le_trans (min_le_left _ _) ?_
   unfold Tickets.gain Tickets.limit
   gcongr<;>exact min_le_left _ _
 · simp only[Tickets.pairedGain,le_min_iff]
   refine⟨?_,⟨h₉,h₁₀⟩,Nat.le_div_iff_mul_le (by decide:0<2) |>.mpr (by omega)⟩
   generalize Tickets.gain i b c s e=y at *
   simp only[Tickets.gain,Tickets.limit,le_min_iff]
   exact⟨⟨h₁,h₂⟩,⟨⟨h₃,h₄⟩,⟨h₅,h₆⟩⟩,
    (Nat.le_div_iff_mul_le (by decide:0<4)).mpr (by omega),
    (Nat.le_div_iff_mul_le (by decide:0<3)).mpr (by omega)⟩

def face(a w k p m d:ℕ):=
 ∑c∈range ((w-3*d)/2+1),if c+d≤p then
  ∑b∈range (w-3*d-2*c+1), ∑i∈range (a+1-(b+c+d)),
   Tickets.Joint.fee w k p m i b c d else 0

def bill(a w k p m:ℕ):= ∑d∈range (k+1),face a w k p m d

theorem unrestricted(hd:3*d≤w)(h:w<2*(p+1)+d)(a k m:ℕ):
  face a w k p m d=Trim.layerCost a w k m d:=by
 let g:=fun b c=> ∑i∈range (a+1-(b+c+d)),Tickets.fee w k m i b c d
 unfold face Trim.layerCost
 rw[Trim.lines_eq (w-3*d) g]
 refine sum_congr rfl fun c hc=> ?_
 rw[mem_range] at hc
 rw[if_pos (show c+d≤p by omega)]
 refine sum_congr rfl fun b hb=>sum_congr rfl fun i _=> ?_
 rw[mem_range] at hb
 change Tickets.Joint.fee _ _ _ _ _ _ _ _=Tickets.fee _ _ _ _ _ _ _
 unfold Tickets.Joint.fee Tickets.Joint.saved Tickets.fee Tickets.saved
 rw[saturation (by omega:w-(b+2*c+3*d)+b≤2*(p-(c+d))+1)]

theorem last_bill(hk:3*k≤w)(a m:ℕ):
  bill a w k (w/2) m=cost a w k m:=by
 rw[bill,Trim.sum_layers (by omega:k≤w/3)]
 refine sum_congr rfl fun d hd=> ?_
 rw[mem_range] at hd
 exact unrestricted (by omega) (by omega) _ _ _

theorem face_eq(hw:w=2*C+R+3*d)(ha:w≤a)(k m:ℕ):
  face a w k (C+d) m d=total a m C R (k-d) d:=by
 rw[face,←sum_filter]
 have hf:(range ((w-3*d)/2+1)).filter (fun c=>c+d≤C+d)=range (C+1):=by
  ext c
  rw[mem_filter,mem_range,mem_range];omega
 rw[hf,total]
 refine sum_nbij' (fun c=>C-c) (fun f=>C-f) ?_ ?_ ?_ ?_ ?_
 · intro c _;rw[mem_range];omega
 · intro f _;rw[mem_range];omega
 · intro c hc;rw[mem_range] at hc;omega
 · intro f hf';rw[mem_range] at hf';omega
 · intro c hc
   rw[mem_range] at hc
   rw[slice,show w-3*d-2*c=R+2*(C-c) by omega,show C-(C-c)=c by omega]
   refine sum_congr rfl fun b hb=> ?_
   rw[mem_range] at hb
   rw[show a+1-(b+c+d)=a-b-c-d+1 by omega]
   refine sum_congr rfl fun i _=> ?_
   rw[active_eq,show C-(C-c)=c by omega]
   unfold Tickets.Joint.fee Tickets.Joint.saved
   rw[show w-(b+2*c+3*d)=R+2*(C-c)-b by omega,
    show C+d-(c+d)=C-c by omega,Nat.sub_add_eq]

end Aster71.Hinge
section
section HingeStack
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
namespace Aster71.Hinge
open Finset Contact
variable{a w k p m d n R P:ℕ}

def tail(a m P R:ℕ):= ∑d∈range (R+1),tailLoss a m P (R-d)

theorem change_d(hw:w=2*P+R)(hk:(3*k≤w∧k+2≤P∧2*R≤P∧R+2≤P))(hr:R≤k)
  (ha:2*w≤a)(hm:3*w≤2*m)(hm':m≤a)(hd:d≤R):
  6*((face a w k P m d:ℤ)-face a w k (P-1) m d+tailLoss a m P (R-d)) =
   sumPoly m (P-d:ℕ) (R-d:ℕ) ((R-d:ℕ)+1:ℤ):=by
 have h:=low_change (C:=P-d) (R:=R-d) (E:=k-d) (a:=a) (m:=m) (d:=d)
  (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
 rw[Nat.sub_add_cancel (by omega:d≤P)] at h
 have hx:=signed_layer (C:=P-d) (R:=R-d) (m:=m) (by omega) (by omega)
 have hf:=face_eq (C:=P-d) (R:=R-d) (d:=d) (w:=w) (a:=a) (by omega) (by omega) k m
 have hg:=face_eq (C:=P-d-1) (R:=R-d+2) (d:=d) (w:=w) (a:=a) (by omega) (by omega) k m
 rw[Nat.sub_add_cancel (by omega:d≤P)] at hf
 rw[show P-d-1+d=P-1 by omega] at hg
 rw[hf,hg,←hx]
 omega

theorem series_step(hp:R≤P)(hn:n≤R+1)(m:ℕ):
  2*(∑d∈range n,sumPoly m (P-d:ℕ) (R-d:ℕ) ((R-d:ℕ)+1:ℤ)) =
  partialPoly m P R n:=by
 induction n with
 | zero=>simp[partialPoly]
 | succ n ih=>
  rw[sum_range_succ,mul_add,ih (by omega),Nat.cast_sub (show n≤P by omega),
   Nat.cast_sub (show n≤R by omega),Nat.cast_succ]
  unfold partialPoly stepPoly sumPoly
  ring

theorem series_full(hp:R≤P)(m:ℕ):
  2*(∑d∈range (R+1),sumPoly m (P-d:ℕ) (R-d:ℕ) ((R-d:ℕ)+1:ℤ)) =
  stepPoly m P R:=by
 rw[series_step hp le_rfl,partialPoly,Nat.cast_add,Nat.cast_one]
 unfold stepPoly
 ring

theorem change_p(hw:w=2*P+R)(hk:(3*k≤w∧k+2≤P∧2*R≤P∧R+2≤P))(hr:R≤k)
  (ha:2*w≤a)(hm:3*w≤2*m)(hm':m≤a):
  12*((bill a w k P m:ℤ)-bill a w k (P-1) m+tail a m P R)=stepPoly m P R:=by
 let g:=fun d=>(face a w k P m d:ℤ)-face a w k (P-1) m d
 have hs:(∑d∈range (R+1),g d)= ∑d∈range (k+1),g d:=by
  refine sum_subset (range_mono (by omega)) ?_
  intro d hd he
  simp only[mem_range] at hd he
  unfold g
  rw[unrestricted (by omega) (by omega),unrestricted (by omega) (by omega),sub_self]
 have hu:(bill a w k P m:ℤ)-bill a w k (P-1) m= ∑d∈range (R+1),g d:=by
  rw[hs,bill,bill,Nat.cast_sum,Nat.cast_sum,←sum_sub_distrib]
 rw[hu,tail,Nat.cast_sum,←sum_add_distrib,←series_full (by omega:R≤P) m,show(12:ℤ)=2*6 by rfl,
  mul_assoc,mul_sum (range (R+1)) _ (6:ℤ)]
 exact congrArg ((2:ℤ)*·) (sum_congr rfl fun d hd=>change_d hw hk hr ha hm hm'
  (Nat.le_of_lt_succ (mem_range.mp hd)))

def correction(a w p m:ℕ):=
 ∑i∈range (w/2-p),tail a m (p+1+i) (w-2*(p+1+i))

def refund(w p m:ℕ):=
 ∑i∈range (w/2-p),stepPoly m (p+1+i:ℕ) (w-2*(p+1+i):ℕ)

structure Scope(a w k p m:ℕ):Prop where
 size:2*w≤a
 lo:3*w≤2*m
 hi:m≤a
 room:(3*(k+1)≤w∧k+2≤p∧2*w≤5*p+4)
 cut:2*p≤w
 depth:w≤2*p+k

theorem bill_run(h:Scope a w k p m)(hn:n≤w/2-p):
  12*((bill a w k (p+n) m:ℤ)-bill a w k p m+
    ∑i∈range n,(tail a m (p+1+i) (w-2*(p+1+i)):ℤ)) =
   ∑i∈range n,stepPoly m (p+1+i:ℕ) (w-2*(p+1+i):ℕ):=by
 rcases h with ⟨ha,hm,hm',hk,hp,hr⟩
 induction n with
 | zero=>simp
 | succ n ih=>
  specialize ih (by omega)
  have h:=change_p (P:=p+1+n) (R:=w-2*(p+1+n)) (k:=k)
   (by omega:w=_) (by exact⟨by omega,by omega,by omega,by omega⟩) (by omega) ha hm hm'
  rw[show p+1+n-1=p+n by omega] at h
  rw[sum_range_succ,sum_range_succ,show p+n.succ=p+1+n by omega]
  omega

theorem bill_closed(h:Scope a w k p m):
  12*(bill a w k p m:ℤ)=12*cost a w k m-refund w p m+12*correction a w p m:=by
 have he:=bill_run h (n:=w/2-p) le_rfl
 rcases h with ⟨ha,hm,hm',hk,hp,hr⟩
 rw[show p+(w/2-p)=w/2 by omega,last_bill (by omega)] at he
 unfold refund correction
 rw[Nat.cast_sum]
 omega

end Aster71.Hinge
end HingeStack

section HingeFast
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Aster71.Hinge
open Finset
variable{a w p n m k P R:ℕ}

def atEnd(w p:ℕ)(g:ℤ→ℤ):ℤ:=
 g ((w:ℤ)-2*p-2)-g ((w:ℤ)-2*(w/2:ℕ)-2)

theorem boundary(f:ℕ→ℕ→ℤ)(g:ℤ→ℤ)(s:ℤ)
  (hf:∀P R:ℕ,w=2*P+R→s*f P R=g R-g ((R:ℤ)-2))(hp:2*p≤w):
  s*(∑i∈range (w/2-p),f (p+1+i) (w-2*(p+1+i)))=atEnd w p g:=by
 have h:∀n≤w/2-p,s*(∑i∈range n,f (p+1+i) (w-2*(p+1+i))) =
   g ((w:ℤ)-2*p-2)-g ((w:ℤ)-2*(p+n:ℕ)-2):=by
  intro n
  induction n with
  | zero=>simp
  | succ n ih=>
   intro hn
   rw[sum_range_succ,mul_add,ih (by omega),hf _ _ (by omega),
    show((w-2*(p+1+n):ℕ):ℤ)=(w:ℤ)-2*(p+n:ℕ)-2 by omega,
    show(w:ℤ)-2*(p+n:ℕ)-2-2=(w:ℤ)-2*(p+(n+1):ℕ)-2 by omega]
   omega
 specialize h (w/2-p) le_rfl
 rw[show p+(w/2-p)=w/2 by omega] at h
 exact h

def antiderivative(w m r:ℤ):ℤ:=
 (r+2)*(r+4)*(40*m^2*r+60*m^2+10*m*r^2-40*m*r*w+60*m*r-60*m*w+60*m+
  28*r^3-30*r^2*w+97*r^2+20*r*w^2-60*r*w+54*r+30*w^2)

/-- The polynomial at the lower endpoint vanishes at -2. At -1 the
remaining term is quadratic. Both cases use a single final subtraction. -/
def residualFee(w p m:ℕ):ℤ:=
 if 2*(p+1)≤w then
  let r:=w-2*(p+1)
  let a:=(r+2)*(r+4)
  let u:=w%2
  let positive:=a*(40*m*m*r+60*m*m+10*m*r*r+60*m*r+60*m+28*r*r*r+
   97*r*r+20*r*w*w+54*r+30*w*w)+u*60*m*w
  let negative:=a*(40*m*r*w+60*m*w+30*r*r*w+60*r*w) +
   u*15*(4*m*m+2*m+2*w*w+6*w+3)
  (positive:ℤ)-negative
 else 0

theorem residualFee_eq(hp:2*p≤w)(m:ℕ):
  residualFee w p m=atEnd w p (antiderivative w m):=by
 unfold residualFee atEnd
 split
 next hk=>
  dsimp only
  rw[show(w:ℤ)-2*(p:ℤ)-2= ↑(w-2*(p+1)) by omega,
   show(w:ℤ)-2*↑(w/2:ℕ)-2=↑(w%2)-2 by omega]
  unfold antiderivative
  rcases (show w%2=0∨w%2=1 by omega) with h|h<;>rw[h]<;>push_cast<;>ring
 next hk=>
  rw[show p=w/2 by omega,sub_self]

def rebate(w p m:ℕ):=residualFee w p m/80

theorem rebate_eq(hp:2*p≤w)(m:ℕ):rebate w p m=refund w p m:=by
 have h:80*refund w p m=atEnd w p (antiderivative w m):=by
  exact boundary (fun P R=>stepPoly m P R) _ _ (by
   intro P R he
   rw[he]
   push_cast
   unfold stepPoly antiderivative
   ring) hp
 rw[rebate,residualFee_eq hp,←h]
 omega

def tower(w p:ℕ):= ∑i∈range (w/2-p),triangle (w-2*(p+1+i)+1)
def rowPoly(r:ℤ):=(r+2)*(r+4)*(2*r+3)
def rowTotal(w p:ℕ):ℤ:=
 if 2*(p+1)≤w then
  let r:=w-2*(p+1)
  (↑((r+2)*(r+4)*(2*r+3)):ℤ) - ↑(3*(w%2))
 else 0

theorem rowTotal_eq(hp:2*p≤w):rowTotal w p=atEnd w p rowPoly:=by
 unfold rowTotal atEnd
 split
 next hk=>
  dsimp only
  rw[show(w:ℤ)-2*(p:ℤ)-2= ↑(w-2*(p+1)) by omega,
   show(w:ℤ)-2*↑(w/2:ℕ)-2=↑(w%2)-2 by omega]
  unfold rowPoly
  rcases (show w%2=0∨w%2=1 by omega) with h|h<;>rw[h]<;>push_cast<;>ring
 next hk=>
  rw[show p=w/2 by omega,sub_self]

def rows(w p:ℕ):=(rowTotal w p/24).toNat
def tri(n:ℕ):=n*(n+1)/2

theorem tri_eq(n:ℕ):tri n=triangle n:=by
 unfold tri
 have:=triangle_twice n
 omega

theorem rows_eq(hp:2*p≤w):rows w p=tower w p:=by
 have h:24*(tower w p:ℤ)=atEnd w p rowPoly:=by
  rw[tower,Nat.cast_sum]
  refine boundary (fun _ R=>(triangle (R+1):ℤ)) _ _ ?_ hp
  intro P R _
  have hu:2*(triangle (R+1):ℤ)=((R:ℤ)+1)*(R+1+1):=by
   exact_mod_cast triangle_twice (R+1)
  rw[show(24:ℤ)=12*2 by rfl,mul_assoc,hu]
  unfold rowPoly
  ring
 rw[rows,rowTotal_eq hp,←h]
 omega
end Aster71.Hinge
end HingeFast

section HingeShift
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace Aster71.Hinge
open Finset
variable{a w p n m k P R v r j b t x z:ℕ}

theorem tail_mono{f g:ℕ→ℕ→ℕ}(C:ℕ)
  (h:∀d t,d≤R→t≤R-d→f d t≤g d t+C):
  (∑d∈range (R+1),∑t∈range (R-d+1),f d t) ≤
   (∑d∈range (R+1),∑t∈range (R-d+1),g d t)+triangle (R+1)*C:=by
 rw[triangle,sum_mul,←sum_add_distrib]
 refine sum_le_sum fun d hd=> ?_
 rw[mem_range] at hd
 have he:(R+1-d)*C=∑_∈range (R-d+1),C:=by
  rw[sum_const,card_range,smul_eq_mul,show R+1-d=R-d+1 by omega]
 rw[he,←sum_add_distrib]
 exact sum_le_sum fun t ht=>h d t (by omega) (Nat.le_of_lt_succ (mem_range.mp ht))

theorem tail_max(hv:m+P+R≤a+v):
  tail a m P R≤triangle (R+1)*triangle (v-1):=by
 have h:tail a m P R≤(∑d∈range (R+1), ∑_t∈range (R-d+1),(0:ℕ)) +
   triangle (R+1)*triangle (v-1):=by
  unfold tail tailLoss
  refine tail_mono _ fun d t _ _=> ?_
  rw[zero_add]
  exact(loss_mono _ (by omega:m+P+(R-d)-(a+2*t)≤v)).trans (budget_loss ..)
 simpa only[sum_const_zero,zero_add] using h

theorem tail_shift(hv:m+P+R≤a+v)(hp:3≤P)(hb:b≤a)(hj:j≤m):
  tail a m P R≤tail (a-b) (m-j) (P-3) R+triangle (R+1)*(v*(j+3-b)):=by
 unfold tail tailLoss
 refine tail_mono _ fun d t _ _=> ?_
 refine(loss_lip _ _ _).trans (Nat.add_le_add_left ?_ _)
 exact Nat.mul_le_mul (by omega) (by omega)

def peak(a w p m:ℕ):=m+w-(a+p+1)

theorem three_shift(hp:3≤p)(hw:2*p≤w)(hb:b≤a)(hj:j≤m):
  correction a w p m≤correction (a-b) (w-6) (p-3) (m-j) +
   tower w p*(peak a w p m*(j+3-b)):=by
 rw[correction,correction,tower,show(w-6)/2-(p-3)=w/2-p by omega,sum_mul,
  ←sum_add_distrib]
 refine sum_le_sum fun i hi=> ?_
 rw[mem_range] at hi
 rw[show w-6-2*(p-3+1+i)=w-2*(p+1+i) by omega,
  show p-3+1+i=p+1+i-3 by omega]
 exact tail_shift (by unfold peak;omega) (by omega) hb hj

theorem two_shift(hp:2≤p)(hw:2*(p+1)≤w)(hb:b≤a)(hj:j≤m):
  correction a w p m≤correction (a-b) (w-6) (p-2) (m-j) +
   tower w p*(peak a w p m*(j+3-b)) +
   triangle (w-2*(p+1)+1)*triangle (peak a w p m-1):=by
 have h:=three_shift (p:=p+1) (by omega) hw hb hj
 rw[show p+1-3=p-2 by omega] at h
 have h₁:correction a w p m=correction a w (p+1) m+tail a m (p+1) (w-2*(p+1)):=by
  unfold correction
  rw[show w/2-p=w/2-(p+1)+1 by omega,sum_range_succ']
  simp only[Nat.add_zero,Nat.add_assoc,Nat.add_comm 1,Nat.add_left_comm 1]
 have h₂:tower w (p+1)≤tower w p:=by
  unfold tower
  rw[show w/2-p=w/2-(p+1)+1 by omega,sum_range_succ']
  refine le_trans ?_ (Nat.le_add_right _ _)
  refine sum_le_sum fun i _=> ?_
  rw[show p+1+(i+1)=p+1+1+i by omega]
 rw[h₁]
 refine Nat.add_le_add (h.trans (Nat.add_le_add_left ?_ _)) (tail_max (by unfold peak;omega))
 exact Nat.mul_le_mul h₂ (Nat.mul_le_mul_right _ (by unfold peak;omega))

end Aster71.Hinge
end HingeShift

section HingePay
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace Aster71.Hinge
open Finset Contact
variable{a w p n m k e b r j δ:ℕ}

def budgetTail(a w p m b r j:ℕ):=
 let v:=peak a w p m
 rows w p*(v*(j+3-b)) +
  (if r=2 then tri (w-2*(p+1)+1)*tri (v-1) else 0)

theorem both(hp:3≤p)(hw:2*(p+1)≤w)(hb:b≤a)(hj:j≤m)(hr:r=2∨r=3):
  correction a w p m≤correction (a-b) (w-6) (p-r) (m-j)+budgetTail a w p m b r j:=by
 simp only[budgetTail,rows_eq (by omega:2*p≤w),tri_eq]
 rcases hr with rfl | rfl
 · rw[if_pos rfl,←Nat.add_assoc]
   exact two_shift (by omega) hw hb hj
 · rw[if_neg (by decide:¬ (3:ℕ)=2),Nat.add_zero]
   exact three_shift hp (by omega) hb hj

def allowed(a w k p m:ℕ):Bool:=
 decide (2*w≤a∧3*w≤2*m∧m≤a∧(3*(k+1)≤w∧k+2≤p∧2*w≤5*p+4)∧2*p≤w∧w≤2*p+k)

theorem allowed_scope(h:allowed a w k p m=true):Scope a w k p m:=by
 simp only[allowed,decide_eq_true_eq] at h
 obtain⟨ha,hm,hu,hk,hp,hr⟩:=h
 exact⟨ha,hm,hu,hk,hp,hr⟩

def value(a w k p m:ℕ):=12*Trim.price a w k m-rebate w p m

theorem bill_value(h:Scope a w k p m):
  12*(bill a w k p m:ℤ) =
  value a w k p m+12*correction a w p m-12*Trim.errorFix a w k m:=by
 rw[bill_closed h,value,rebate_eq h.cut]
 rcases h with ⟨ha,hm,hu,hk,hp,hr⟩
 rw[Trim.price_eq ha (by omega) (by omega) (by omega)]
 ring

def penalty(a w k m b j:ℕ):=
 Trim.changeFee (w-3*(k+1)) (w-6-3*(k-2+1)) (Trim.arg w m a k)
  (Trim.arg (w-6) (m-j) (a-b) (k-2))

theorem error_shift(b j:ℕ)(hw:6≤w)(hk:2≤k)(a m:ℕ):
  Trim.errorFix (a-b) (w-6) (k-2) (m-j)≤Trim.errorFix a w k m+penalty a w k m b j:=by
 unfold Trim.errorFix penalty
 exact Trim.change_bound (by omega) (by omega)

def approved(a w k p b r m δ j:ℕ):Bool:=
 allowed a w k p m && allowed (a-b) (w-6) (k-2) (p-r) (m-j) &&
  decide (b≤a∧j≤m∧2≤k∧3≤p∧2*(p+1)≤w∧(r=2∨r=3) ∧
   value a w k p m+12*(penalty a w k m b j+budgetTail a w p m b r j:ℕ) ≤
   12*(δ:ℤ)+value (a-b) (w-6) (k-2) (p-r) (m-j))

theorem approved_le(h:approved a w k p b r m δ j=true):
  bill a w k p m≤δ+bill (a-b) (w-6) (k-2) (p-r) (m-j):=by
 simp only[approved,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨h₁,h₂⟩,hb,hj,hk,hp,hw,hr,hg⟩:=h
 have x:=bill_value (allowed_scope h₁)
 have y:=bill_value (allowed_scope h₂)
 have u:=both hp hw hb hj hr
 have v:=error_shift b j (by omega:6≤w) hk a m
 omega

def test(a w k p b r m e δ j:ℕ):=approved a w k p b r (m-e*j) δ j

theorem checked{e:ℕ}(h:test a w k p b r m e δ j=true):
  bill a w k p (m-e*j)≤δ+bill (a-b) (w-6) (k-2) (p-r) (m-(e+1)*j):=by
 rw[Nat.add_mul,one_mul,Nat.sub_add_eq]
 exact approved_le h
end Aster71.Hinge
end HingePay
end
section HingeCrest
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Aster71.Hinge
open Finset
variable{a w p m k P R C d t n:ℕ}

def units(a m P b:ℕ):=
 ∑i∈range (a-b-P+1),(m-(i+b+P))

def ridge(a m P R:ℕ):=
 ∑b∈range (R+1),units a m P b

theorem ridge_eq(a m P R:ℕ):
  ridge a m P R= ∑t∈range (R+1),units a m P (R-t):=by
 unfold ridge
 refine sum_nbij' (fun b=>R-b) (fun t=>R-t) ?_ ?_ ?_ ?_ ?_
 · intro b _;rw[mem_range];omega
 · intro t _;rw[mem_range];omega
 · intro b hb;rw[mem_range] at hb;omega
 · intro t ht;rw[mem_range] at ht;omega
 · intro b hb;rw[mem_range] at hb;rw[show R-(R-b)=b by omega]

theorem high_head(hp:R≤P)(ha:P+2*R≤a)(hm:a+2*R≤m)(ht:t≤R):
  head a m P R t=units a m P (R-t) +
   (a-(R-t)-P+1)*(P+R-2*t)+triangle t:=by
 have hz:2*t≤P+R:=by omega
 have h₁:=sum_triangle t (a-(R-t)-P+1)
 rw[show t-(a-(R-t)-P+1)=0 by omega,show triangle 0=0 by simp[triangle],Nat.add_zero] at h₁
 rw[←h₁]
 have h₂:(a-(R-t)-P+1)*(P+R-2*t) =
   ∑_i∈range (a-(R-t)-P+1),(P+R-2*t):=by simp
 rw[h₂,head,units,←sum_add_distrib,←sum_add_distrib]
 refine sum_congr rfl fun i hi=> ?_
 rw[mem_range] at hi;omega

def spread(a P R d t:ℤ):=
 2*(a+1-P-R+t)*(P+R-2*t)+t*(t+1)-2*(P-d+R-t)*(a+1-P-t)

theorem high_row(hc:R≤C)(ha:2*(2*C+R+3*d)≤a)
  (hm:a+2*(2*C+R+3*d)≤m)(ht:t≤R):
  2*((head a m (C+d) R t:ℤ)-units a m (C+d) (R-t) -
   (∑i∈range (C+R-t),payout a m (C+d) R (i+1) t:ℕ)) =
   spread a (C+d:ℕ) R d t:=by
 have hb:(∑i∈range (C+R-t),payout a m (C+d) R (i+1) t) =
   (C+R-t)*(a+1-(C+d)-t):=by
  have h:=sum_congr (s₁:=range (C+R-t)) (s₂:=range (C+R-t)) rfl
   (f:=fun i=>payout a m (C+d) R (i+1) t)
   (g:=fun _=>a+1-(C+d)-t) (by
    intro i hi;rw[mem_range] at hi;unfold payout;omega)
  rw[h,sum_const,card_range,smul_eq_mul]
 have hu:2*(triangle t:ℤ)=(t:ℤ)*(t+1):=by exact_mod_cast triangle_twice t
 rw[hb,high_head (by omega) (by omega) (by omega) ht,spread]
 push_cast [Nat.cast_sub (show R≥t by omega),Nat.cast_sub (show t≤C+R by omega),
  Nat.cast_sub (show C+d≤a+1 by omega),Nat.cast_sub (show R-t≤a by omega),
  Nat.cast_sub (show C+d≤a-(R-t) by omega),Nat.cast_sub (show 2*t≤C+d+R by omega),
  Nat.cast_sub (show t≤a+1-(C+d) by omega)]
 linear_combination hu

def piece(a P R d n:ℤ):=
 n*(-6*P*R-6*P*d+9*P*n-9*P-6*R^2+12*R*n-12*R+6*a*d-3*a*n+3*a-3*d*n+9*d-5*n^2+6*n-1)

def strip(a P R d:ℤ):=
 (R+1)*(3*P*R-6*P*d+R^2-3*R*a-3*R*d-4*R+6*a*d+6*d)

theorem spread_sum(a P R d n:ℕ):
  3*(∑t∈range n,spread a P R d t)=piece a P R d n:=by
 induction n with
 | zero=>simp[piece]
 | succ n ih=>
  rw[sum_range_succ,mul_add,ih,Nat.cast_succ]
  unfold spread piece;ring

theorem high_change(hc:2≤C)(hr:R≤k)(he:k≤C)
  (ha:2*(2*C+R+3*d)≤a)(hm:a+2*(2*C+R+3*d)≤m):
  6*((total a m C R k d:ℤ)-total a m (C-1) (R+2) k d-ridge a m (C+d) R) =
   strip a (C+d:ℕ) R d:=by
 have h:=total_step hc hr he ha (by omega:3*(2*C+R+3*d)≤2*m)
 rw[before_formula hr he,origin_total] at h
 have hs:=spread_sum a (C+d) R d (R+1)
 have hs':piece a (C+d:ℕ) R d (R+1:ℕ)=strip a (C+d:ℕ) R d:=by
  rw[Nat.cast_add (m:=R),Nat.cast_one];unfold piece strip;ring
 rw[hs'] at hs
 have ht:2*((∑t∈range (R+1),head a m (C+d) R t:ℕ) -
   (ridge a m (C+d) R:ℤ)-(countAt a m C R d:ℤ)) =
   ∑t∈range (R+1),spread a (C+d:ℕ) R d t:=by
  rw[ridge_eq,countAt]
  simp only[Nat.cast_sum,←sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun t th=> ?_
  rw[mem_range] at th
  simpa only[Nat.cast_sum] using high_row (hr.trans he) ha hm (t:=t) (by omega)
 unfold countAt at ht
 omega
end Aster71.Hinge
end HingeCrest

section HingePool
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace Aster71.Hinge
open Finset Contact Koala73.Geometry Koala73.Geometry.Halyard71 Koala73.Loom Koala73.Pivot7101
open scoped Classical
variable{a w k p m d c b i R P:ℕ}{x:Shape}

noncomputable def pool(a w k p:ℕ):=(Contact.entries a w k).filter fun x=>x 2+x 3≤p

theorem inside:x∈pool a w k p↔x.degree≤a∧ord x≤w∧x 3≤k∧x 2+x 3≤p:=by
 rw[pool,mem_filter,entry];tauto

theorem pool_full(a w k:ℕ):pool a w k (w/2)=Contact.entries a w k:=by
 ext x;rw[inside,entry,ord_eq];omega

noncomputable def charge(w k p m:ℕ)(x:Shape):=
 Tickets.Joint.fee w k p m (x 0) (x 1) (x 2) (x 3)

theorem bill_eq(hk:3*k≤w)(a p m:ℕ):
  bill a w k p m= ∑x∈pool a w k p,charge w k p m x:=by
 let g:=fun b c d=>if c+d≤p then
  ∑i∈range (a+1-(b+c+d)),Tickets.Joint.fee w k p m i b c d else 0
 have h:Contact.rows w k g= ∑x∈pool a w k p,charge w k p m x:=by
  rw[pool,sum_filter]
  refine Contact.rows_eq fun b c d _ _=> ?_
  have he:∀i,vec i b c d 2+vec i b c d 3=c+d:=fun _=>rfl
  simp only[g,he]
  by_cases ht:c+d≤p
  · simp only[ht,ite_true];rfl
  · simp only[ht,ite_false,sum_const_zero]
 rw[←h]
 simp only[Contact.rows,loop_eq,←sum_filter]
 have hf:(range (w/3+1)).filter (fun d=>d≤k)=range (k+1):=by
  ext d;rw[mem_filter,mem_range,mem_range];omega
 rw[hf,bill]
 refine sum_congr rfl fun d _=>sum_congr rfl fun c _=> ?_
 simp only[g]
 split<;>simp_all only[ite_true,ite_false,sum_const_zero]

noncomputable def band(a P R:ℕ)(f:Shape→ℕ):=
 ∑d∈range (R+1), ∑b∈range (R-d+1), ∑i∈range (a-b-P+1),
  f (vec i b (P-d) d)

theorem pool_step(hw:w=2*P+R)(ha:w≤a)(hr:R≤k)(hk:3*k≤w∧k<P)(f:Shape→ℕ):
  (∑x∈pool a w k P,f x) =
   (∑x∈pool a w k (P-1),f x)+band a P R f:=by
 let s:=(Contact.entries a w k).filter fun x=>x 2+x 3=P
 have hs:pool a w k P=pool a w k (P-1) ∪ s:=by
  ext x
  by_cases hx:x∈Contact.entries a w k<;>simp only[s,mem_filter,mem_union,pool,hx,true_and,false_and,or_self]<;>omega
 have hd:Disjoint (pool a w k (P-1)) s:=by
  rw[disjoint_left]
  intro x hx hy
  have hx':=(inside.mp hx).2.2.2
  have hy':=(mem_filter.mp hy).2
  omega
 rw[hs,sum_union hd]
 congr 1
 let g:=fun b c d=>if c+d=P then ∑i∈range (a+1-(b+c+d)),f (vec i b c d) else 0
 have h:Contact.rows w k g= ∑x∈s,f x:=by
  rw[show s=(Contact.entries a w k).filter (fun x=>x 2+x 3=P) from rfl,sum_filter]
  refine Contact.rows_eq fun b c d _ _=> ?_
  have he:∀i,vec i b c d 2+vec i b c d 3=c+d:=fun _=>rfl
  simp only[g,he]
  split<;>simp_all only[ite_true,ite_false,sum_const_zero]
 rw[←h]
 simp only[Contact.rows,loop_eq,←sum_filter]
 have hf:(range (w/3+1)).filter (fun d=>d≤k)=range (k+1):=by
  ext d;rw[mem_filter,mem_range,mem_range];omega
 rw[hf,band]
 let F:=fun d=> ∑c∈range ((w-3*d)/2+1),∑b∈range (w-3*d-2*c+1),g b c d
 have hh:(∑d∈range (R+1),F d)= ∑d∈range (k+1),F d:=by
  refine sum_subset (range_mono (by omega)) ?_
  intro d hd' he
  rw[mem_range] at hd'
  simp only[mem_range] at he
  refine sum_eq_zero fun c hc=>sum_eq_zero fun b _=> ?_
  rw[mem_range] at hc
  exact if_neg (by omega:¬ c+d=P)
 rw[←hh]
 refine sum_congr rfl fun d hd'=> ?_
 rw[mem_range] at hd'
 unfold F
 rw[sum_eq_single_of_mem (P-d) (mem_range.mpr (by omega)) (by
  intro c _ hc
  exact sum_eq_zero fun b _=>if_neg (by omega:¬ c+d=P))]
 rw[show w-3*d-2*(P-d)=R-d by omega]
 refine sum_congr rfl fun b hb=> ?_
 rw[mem_range] at hb
 simp only[g,if_pos (by omega:P-d+d=P),show a+1-(b+(P-d)+d)=a-b-P+1 by omega]

noncomputable def space(a w k p e n:ℕ):= ∑x∈pool a w k p,(n-e*x.degree)

theorem space_step(hw:w=2*P+R)(ha:w≤a)(hr:R≤k)(hk:3*k≤w∧k<P)(m:ℕ):
  space a w k P 1 m=space a w k (P-1) 1 m +
   ∑d∈range (R+1),ridge a m P (R-d):=by
 rw[space,space,pool_step hw ha hr hk,band]
 refine congrArg (_+·) (sum_congr rfl fun d hd=>
  sum_congr rfl fun b _=>sum_congr rfl fun i _=> ?_)
 rw[mem_range] at hd
 rw[one_mul,deg_eq]
 change m-(i+b+(P-d)+d)=m-(i+b+P)
 omega
end Aster71.Hinge
end HingePool

section HingeBalance
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Aster71.Hinge
open Finset Contact
variable{a w p m k P R C d t n:ℕ}

def primitive(a P R n:ℤ):=
 n*(-n+R+1)*(-n+R+2)*(3*P-3*a-n+R-3)

theorem strip_sum(hn:n≤R+1)(a P:ℕ):
  ∑d∈range n,strip a P (R-d:ℕ) d=primitive a P R n:=by
 induction n with
 | zero=>simp[primitive]
 | succ n ih=>
  rw[sum_range_succ,ih (by omega),Nat.cast_sub (by omega:n≤R),Nat.cast_succ]
  unfold primitive strip;ring

theorem strip_zero(R a P:ℕ):
  ∑d∈range (R+1),strip a P (R-d:ℕ) d=0:=by
 rw[strip_sum le_rfl,Nat.cast_add,Nat.cast_one]
 unfold primitive;ring

theorem high_d(hw:w=2*P+R)(ha:2*w≤a)(hm:a+2*w≤m)(hr:R≤k)(hk:(3*k≤w∧k+2≤P∧2*R≤P∧R+2≤P))
  (hd:d≤R):
  6*((face a w k P m d:ℤ)-face a w k (P-1) m d-ridge a m P (R-d)) =
   strip a P (R-d:ℕ) d:=by
 have h:=high_change (C:=P-d) (R:=R-d) (k:=k-d) (d:=d) (a:=a) (m:=m)
  (by omega) (by omega) (by omega) (by omega) (by omega)
 have hf:=face_eq (C:=P-d) (R:=R-d) (d:=d) (w:=w) (a:=a) (by omega) (by omega) k m
 have hg:=face_eq (C:=P-d-1) (R:=R-d+2) (d:=d) (w:=w) (a:=a) (by omega) (by omega) k m
 rw[Nat.sub_add_cancel (by omega:d≤P)] at h hf
 rw[show P-d-1+d=P-1 by omega] at hg
 rw[hf,hg,h]

theorem high_p(hw:w=2*P+R)(ha:2*w≤a)(hm:a+2*w≤m)(hr:R≤k)(hk:(3*k≤w∧k+2≤P∧2*R≤P∧R+2≤P)):
  bill a w k P m=bill a w k (P-1) m + ∑d∈range (R+1),ridge a m P (R-d):=by
 let g:=fun d=>(face a w k P m d:ℤ)-face a w k (P-1) m d
 have hs:(∑d∈range (R+1),g d)= ∑d∈range (k+1),g d:=by
  refine sum_subset (range_mono (by omega)) ?_
  intro d hd he
  simp only[mem_range] at hd he
  unfold g
  rw[unrestricted (by omega) (by omega),unrestricted (by omega) (by omega),sub_self]
 have hu:(bill a w k P m:ℤ)-bill a w k (P-1) m= ∑d∈range (R+1),g d:=by
  rw[hs,bill,bill,Nat.cast_sum,Nat.cast_sum,←sum_sub_distrib]
 have hv:6*((bill a w k P m:ℤ)-bill a w k (P-1) m -
   (∑d∈range (R+1),ridge a m P (R-d):ℕ))=0:=by
  rw[hu,Nat.cast_sum,←sum_sub_distrib,mul_sum,←strip_zero R a P]
  exact sum_congr rfl fun d hd=>high_d hw ha hm hr hk (Nat.le_of_lt_succ (mem_range.mp hd))
 omega

theorem balanced(ha:2*w≤a)(hm:a+2*w≤m)(hk:(3*k≤w∧k+2≤p∧2*w≤5*p+4))
  (hp:2*p≤w)(hr:w≤2*p+k)(h:cost a w k m≤columns a w k 1 m):
  bill a w k p m≤ space a w k p 1 m:=by
 have aux:∀n,p≤n→2*n≤w →
   (bill a w k n m≤space a w k n 1 m↔bill a w k p m≤space a w k p 1 m):=by
  intro n hn
  induction n,hn using Nat.le_induction with
  | base=>exact fun _=>Iff.rfl
  | succ n hn ih=>
   intro he
   have hw:w=2*(n+1)+(w-2*(n+1)):=by omega
   have h₁:=high_p (k:=k) hw ha hm (by omega) (by exact⟨by omega,by omega,by omega,by omega⟩)
   have h₂:=space_step (a:=a) (k:=k) hw (by omega) (by omega) (by omega) m
   rw[h₁,h₂,Nat.add_le_add_iff_right,Nat.add_sub_cancel]
   exact ih (by omega)
 apply(aux (w/2) (by omega) (by omega)).mp
 rw[last_bill (by omega),space,pool_full]
 exact h

end Aster71.Hinge
end HingeBalance
