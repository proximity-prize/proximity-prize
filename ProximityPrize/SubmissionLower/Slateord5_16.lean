-- SixLinearRows
import ProximityPrize.SubmissionLower.Slateord5_15
import ProximityPrize.SubmissionLower.YCost18
set_option linter.all false
set_option Elab.async false
section SixLinearRows
set_option maxHeartbeats 1800000
set_option maxRecDepth 28000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap
open Finset aab
open scoped Classical
variable{a b c d e h i j k l m n p q r s t u v w x y z:ℕ}{cuts:List ℕ}{xs:List Node}
def f1C(b u a w l e i x:ℕ):List Node→Bool
 | []=>decide (u*w/(6*radius u)≤ i) &&
   (aaX b u a 0 l e i x || aaY b u a 0 l e i x)
 | ⟨j,y⟩ :: xs=>decide (i<j∧x≤y) && aa3 b u a 0 l e i x j y &&
   f1C b u a w l e j y xs
theorem jYo(he:0<e)(hk:k≤u*w/(6*radius u))
  (h:f1C b u a w l e i x xs=true):
  ∃(s:ℕ) (z:ℚ),k≤s∧z<(march k i x xs:ℚ)+1 ∧
   (aai b u a 0 l e s z∨aaj b u a 0 l e s z):=by
 induction xs generalizing i x with
 | nil=>
  rw[f1C,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at h
  refine⟨i,x,hk.trans h.1,by rw[march];linarith,?_⟩
  exact h.2.imp (aaZ he) (aa0 he)
 | cons p xs ih=>
  rcases p with ⟨j,y⟩
  rw[f1C,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain⟨⟨⟨hi,hx⟩,hj⟩,hh⟩:=h
  rw[march]
  split
  next hkj=>
   rw[aa3,Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true] at hj
   rcases hj with h₀|h₁
   · obtain⟨s,z,hk,hz,ho⟩:=aai.segment he hi hx hkj (aaZ he h₀.1) (aaZ he h₀.2)
     exact⟨s,z,hk,hz,Or.inl ho⟩
   obtain⟨s,z,hk,hz,ho⟩:=aaj.segment he hi hx hkj (aa0 he h₁.1) (aa0 he h₁.2)
   exact⟨s,z,hk,hz,Or.inr ho⟩
  exact ih hh
theorem skX(he:0<e)(hq:q≤u)(ht:t≤w)
  (h:f1C b u a w l e i x xs=true):
  Mixed b u a 0 l e q t (bdr u q i x xs t):=by
 obtain⟨s,z,hs,hz,hh⟩:=jYo he
  (Nat.div_le_div_right (Nat.mul_le_mul hq ht)) h
 have hr:0<6*radius u:=by unfold radius;split<;>decide
 have hx:q*t<6*radius u*(s+1):=by
  rw[Nat.mul_comm (6*radius u)]
  exact(Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_of_le hs)
 exact hh.imp (fun h=>⟨s,z,hx,hz,h⟩) (fun h=>⟨s,z,hx,hz,h⟩)
def jYp(b u a w l e z i x:ℕ)(xs:List Node):=
 decide (aaI u≤a4T b u∧b*a<2130706433∧a≤l∧l<18000000 ∧
  0<e∧w≤a∧w-u≤a-b∧bmw b u a w z) && f1C b u z w l e i x xs
theorem jYq(h:jYp b u a w l e z i x xs=true):
  Basics b u a w l e∧bmw b u a w z∧f1C b u z w l e i x xs=true:=by
 rw[jYp,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨hf,hb,hl,hh,he,ha,ht,hp⟩,hn⟩:=h
 exact⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hp,hn⟩
structure jYd(b u a w l e c:ℕ):Prop extends Basics b u a w l e where
 abd:∃z:ℕ,bmw b u a w z∧ ∃r:ℕ→ℕ,
  (∑t∈range (w+1),bev a w b u 3 t*r t)≤c ∧
   ∀t≤w,bmx b u z 0 l e t (r t)
theorem jYn(h:jYp b 6 a w l e z i x xs=true)
  (hs:fRG (beu.simple a w b 6 3) (2*w/3) 5 9 0 i x xs≤c):
  jYd b 6 a w l e c:=by
 obtain⟨ha,hp,hc⟩:=jYq h
 refine⟨ha,z,hp,bdr 5 9 i x xs,?_,?_⟩
 · rw[←h3u,beu.jYD ha.aaS ha.residual,
    fRH _ (by decide) (Nat.zero_le _),←range_eq_Ico] at hs
   simp_rw [beu.count_eq ha.aaS ha.residual]
   exact hs
 intro t ht
 have hk:3*t/4≤6*w/(6*radius 6):=by rw[show 6*radius 6=6 by decide];omega
 obtain⟨s,y,hs,hy,hO⟩:=jYo ha.positive hk hc
 rw[bdr,show 6*radius 5=12 by decide,show 9*t/12=3*t/4 by omega]
 exact⟨s,y,by omega,hy,hO⟩
end aaa.aap
end
end SixLinearRows
section BevelPlans
set_option maxRecDepth 38000
set_option maxHeartbeats 4800000
set_option linter.style.longLine false
namespace aaa.adH
open aap
def bhT(b u:ℕ):= ∃a w l d c,Card b u a w l d c∧bkc b u a w w w u u l d c
def bhU(b u:ℕ):= ∃a w z l d c,jX5 b u a w z l d c∧bkc b u a w z w 2 u l d c
def bhV(b u r:ℕ):= ∃a w z p l d c,aad b u a w z p r l d c∧bkc b u a w z p 2 r l d c
def bhW(b u:ℕ):= ∃a w l d c,jYd b u a w l d c∧bkc b u a w w w u u l d c
end aaa.adH
end BevelPlans
