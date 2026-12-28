import ProximityPrize.SubmissionBinaryLower.PriceFacts50
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
variable {G H a r w i L X Y Z W M R N:ℤ} {d f g:Spec}
def uAnv (d:Spec) (H M L X Y:ℤ):Prop:=
 (M<=H /\ d.near1*H<=Y) \/
 (M<=2*H /\ 2*H<=L /\ 0<=X /\ d.near2*H<=Y) \/
 (M<=3*H /\ 2*H<=L /\ H<=X /\ d.near3*H<=Y) \/
 (4*H<=L /\ 3*H<=X /\ d.near4*H<=Y)
private theorem uAZx (hh:0<=H)
 (hd:d.near1<=d.near2 /\ d.near2<=d.near3 /\ d.near3<=d.near4)
 (cost:uAnv d H M L X Y) (low:R<=M):
 (R<=H -> R<=H /\ d.near1*H<=Y) /\
 (H<R -> R<=2*H -> R<=2*H /\ 2*H<=L /\ 0<=X /\ d.near2*H<=Y) /\
 (2*H<R -> R<=3*H -> R<=3*H /\ 2*H<=L /\ H<=X /\ d.near3*H<=Y) /\
 (3*H<R -> 4*H<=L /\ 3*H<=X /\ d.near4*H<=Y):=by
 have h1:=mul_le_mul_of_nonneg_right hd.1 hh
 have h2:=mul_le_mul_of_nonneg_right hd.2.1 hh
 have h3:=mul_le_mul_of_nonneg_right hd.2.2 hh
 unfold uAnv at cost
 omega
theorem unO (hh:0<=H) (gh:G=H)
 (x:Near d G H a r w i L X Y) (y:Near f G H a r w i L X Z) (z:Near g G H a r w i L X W)
 (hd:d.near1<=d.near2 /\ d.near2<=d.near3 /\ d.near3<=d.near4)
 (hf:f.near1<=f.near2 /\ f.near2<=f.near3 /\ f.near3<=f.near4)
 (hg:g.near1<=g.near2 /\ g.near2<=g.near3 /\ g.near3<=g.near4):
 ∃ m:ℤ,(4*(a+2*G-w-r)≤m\/4*G-2*(r+i)≤m) /\
 m-H<=L /\ m-2*H<=X /\ (4*G-H<m -> 4*G<=L /\ 4*G<=m) /\
 (((m<=H/\d.near1*H<=Y) /\ (m<=H/\f.near1*H<=Z) /\ (m<=H/\g.near1*H<=W)) \/
 ((m<=2*H/\2*H<=L/\0<=X/\d.near2*H<=Y) /\ (m<=2*H/\2*H<=L/\0<=X/\f.near2*H<=Z) /\ (m<=2*H/\2*H<=L/\0<=X/\g.near2*H<=W)) \/
 ((m<=3*H/\2*H<=L/\H<=X/\d.near3*H<=Y) /\ (m<=3*H/\2*H<=L/\H<=X/\f.near3*H<=Z) /\ (m<=3*H/\2*H<=L/\H<=X/\g.near3*H<=W)) \/
 ((4*H<=L/\3*H<=X/\d.near4*H<=Y) /\ (4*H<=L/\3*H<=X/\f.near4*H<=Z) /\ (4*H<=L/\3*H<=X/\g.near4*H<=W))):=by
 obtain ⟨m,cm,lm,xm,qm,_,em⟩:=x
 obtain ⟨n,cn,ln,xn,qn,_,en⟩:=y
 obtain ⟨p,cp,lp,xp,qp,_,ep⟩:=z
 let u:=min m (min n p)
 have um:u<=m:=min_le_left _ _
 have un:u<=n:=(min_le_right _ _).trans (min_le_left _ _)
 have up:u<=p:=(min_le_right _ _).trans (min_le_right _ _)
 have t:=uAZx hh hd (em gh) um
 have v:=uAZx hh hf (en gh) un
 have w':=uAZx hh hg (ep gh) up
 refine ⟨u,?_,by omega,by omega,?_,?_⟩
 ·unfold u;clear * - cm cn cp;omega
 ·clear * - qm qn qp u;unfold u;omega
 rcases le_or_gt u H with a|b
 ·exact .inl ⟨t.1 a,v.1 a,w'.1 a⟩
 rcases le_or_gt u (2*H) with a|c
 ·exact .inr (.inl ⟨t.2.1 b a,v.2.1 b a,w'.2.1 b a⟩)
 rcases le_or_gt u (3*H) with a|d
 ·exact .inr (.inr (.inl ⟨t.2.2.1 c a,v.2.2.1 c a,w'.2.2.1 c a⟩))
 exact .inr (.inr (.inr ⟨t.2.2.2 d,v.2.2.2 d,w'.2.2.2 d⟩))
end ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option maxHeartbeats 2500000
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
variable {H t L X Y Z W:ℤ} {d f g:Spec}
private theorem uBAy (hh:0<H) (he:4*t=0*H) (p:Main d H t L X Y):(4*t=0*H/\0<= L /\ -H<= X/\d.main0*H<= Y):=by
 rcases p with a|a|a|a|a|a|a|a
 ·exact a
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·have:=a.1;omega
private theorem uBAz (hh:0<H) (he:4*t=1*H) (p:Main d H t L X Y):(4*t=1*H/\0<= X/\d.main1*H<= Y):=by
 rcases p with a|a|a|a|a|a|a|a
 ·have:=a.1;omega
 ·exact a
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·have:=a.1;omega
private theorem uBA0 (hh:0<H) (he:4*t=2*H) (p:Main d H t L X Y):(4*t=2*H/\0<= L/\d.main2*H<= Y):=by
 rcases p with a|a|a|a|a|a|a|a
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·exact a
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·have:=a.1;omega
private theorem uBA1 (hh:0<H) (he:4*t=3*H) (p:Main d H t L X Y):(4*t=3*H/\d.main3*H<= Y):=by
 rcases p with a|a|a|a|a|a|a|a
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·exact a
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·have:=a.1;omega
private theorem uBA2 (hh:0<H) (he:4*t=4*H) (p:Main d H t L X Y):(4*t=4*H/\0<= L /\ -H<= X/\d.main4*H<= Y):=by
 rcases p with a|a|a|a|a|a|a|a
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·exact a
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·have:=a.1;omega
private theorem uBA3 (hh:0<H) (he:4*t=5*H) (p:Main d H t L X Y):(4*t=5*H/\0<= X/\d.main5*H<= Y):=by
 rcases p with a|a|a|a|a|a|a|a
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·exact a
 ·have:=a.1;omega
 ·have:=a.1;omega
private theorem uBA4 (hh:0<H) (he:4*t=6*H) (p:Main d H t L X Y):(4*t=6*H/\0<= L/\d.main6*H<= Y/\d.skip=false):=by
 rcases p with a|a|a|a|a|a|a|a
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·exact a
 ·have:=a.1;omega
private theorem uBA5 (hh:0<H) (he:7*H<=4*t) (p:Main d H t L X Y):(7*H<=4*t/\d.main7*H<= Y):=by
 rcases p with a|a|a|a|a|a|a|a
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·exact a
theorem unV (hh:0<H) (x:Main d H t L X Y) (y:Main f H t L X Z) (z:Main g H t L X W):
 ((4*t=0*H/\0<= L /\ -H<= X/\d.main0*H<= Y) /\ (4*t=0*H/\0<= L /\ -H<= X/\f.main0*H<= Z) /\ (4*t=0*H/\0<= L /\ -H<= X/\g.main0*H<= W)) \/
 ((4*t=1*H/\0<= X/\d.main1*H<= Y) /\ (4*t=1*H/\0<= X/\f.main1*H<= Z) /\ (4*t=1*H/\0<= X/\g.main1*H<= W)) \/
 ((4*t=2*H/\0<= L/\d.main2*H<= Y) /\ (4*t=2*H/\0<= L/\f.main2*H<= Z) /\ (4*t=2*H/\0<= L/\g.main2*H<= W)) \/
 ((4*t=3*H/\d.main3*H<= Y) /\ (4*t=3*H/\f.main3*H<= Z) /\ (4*t=3*H/\g.main3*H<= W)) \/
 ((4*t=4*H/\0<= L /\ -H<= X/\d.main4*H<= Y) /\ (4*t=4*H/\0<= L /\ -H<= X/\f.main4*H<= Z) /\ (4*t=4*H/\0<= L /\ -H<= X/\g.main4*H<= W)) \/
 ((4*t=5*H/\0<= X/\d.main5*H<= Y) /\ (4*t=5*H/\0<= X/\f.main5*H<= Z) /\ (4*t=5*H/\0<= X/\g.main5*H<= W)) \/
 ((4*t=6*H/\0<= L/\d.main6*H<= Y/\d.skip=false) /\ (4*t=6*H/\0<= L/\f.main6*H<= Z/\f.skip=false) /\ (4*t=6*H/\0<= L/\g.main6*H<= W/\g.skip=false)) \/
 ((7*H<=4*t/\d.main7*H<= Y) /\ (7*H<=4*t/\f.main7*H<= Z) /\ (7*H<=4*t/\g.main7*H<= W)):=by
 rcases x with a|a|a|a|a|a|a|a
 ·exact .inl ⟨a,uBAy hh a.1 y,uBAy hh a.1 z⟩
 ·exact .inr (.inl ⟨a,uBAz hh a.1 y,uBAz hh a.1 z⟩)
 ·exact .inr (.inr (.inl ⟨a,uBA0 hh a.1 y,uBA0 hh a.1 z⟩))
 ·exact .inr (.inr (.inr (.inl ⟨a,uBA1 hh a.1 y,uBA1 hh a.1 z⟩)))
 ·exact .inr (.inr (.inr (.inr (.inl ⟨a,uBA2 hh a.1 y,uBA2 hh a.1 z⟩))))
 ·exact .inr (.inr (.inr (.inr (.inr (.inl ⟨a,uBA3 hh a.1 y,uBA3 hh a.1 z⟩)))))
 ·exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨a,uBA4 hh a.1 y,uBA4 hh a.1 z⟩))))))
 ·exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (⟨a,uBA5 hh a.1 y,uBA5 hh a.1 z⟩)))))))
end ProximityPrize.SubmissionBinaryLower.ube.ubf
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
variable {H t z L X Y:ℤ} {d:Spec}
theorem uo5 (hh:0<H) (he:t=0) (p:Zero d H t z L X Y):(t=0/\0<= L/\0<= X/\0<= Y) \/ (t=0/\0<= L/\0<= X/\H<= z/\d.zero*H<= Y):=by
 rcases p with a|a|a|a|a|a|a|a
 ·exact .inl a
 ·exact .inr (a)
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·have:=a.1;omega
theorem ukU (hh:0<H) (he:4*t=H) (p:Zero d H t z L X Y):(4*t=H/\d.one*H<= Y) \/ (4*t=H/\H<= z/\d.zero*H<= Y):=by
 rcases p with a|a|a|a|a|a|a|a
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·exact .inl a
 ·exact .inr (a)
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·have:=a.1;omega
theorem uih (hh:0<H) (he:4*t=2*H) (p:Zero d H t z L X Y):(2*H<=4*t/\d.low*H<= Y):=by
 rcases p with a|a|a|a|a|a|a|a
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·exact a
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·have:=a.1;omega
theorem uiS (hh:0<H) (he:3*H<=4*t) (p:Zero d H t z L X Y):(2*H<=4*t/\d.low*H<= Y):=by
 rcases p with a|a|a|a|a|a|a|a
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·exact a
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·have:=a.1;omega
theorem ums (hh:0<H) (he:4*t<= -H) (p:Zero d H t z L X Y):(4*t= -H /\ -H<= X/\d.minus*H<= Y) \/ (4*t= -H/\H<= z/\d.zero*H<= Y) \/ (4*t<= -2*H/\d.low*H+d.penalty*(4*t)<= Y):=by
 rcases p with a|a|a|a|a|a|a|a
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·exact .inl a
 ·exact .inr (.inl a)
 ·exact .inr (.inr (a))
end ProximityPrize.SubmissionBinaryLower.ube.ubf
