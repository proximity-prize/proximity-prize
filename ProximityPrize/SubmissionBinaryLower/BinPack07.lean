import ProximityPrize.SubmissionBinaryLower.BinPack05
import ProximityPrize.SubmissionBinaryLower.PriceFacts50
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 12000
section
namespace ProximityPrize.SubmissionBinaryLower.ucl
section
open BetaKernel.Table
set_option maxHeartbeats 2000000
structure RoofRows48 (x:ℕ→ℚ) (e:ℚ):Prop where
 low:0≤ e
 ldet:x 10+x 12+3*e+5≤2*x 1
 lphi:2*x 13+x 12+5*e+3≤2*x 1
 ldeg:2*x 13+1≤ x 8+x 9
 lbs:x 9+2*e+2≤ x 1
 fst:2*(x 17+x 14)+e≤2*x 16+x 1-4 ∨
  4*(x 17+x 14)+3*e≤4*x 16+2*(x 9+x 1-x 13)-x 12-7
 sh:x 11+e≤ x 13+x 1-4∨terminalSmall.umR x
 lk:x 10+5*e+5≤2*x 1
 lq:2*x 13+7*e+3≤2*x 1
theorem RoofRows48.cut {x:ℕ→ℚ} {e:ℚ} (h:RoofRows48 x e) (row:DegreeRows x):
  x 11-x 13-x 1+7/2-x 12/2+e≤0 ∨
   (terminalSmall.umR x∧terminalSmall.utU x ∧
    4*(x 17+x 14-x 16)-4*x 1+2*x 13+x 12+11+7*e≤0):=by
 have n:=row.p8
 unfold terminalSmall.uhN at n
 rcases h.sh with a|a
 ·left;linarith only[a,n]
 rcases row.polar with b|b
 ·left
  unfold terminalSmall.umR at a
  unfold terminalSmall.uAY9 at b
  linarith only[a,b,h.ldet,h.low]
 right
 refine ⟨a,b,?_⟩
 rcases h.fst with c|c
 ·linarith only[c,h.lphi]
 linarith only[c,h.lbs]
end
end ProximityPrize.SubmissionBinaryLower.ucl

section UnitG48Move
namespace ProximityPrize.SubmissionBinaryLower.ucl
open ube BetaKernel.Table
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
def Move48.tail51 (x:ℕ→ℚ) (z ee:ℚ):=0≤ee ∧
 1000000*x 1+2416768*x 4+1208279*x 5-1107703*x 6-74453*z+33295*ee<293453000000
structure Move48 (x:ℕ→ℚ) (z ee db dt du ix sl back:ℚ):Prop where
 core:Core48 x z
 tail:Move48.tail51 x z ee
 roof:RoofRows48 x ix
 dn:0≤ db
 tn:0≤ dt
 un:0≤ du
 sn:0≤ sl
 si:sl ≤ ix
 ht:z+4*dt≤x 8
 ha:x 8+4*ix+sl≤ x 1
 hb:x 9+2*ix+sl+2≤ x 1
 hm:x 10+4*ix+sl+5≤2*x 1
 bn:0≤ back
def Move48.uA25 (x:ℕ→ℚ) (dt j gain o d ix:ℚ):Prop :=
 100000000*x 1+136862000*x 4+130236400*x 5+242650000*j+150274000*dt+165600000*ix+84298*gain ≤
  30417500000000+120076100*x 6+3051000000*o+415500000*d
def Move48.uCSZ (x:ℕ→ℚ) (dt j gain o d ix:ℚ):Prop :=
 100000000*x 1+136862000*x 4+130236400*x 5+213850000*j+139074000*dt+149000000*ix+84298*gain ≤
  30417500000000+120076100*x 6+3051000000*o+415500000*d
end ProximityPrize.SubmissionBinaryLower.ucl
end UnitG48Move
end
section
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
variable {G H a r w i L X Y Z W M R N:ℤ} {d f g:Spec}

def uAnv (d:Spec) (H M L X Y:ℤ):Prop:=
 (M≤H ∧ d.near1*H≤Y) ∨
 (M≤2*H ∧ 2*H≤L ∧ 0≤X ∧ d.near2*H≤Y) ∨
 (M≤3*H ∧ 2*H≤L ∧ H≤X ∧ d.near3*H≤Y) ∨
 (4*H≤L ∧ 3*H≤X ∧ d.near4*H≤Y)

private theorem uAZx (hh:0≤H)
 (hd:d.near1≤d.near2 ∧ d.near2≤d.near3 ∧ d.near3≤d.near4)
 (cost:uAnv d H M L X Y) (low:R≤M):
 (R≤H → R≤H ∧ d.near1*H≤Y) ∧
 (H<R → R≤2*H → R≤2*H ∧ 2*H≤L ∧ 0≤X ∧ d.near2*H≤Y) ∧
 (2*H<R → R≤3*H → R≤3*H ∧ 2*H≤L ∧ H≤X ∧ d.near3*H≤Y) ∧
 (3*H<R → 4*H≤L ∧ 3*H≤X ∧ d.near4*H≤Y):=by
 have h1:=mul_le_mul_of_nonneg_right hd.1 hh
 have h2:=mul_le_mul_of_nonneg_right hd.2.1 hh
 have h3:=mul_le_mul_of_nonneg_right hd.2.2 hh
 unfold uAnv at cost
 omega

theorem unO (hh:0≤H) (gh:G=H)
 (x:Near d G H a r w i L X Y) (y:Near f G H a r w i L X Z) (z:Near g G H a r w i L X W)
 (hd:d.near1≤d.near2 ∧ d.near2≤d.near3 ∧ d.near3≤d.near4)
 (hf:f.near1≤f.near2 ∧ f.near2≤f.near3 ∧ f.near3≤f.near4)
 (hg:g.near1≤g.near2 ∧ g.near2≤g.near3 ∧ g.near3≤g.near4):
 ∃ m:ℤ,(4*(a+2*G-w-r)≤m∨4*G-2*(r+i)≤m) ∧
 m-H≤L ∧ m-2*H≤X ∧ (4*G-H<m → 4*G≤L ∧ 4*G≤m) ∧
 (((m≤H∧d.near1*H≤Y) ∧ (m≤H∧f.near1*H≤Z) ∧ (m≤H∧g.near1*H≤W)) ∨
 ((m≤2*H∧2*H≤L∧0≤X∧d.near2*H≤Y) ∧ (m≤2*H∧2*H≤L∧0≤X∧f.near2*H≤Z) ∧ (m≤2*H∧2*H≤L∧0≤X∧g.near2*H≤W)) ∨
 ((m≤3*H∧2*H≤L∧H≤X∧d.near3*H≤Y) ∧ (m≤3*H∧2*H≤L∧H≤X∧f.near3*H≤Z) ∧ (m≤3*H∧2*H≤L∧H≤X∧g.near3*H≤W)) ∨
 ((4*H≤L∧3*H≤X∧d.near4*H≤Y) ∧ (4*H≤L∧3*H≤X∧f.near4*H≤Z) ∧ (4*H≤L∧3*H≤X∧g.near4*H≤W))):=by
 obtain ⟨m,cm,lm,xm,qm,_,em⟩:=x
 obtain ⟨n,cn,ln,xn,qn,_,en⟩:=y
 obtain ⟨p,cp,lp,xp,qp,_,ep⟩:=z
 let u:=min m (min n p)
 have um:u≤m:=min_le_left _ _
 have un:u≤n:=(min_le_right _ _).trans (min_le_left _ _)
 have up:u≤p:=(min_le_right _ _).trans (min_le_right _ _)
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
private theorem uBAy (hh:0<H) (he:4*t=0*H) (p:Main d H t L X Y):(4*t=0*H∧0≤ L ∧ -H≤ X∧d.main0*H≤ Y):=by
 rcases p with a|a|a|a|a|a|a|a
 ·exact a
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·have:=a.1;omega
private theorem uBAz (hh:0<H) (he:4*t=1*H) (p:Main d H t L X Y):(4*t=1*H∧0≤ X∧d.main1*H≤ Y):=by
 rcases p with a|a|a|a|a|a|a|a
 ·have:=a.1;omega
 ·exact a
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·have:=a.1;omega
private theorem uBA0 (hh:0<H) (he:4*t=2*H) (p:Main d H t L X Y):(4*t=2*H∧0≤ L∧d.main2*H≤ Y):=by
 rcases p with a|a|a|a|a|a|a|a
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·exact a
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·have:=a.1;omega
private theorem uBA1 (hh:0<H) (he:4*t=3*H) (p:Main d H t L X Y):(4*t=3*H∧d.main3*H≤ Y):=by
 rcases p with a|a|a|a|a|a|a|a
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·exact a
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·have:=a.1;omega
private theorem uBA2 (hh:0<H) (he:4*t=4*H) (p:Main d H t L X Y):(4*t=4*H∧0≤ L ∧ -H≤ X∧d.main4*H≤ Y):=by
 rcases p with a|a|a|a|a|a|a|a
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·exact a
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·have:=a.1;omega
private theorem uBA3 (hh:0<H) (he:4*t=5*H) (p:Main d H t L X Y):(4*t=5*H∧0≤ X∧d.main5*H≤ Y):=by
 rcases p with a|a|a|a|a|a|a|a
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·exact a
 ·have:=a.1;omega
 ·have:=a.1;omega
private theorem uBA4 (hh:0<H) (he:4*t=6*H) (p:Main d H t L X Y):(4*t=6*H∧0≤ L∧d.main6*H≤ Y∧d.skip=false):=by
 rcases p with a|a|a|a|a|a|a|a
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·exact a
 ·have:=a.1;omega
private theorem uBA5 (hh:0<H) (he:7*H≤4*t) (p:Main d H t L X Y):(7*H≤4*t∧d.main7*H≤ Y):=by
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
 ((4*t=0*H∧0≤ L ∧ -H≤ X∧d.main0*H≤ Y) ∧ (4*t=0*H∧0≤ L ∧ -H≤ X∧f.main0*H≤ Z) ∧ (4*t=0*H∧0≤ L ∧ -H≤ X∧g.main0*H≤ W)) ∨
 ((4*t=1*H∧0≤ X∧d.main1*H≤ Y) ∧ (4*t=1*H∧0≤ X∧f.main1*H≤ Z) ∧ (4*t=1*H∧0≤ X∧g.main1*H≤ W)) ∨
 ((4*t=2*H∧0≤ L∧d.main2*H≤ Y) ∧ (4*t=2*H∧0≤ L∧f.main2*H≤ Z) ∧ (4*t=2*H∧0≤ L∧g.main2*H≤ W)) ∨
 ((4*t=3*H∧d.main3*H≤ Y) ∧ (4*t=3*H∧f.main3*H≤ Z) ∧ (4*t=3*H∧g.main3*H≤ W)) ∨
 ((4*t=4*H∧0≤ L ∧ -H≤ X∧d.main4*H≤ Y) ∧ (4*t=4*H∧0≤ L ∧ -H≤ X∧f.main4*H≤ Z) ∧ (4*t=4*H∧0≤ L ∧ -H≤ X∧g.main4*H≤ W)) ∨
 ((4*t=5*H∧0≤ X∧d.main5*H≤ Y) ∧ (4*t=5*H∧0≤ X∧f.main5*H≤ Z) ∧ (4*t=5*H∧0≤ X∧g.main5*H≤ W)) ∨
 ((4*t=6*H∧0≤ L∧d.main6*H≤ Y∧d.skip=false) ∧ (4*t=6*H∧0≤ L∧f.main6*H≤ Z∧f.skip=false) ∧ (4*t=6*H∧0≤ L∧g.main6*H≤ W∧g.skip=false)) ∨
 ((7*H≤4*t∧d.main7*H≤ Y) ∧ (7*H≤4*t∧f.main7*H≤ Z) ∧ (7*H≤4*t∧g.main7*H≤ W)):=by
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
theorem uo5 (hh:0<H) (he:t=0) (p:Zero d H t z L X Y):(t=0∧0≤ L∧0≤ X∧0≤ Y) ∨ (t=0∧0≤ L∧0≤ X∧H≤ z∧d.zero*H≤ Y):=by
 rcases p with a|a|a|a|a|a|a|a
 ·exact .inl a
 ·exact .inr (a)
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·have:=a.1;omega
theorem ukU (hh:0<H) (he:4*t=H) (p:Zero d H t z L X Y):(4*t=H∧d.one*H≤ Y) ∨ (4*t=H∧H≤ z∧d.zero*H≤ Y):=by
 rcases p with a|a|a|a|a|a|a|a
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·exact .inl a
 ·exact .inr (a)
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·have:=a.1;omega
theorem uih (hh:0<H) (he:4*t=2*H) (p:Zero d H t z L X Y):(2*H≤4*t∧d.low*H≤ Y):=by
 rcases p with a|a|a|a|a|a|a|a
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·exact a
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·have:=a.1;omega
theorem uiS (hh:0<H) (he:3*H≤4*t) (p:Zero d H t z L X Y):(2*H≤4*t∧d.low*H≤ Y):=by
 rcases p with a|a|a|a|a|a|a|a
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·exact a
 ·have:=a.1;omega
 ·have:=a.1;omega
 ·have:=a.1;omega
theorem ums (hh:0<H) (he:4*t≤ -H) (p:Zero d H t z L X Y):(4*t= -H ∧ -H≤ X∧d.minus*H≤ Y) ∨ (4*t= -H∧H≤ z∧d.zero*H≤ Y) ∨ (4*t≤ -2*H∧d.low*H+d.penalty*(4*t)≤ Y):=by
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
end
section
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
def uBRK (x:ℕ→ℚ) (db dp:ℚ) : Prop :=
 32≤yDegree x ∧
 6*db+5*dp≤1*(x 10/2)+4*uDegree x-3*yDegree x-3*qDegree x+6*(x 4+x 5)-6*x 6+2*(-4)+2*((x 18-x 19)/2+yDegree x/4)+1*((6*(x 18-x 19)+yDegree x)/8)
def uBRL (x:ℕ→ℚ) (db dp:ℚ) : Prop :=
 64≤yDegree x ∧ yDegree x≤18560 ∧
 17*db+15*dp≤2*(x 10/2)+13*uDegree x-9*yDegree x-9*qDegree x+18*(x 4+x 5)-20*x 6+6*(-8)+4*((17408+yDegree x)/3)+5*((x 18-x 19)/2+yDegree x/4)+1*((6*(x 18-x 19)+yDegree x)/8) ∧
 67*db+59*dp≤8*(x 10/2)+51*uDegree x-54*yDegree x-36*qDegree x+75*(x 4+x 5)-71*x 6+24*(-8)+70*((17408+(yDegree x))/3)+18*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8) ∧
 4518*db+4000*dp≤518*(x 10/2)+3482*uDegree x-4000*yDegree x-2329*qDegree x+4000*(x 4+x 5)-4000*x 6+1553*(-8)+1165*((x 18-x 19)/2+yDegree x/4)+259*((6*(x 18-x 19)+yDegree x)/8) ∧
 245*db+215*dp≤30*(x 10/2)+185*uDegree x-194*yDegree x-132*qDegree x+270*(x 4+x 5)-259*x 6+88*(-8)+250*((17408+(yDegree x))/3)+66*((x 18-x 19)/2+yDegree x/4)+15*((6*(x 18-x 19)+yDegree x)/8) ∧
 154*db+136*dp≤18*(x 10/2)+118*uDegree x-135*yDegree x-79*qDegree x+270*(x 4+x 5)-270*x 6+53*(-8)+39*((x 18-x 19)/2+yDegree x/4)+9*((6*(x 18-x 19)+yDegree x)/8)
def uBRS (x:ℕ→ℚ) (db dp:ℚ) : Prop :=
 18624≤yDegree x ∧
 35*db+31*dp≤4*(x 10/2)+27*uDegree x-31*yDegree x-18*qDegree x+37*(x 4+x 5)-41*x 6+12*(-8)+9*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8) ∧
 4518*db+4000*dp≤518*(x 10/2)+3482*uDegree x-4000*yDegree x-2329*qDegree x+4000*(x 4+x 5)-4000*x 6+1553*(-8)+1165*((x 18-x 19)/2+yDegree x/4)+259*((6*(x 18-x 19)+yDegree x)/8) ∧
 154*db+136*dp≤18*(x 10/2)+118*uDegree x-135*yDegree x-79*qDegree x+270*(x 4+x 5)-270*x 6+53*(-8)+39*((x 18-x 19)/2+yDegree x/4)+9*((6*(x 18-x 19)+yDegree x)/8)
def uBRT (x:ℕ→ℚ) (db dp:ℚ) : Prop :=
 128≤yDegree x ∧ yDegree x≤2560 ∧
 17*db+15*dp≤2*(x 10/2)+13*uDegree x+3*yDegree x-9*qDegree x+18*(x 4+x 5)-19*x 6+6*(-16)+5*((x 18-x 19)/2+yDegree x/4)+1*((6*(x 18-x 19)+yDegree x)/8) ∧
 6697*db+5899*dp≤798*(x 10/2)+5101*uDegree x-5899*yDegree x-3591*qDegree x+6665*(x 4+x 5)-7143*x 6+2394*(-16)+11000*((yDegree x))+1796*((x 18-x 19)/2+yDegree x/4)+399*((6*(x 18-x 19)+yDegree x)/8) ∧
 8559*db+7520*dp≤1039*(x 10/2)+6481*uDegree x-7519*yDegree x-4577*qDegree x+1039*(x 4+x 5)-9560*x 6+3052*(-16)+14000*((yDegree x))+2288*((x 18-x 19)/2+yDegree x/4)+520*((6*(x 18-x 19)+yDegree x)/8)
def uBRU (x:ℕ→ℚ) (db dp:ℚ) : Prop :=
 2560≤yDegree x ∧ yDegree x≤9344 ∧
 17*db+15*dp≤2*(x 10/2)+13*uDegree x-15*yDegree x-9*qDegree x+18*(x 4+x 5)-19*x 6+6*(-16)+18*(11*yDegree x/20)+5*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8) ∧
 41*db+36*dp≤5*(x 10/2)+31*uDegree x-36*yDegree x-21*qDegree x+19*(x 4+x 5)-50*x 6+14*(-16)+1*(11*(yDegree x)/20)+11*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8) ∧
 6697*db+5899*dp≤798*(x 10/2)+5101*uDegree x-5899*yDegree x-3591*qDegree x+6665*(x 4+x 5)-7143*x 6+2394*(-16)+11000*(11*(yDegree x)/20)+1796*((x 18-x 19)/2+yDegree x/4)+399*((6*(x 18-x 19)+yDegree x)/8) ∧
 8559*db+7520*dp≤1039*(x 10/2)+6481*uDegree x-7519*yDegree x-4577*qDegree x+1039*(x 4+x 5)-9560*x 6+3052*(-16)+14000*(11*(yDegree x)/20)+2288*((x 18-x 19)/2+yDegree x/4)+520*((6*(x 18-x 19)+yDegree x)/8)
def uBRV (x:ℕ→ℚ) (db dp:ℚ) : Prop :=
 9472≤yDegree x ∧ yDegree x≤11904 ∧
 17*db+15*dp≤2*(x 10/2)+13*uDegree x-15*yDegree x-9*qDegree x+17*(x 4+x 5)-19*x 6+6*(-16)+18*(13*yDegree x/25)+5*((x 18-x 19)/2+yDegree x/4)+1*((6*(x 18-x 19)+yDegree x)/8) ∧
 41*db+36*dp≤5*(x 10/2)+31*uDegree x-36*yDegree x-21*qDegree x+19*(x 4+x 5)-50*x 6+14*(-16)+1*(13*(yDegree x)/25)+11*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8) ∧
 6697*db+5899*dp≤798*(x 10/2)+5101*uDegree x-5899*yDegree x-3591*qDegree x+6665*(x 4+x 5)-7143*x 6+2394*(-16)+11000*(13*(yDegree x)/25)+1796*((x 18-x 19)/2+yDegree x/4)+399*((6*(x 18-x 19)+yDegree x)/8) ∧
 8559*db+7520*dp≤1039*(x 10/2)+6481*uDegree x-7519*yDegree x-4577*qDegree x+1039*(x 4+x 5)-9560*x 6+3052*(-16)+14000*(13*(yDegree x)/25)+2288*((x 18-x 19)/2+yDegree x/4)+520*((6*(x 18-x 19)+yDegree x)/8)
def uBRW (x:ℕ→ℚ) (db dp:ℚ) : Prop :=
 12032≤yDegree x ∧ yDegree x≤14208 ∧
 17*db+15*dp≤2*(x 10/2)+13*uDegree x-15*yDegree x-9*qDegree x+18*(x 4+x 5)-19*x 6+6*(-16)+18*((13056+128*yDegree x)/255)+5*((x 18-x 19)/2+yDegree x/4)+1*((6*(x 18-x 19)+yDegree x)/8) ∧
 41*db+36*dp≤5*(x 10/2)+31*uDegree x-36*yDegree x-21*qDegree x+19*(x 4+x 5)-50*x 6+14*(-16)+1*((13056+128*(yDegree x))/255)+11*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8) ∧
 6697*db+5899*dp≤798*(x 10/2)+5101*uDegree x-5899*yDegree x-3591*qDegree x+6665*(x 4+x 5)-7143*x 6+2394*(-16)+11000*((13056+128*(yDegree x))/255)+1796*((x 18-x 19)/2+yDegree x/4)+399*((6*(x 18-x 19)+yDegree x)/8) ∧
 17598*db+15576*dp≤2022*(x 10/2)+13554*uDegree x-15576*yDegree x-9097*qDegree x+20000*(x 4+x 5)-18899*x 6+6065*(-16)+4549*((x 18-x 19)/2+yDegree x/4)+1011*((6*(x 18-x 19)+yDegree x)/8) ∧
 8559*db+7520*dp≤1039*(x 10/2)+6481*uDegree x-7519*yDegree x-4577*qDegree x+1039*(x 4+x 5)-9560*x 6+3052*(-16)+14000*((13056+128*(yDegree x))/255)+2288*((x 18-x 19)/2+yDegree x/4)+520*((6*(x 18-x 19)+yDegree x)/8)
def uBRX (x:ℕ→ℚ) (db dp:ℚ) : Prop :=
 14336≤yDegree x ∧
 41*db+36*dp≤5*(x 10/2)+31*uDegree x-36*yDegree x-21*qDegree x+19*(x 4+x 5)-50*x 6+14*(-16)+1*((yDegree x))+11*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8) ∧
 17598*db+15576*dp≤2022*(x 10/2)+13554*uDegree x-15576*yDegree x-9097*qDegree x+20000*(x 4+x 5)-18899*x 6+6065*(-16)+4549*((x 18-x 19)/2+yDegree x/4)+1011*((6*(x 18-x 19)+yDegree x)/8)
def uBRY (x:ℕ→ℚ) (db dp:ℚ) : Prop :=
 256≤yDegree x ∧ yDegree x≤8192 ∧
 166*db+146*dp≤20*(x 10/2)+126*uDegree x-137*yDegree x-87*qDegree x+175*(x 4+x 5)-184*x 6+58*(-32)+147*((400+2*yDegree x)/5)+44*((x 18-x 19)/2+yDegree x/4)+24*((6*(x 18-x 19)+yDegree x)/8) ∧
 7490*db+6612*dp≤878*(x 10/2)+5734*uDegree x-6612*yDegree x-3949*qDegree x+6101*(x 4+x 5)-8000*x 6+2633*(-32)+8000*((400+2*(yDegree x))/5)+1975*((x 18-x 19)/2+yDegree x/4)+439*((6*(x 18-x 19)+yDegree x)/8) ∧
 169913*db+150001*dp≤19912*(x 10/2)+130089*uDegree x-150000*yDegree x-89602*qDegree x+73500*(x 4+x 5)-300000*x 6+59735*(-32)+300000*((400+2*(yDegree x))/5)+44801*((x 18-x 19)/2+yDegree x/4)+9956*((6*(x 18-x 19)+yDegree x)/8) ∧
 86*db+76*dp≤10*(x 10/2)+66*uDegree x-75*yDegree x-44*qDegree x+96*(x 4+x 5)-150*x 6+30*(-32)+22*((x 18-x 19)/2+yDegree x/4)+5*((6*(x 18-x 19)+yDegree x)/8) ∧
 6495*db+5743*dp≤752*(x 10/2)+4991*uDegree x-5743*yDegree x-3384*qDegree x+5239*(x 4+x 5)-7000*x 6+2256*(-32)+1692*((x 18-x 19)/2+yDegree x/4)+376*((6*(x 18-x 19)+yDegree x)/8)
def uBRZ (x:ℕ→ℚ) (db dp:ℚ) : Prop :=
 8448≤yDegree x ∧
 58*db+51*dp≤7*(x 10/2)+44*uDegree x-51*yDegree x-30*qDegree x+58*(x 4+x 5)-64*x 6+20*(-32)+15*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8) ∧
 169913*db+150001*dp≤19912*(x 10/2)+130089*uDegree x-150000*yDegree x-89602*qDegree x+73500*(x 4+x 5)-300000*x 6+59735*(-32)+300000*((yDegree x))+44801*((x 18-x 19)/2+yDegree x/4)+9956*((6*(x 18-x 19)+yDegree x)/8) ∧
 705*db+623*dp≤82*(x 10/2)+541*uDegree x-623*yDegree x-367*qDegree x+800*(x 4+x 5)-754*x 6+245*(-32)+183*((x 18-x 19)/2+yDegree x/4)+41*((6*(x 18-x 19)+yDegree x)/8) ∧
 86*db+76*dp≤10*(x 10/2)+66*uDegree x-75*yDegree x-44*qDegree x+96*(x 4+x 5)-150*x 6+30*(-32)+22*((x 18-x 19)/2+yDegree x/4)+5*((6*(x 18-x 19)+yDegree x)/8) ∧
 6495*db+5743*dp≤752*(x 10/2)+4991*uDegree x-5743*yDegree x-3384*qDegree x+5239*(x 4+x 5)-7000*x 6+2256*(-32)+1692*((x 18-x 19)/2+yDegree x/4)+376*((6*(x 18-x 19)+yDegree x)/8)
def uBRM (x:ℕ→ℚ) (db dp:ℚ) : Prop :=
 512≤yDegree x ∧ yDegree x≤3584 ∧
 154*db+136*dp≤18*(x 10/2)+118*uDegree x-136*yDegree x-81*qDegree x+155*(x 4+x 5)-175*x 6+54*(-64)+133*((yDegree x)/3)+68*((x 18-x 19)/2+yDegree x/4)+9*((6*(x 18-x 19)+yDegree x)/8) ∧
 85*db+75*dp≤10*(x 10/2)+65*uDegree x-75*yDegree x-44*qDegree x+96*(x 4+x 5)-150*x 6+30*(-64)+140*((yDegree x)/3)+22*((x 18-x 19)/2+yDegree x/4)+5*((6*(x 18-x 19)+yDegree x)/8) ∧
 44078*db+38916*dp≤5162*(x 10/2)+33754*uDegree x-38916*yDegree x-23229*qDegree x+50000*(x 4+x 5)-47115*x 6+15486*(-64)+41953*((yDegree x)/3)+11615*((x 18-x 19)/2+yDegree x/4)+2581*((6*(x 18-x 19)+yDegree x)/8)
def uBRN (x:ℕ→ℚ) (db dp:ℚ) : Prop :=
 4096≤yDegree x ∧
 86*db+76*dp≤10*(x 10/2)+66*uDegree x-76*yDegree x-45*qDegree x+79*(x 4+x 5)-104*x 6+30*(-64)+23*((x 18-x 19)/2+yDegree x/4)+5*((6*(x 18-x 19)+yDegree x)/8) ∧
 880943*db+778320*dp≤102623*(x 10/2)+675697*uDegree x-778316*yDegree x-461795*qDegree x+1000000*(x 4+x 5)-942298*x 6+307865*(-64)+230898*((x 18-x 19)/2+yDegree x/4)+51311*((6*(x 18-x 19)+yDegree x)/8)
def uBRO (x:ℕ→ℚ) (db dp:ℚ) : Prop :=
 1024≤yDegree x ∧ yDegree x≤3072 ∧
 137*db+121*dp≤16*(x 10/2)+105*uDegree x-121*yDegree x-72*qDegree x+147*(x 4+x 5)-165*x 6+48*(-128)+172*(yDegree x/8)+36*((x 18-x 19)/2+yDegree x/4)+8*((6*(x 18-x 19)+yDegree x)/8) ∧
 93579*db+82645*dp≤10934*(x 10/2)+71711*uDegree x-82645*yDegree x-49074*qDegree x+10934*(x 4+x 5)-100000*x 6+32716*(-128)+10934*((yDegree x)/8-127)+24537*((x 18-x 19)/2+yDegree x/4)+5467*((6*(x 18-x 19)+yDegree x)/8) ∧
 88192*db+77882*dp≤10310*(x 10/2)+67572*uDegree x-77881*yDegree x-46395*qDegree x+100000*(x 4+x 5)-94498*x 6+30930*(-128)+100000*((yDegree x)/8-127)+23198*((x 18-x 19)/2+yDegree x/4)+5155*((6*(x 18-x 19)+yDegree x)/8) ∧
 7925*db+7001*dp≤924*(x 10/2)+6077*uDegree x-7000*yDegree x-4155*qDegree x+1847*(x 4+x 5)-14000*x 6+2770*(-128)+2078*((x 18-x 19)/2+yDegree x/4)+462*((6*(x 18-x 19)+yDegree x)/8)
def uBRP (x:ℕ→ℚ) (db dp:ℚ) : Prop :=
 4096≤yDegree x ∧
 86*db+76*dp≤10*(x 10/2)+66*uDegree x-76*yDegree x-45*qDegree x+91*(x 4+x 5)-100*x 6+30*(-128)+31*((x 18-x 19)/2+yDegree x/4)+5*((6*(x 18-x 19)+yDegree x)/8) ∧
 93579*db+82645*dp≤10934*(x 10/2)+71711*uDegree x-82645*yDegree x-49074*qDegree x+10934*(x 4+x 5)-100000*x 6+32716*(-128)+10934*((yDegree x))+24537*((x 18-x 19)/2+yDegree x/4)+5467*((6*(x 18-x 19)+yDegree x)/8) ∧
 7925*db+7001*dp≤924*(x 10/2)+6077*uDegree x-7000*yDegree x-4155*qDegree x+1847*(x 4+x 5)-14000*x 6+2770*(-128)+2078*((x 18-x 19)/2+yDegree x/4)+462*((6*(x 18-x 19)+yDegree x)/8)
def uBRQ (x:ℕ→ℚ) (db dp:ℚ) : Prop :=
 2048≤yDegree x ∧ yDegree x≤2048 ∧
 109*db+96*dp≤13*(x 10/2)+83*uDegree x-96*yDegree x-57*qDegree x+13*(x 4+x 5)-132*x 6+38*(-256)+23*(1)+34*((x 18-x 19)/2+yDegree x/4)+7*((6*(x 18-x 19)+yDegree x)/8) ∧
 1213*db+1071*dp≤142*(x 10/2)+929*uDegree x-1071*yDegree x-637*qDegree x+1376*(x 4+x 5)-1296*x 6+425*(-256)+2000*(1)+319*((x 18-x 19)/2+yDegree x/4)+71*((6*(x 18-x 19)+yDegree x)/8)
def uBRR (x:ℕ→ℚ) (db dp:ℚ) : Prop :=
 4096≤yDegree x ∧
 86*db+76*dp≤10*(x 10/2)+66*uDegree x-76*yDegree x-45*qDegree x+93*(x 4+x 5)-100*x 6+30*(-256)+28*((x 18-x 19)/2+yDegree x/4)+5*((6*(x 18-x 19)+yDegree x)/8) ∧
 280652*db+247934*dp≤32718*(x 10/2)+215216*uDegree x-247934*yDegree x-147038*qDegree x+32718*(x 4+x 5)-300000*x 6+98026*(-256)+73519*((x 18-x 19)/2+yDegree x/4)+16359*((6*(x 18-x 19)+yDegree x)/8) ∧
 6502*db+5744*dp≤758*(x 10/2)+4986*uDegree x-5744*yDegree x-3410*qDegree x+5183*(x 4+x 5)-7000*x 6+2274*(-256)+1705*((x 18-x 19)/2+yDegree x/4)+379*((6*(x 18-x 19)+yDegree x)/8) ∧
 47*db+41*dp≤6*(x 10/2)+35*uDegree x-40*yDegree x-24*qDegree x+52*(x 4+x 5)-80*x 6+16*(-256)+12*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8)
def up6 (x:ℕ→ℚ) (db dp fund:ℚ) : Prop :=
 (107*db+87*dp≤20*(x 10/2)+67*uDegree x-87*yDegree x-53*qDegree x+103*(x 4+x 5)-103*x 6+36*(-4)+51*(((x 15-2*x 19)))+26*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8) ∧ uBRK x db dp) ∨
 ((6*db+5*dp≤(x 10/2)+4*uDegree x-3*qDegree x+4*(x 4+x 5)-7*x 6-16*(1)+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8) ∧ 6*db+5*dp≤(x 10/2)+4*uDegree x-yDegree x-3*qDegree x+4*(x 4+x 5)-8*x 6-16*(1)+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8) ∧ 6*db+5*dp≤(x 10/2)+4*uDegree x-yDegree x-3*qDegree x+4*(x 4+x 5)-7*x 6-16*(1)+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8)) ∧ uBRL x db dp) ∨
 ((6*db+5*dp≤(x 10/2)+4*uDegree x-yDegree x-3*qDegree x+4*(x 4+x 5)-7*x 6-16*(1)+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8) ∧ 6*db+5*dp≤(x 10/2)+4*uDegree x-4*yDegree x-3*qDegree x+4*(x 4+x 5)-8*x 6-16*(1)+3*yDegree x+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8) ∧ 30*db+30*dp≤30*uDegree x-18*yDegree x-18*qDegree x+12*(x 4+x 5)-38*x 6-96*(1)+9*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8)+fund) ∧ uBRS x db dp) ∨
 uBRT x db dp ∨
 ((6*db+5*dp≤(x 10/2)+4*uDegree x-3*qDegree x+(x 4+x 5)-9*x 6-32*(1)+2*(11*yDegree x/20)+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8) ∧ 39*db+39*dp≤39*uDegree x-38*yDegree x-24*qDegree x-44*x 6-256*(1)+75*(11*yDegree x/20)+12*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+4*fund) ∧ uBRU x db dp) ∨
 ((39*db+39*dp≤39*uDegree x-36*yDegree x-24*qDegree x-47*x 6-256*(1)+73*(13*yDegree x/25)+12*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+fund) ∧ (22*db+19*dp≤3*(x 10/2)+16*uDegree x-19*yDegree x-11*qDegree x+25*(x 4+x 5)-38*x 6+8*(-16)+7*(13*(x 15-2*x 19)/25)+5*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8) ∧ 45*db+45*dp≤45*uDegree x-45*yDegree x-27*qDegree x+39*(x 4+x 5)-55*x 6+18*(-16)+38*(13*(x 15-2*x 19)/25)+14*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+1*fund ∧ uBRV x db dp)) ∨
 ((50*db+50*dp≤50*uDegree x-50*yDegree x-30*qDegree x+17*(x 4+x 5)-61*x 6-320*(1)+40*((13056+128*yDegree x)/255)+15*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+fund) ∧ (22*db+19*dp≤3*(x 10/2)+16*uDegree x-19*yDegree x-11*qDegree x+25*(x 4+x 5)-38*x 6+8*(-16)+7*((13056+128*(x 15-2*x 19))/255)+5*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8) ∧ 45*db+45*dp≤45*uDegree x-45*yDegree x-27*qDegree x+39*(x 4+x 5)-55*x 6+18*(-16)+38*((13056+128*(x 15-2*x 19))/255)+14*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+1*fund ∧ (uBRW x db dp ∧ 25*db+25*dp≤25*uDegree x-25*yDegree x-15*qDegree x+23*(x 4+x 5)-30*x 6+10*(-16)+21*((13056+128*yDegree x)/255)+8*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+1*fund))) ∨
 ((107*db+107*dp≤107*uDegree x-107*yDegree x-63*qDegree x+66*(x 4+x 5)-129*x 6-672*(1)+32*((x 18-x 19)/2+yDegree x/4)+8*((6*(x 18-x 19)+yDegree x)/8)+2*fund) ∧ (22*db+19*dp≤3*(x 10/2)+16*uDegree x-19*yDegree x-11*qDegree x+25*(x 4+x 5)-38*x 6+8*(-16)+7*(((x 15-2*x 19)))+5*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8) ∧ (uBRX x db dp ∧ 56*db+56*dp≤56*uDegree x-56*yDegree x-33*qDegree x+51*(x 4+x 5)-68*x 6+22*(-16)+17*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+2*fund))) ∨
 ((56*db+55*dp≤(x 10/2)+54*uDegree x-51*yDegree x-33*qDegree x+44*(x 4+x 5)-67*x 6-704*(1)+47*((400+2*yDegree x)/5)+17*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+fund) ∧ (55*db+55*dp≤55*uDegree x-55*yDegree x-33*qDegree x+55*(x 4+x 5)-55*x 6+22*(-32)+55*((400+2*(x 15-2*x 19))/5)+17*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+1*fund ∧ 519*db+519*dp≤519*uDegree x-518*yDegree x-308*qDegree x+630*(x 4+x 5)-630*x 6+206*(-32)+154*((x 18-x 19)/2+yDegree x/4)+36*((6*(x 18-x 19)+yDegree x)/8)+9*fund ∧ (uBRY x db dp ∧ 25*db+25*dp≤25*uDegree x-25*yDegree x-15*qDegree x+23*(x 4+x 5)-30*x 6+10*(-32)+21*((400+2*yDegree x)/5)+8*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+1*fund))) ∨
 (519*db+519*dp≤519*uDegree x-518*yDegree x-308*qDegree x+630*(x 4+x 5)-630*x 6+206*(-32)+154*((x 18-x 19)/2+yDegree x/4)+36*((6*(x 18-x 19)+yDegree x)/8)+9*fund ∧ (uBRZ x db dp ∧ 125*db+125*dp≤125*uDegree x-125*yDegree x-74*qDegree x+114*(x 4+x 5)-152*x 6+50*(-32)+37*((x 18-x 19)/2+yDegree x/4)+8*((6*(x 18-x 19)+yDegree x)/8)+3*fund)) ∨
 ((51*db+50*dp≤(x 10/2)+49*uDegree x-43*yDegree x-30*qDegree x+40*(x 4+x 5)-61*x 6-1280*(1)+26*(yDegree x/3)+15*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8)+fund ∧ 6140*db+5424*dp≤716*(x 10/2)+4708*uDegree x-4708*yDegree x-3222*qDegree x+716*(x 4+x 5)-4708*x 6-137472*(1)+4708*(yDegree x/3)+1611*((x 18-x 19)/2+yDegree x/4)+358*((6*(x 18-x 19)+yDegree x)/8)) ∧ (8*db+7*dp≤1*(x 10/2)+6*uDegree x-7*yDegree x-4*qDegree x+2*(x 4+x 5)-14*x 6+3*(-64)+13*((x 15-2*x 19)/3)+2*((x 18-x 19)/2+yDegree x/4)+1*((6*(x 18-x 19)+yDegree x)/8) ∧ 1970*db+1970*dp≤1970*uDegree x-1970*yDegree x-1179*qDegree x+1541*(x 4+x 5)-2400*x 6+786*(-64)+590*((x 18-x 19)/2+yDegree x/4)+134*((6*(x 18-x 19)+yDegree x)/8)+34*fund ∧ (uBRM x db dp ∧ 25*db+25*dp≤25*uDegree x-25*yDegree x-15*qDegree x+23*(x 4+x 5)-30*x 6+10*(-64)+21*(yDegree x/3)+8*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+1*fund))) ∨
 ((70564*db+62376*dp≤8188*(x 10/2)+54188*uDegree x-62376*yDegree x-36846*qDegree x+81699*(x 4+x 5)-124752*x 6-1572096*(1)+18423*((x 18-x 19)/2+yDegree x/4)+4094*((6*(x 18-x 19)+yDegree x)/8)) ∧ (1970*db+1970*dp≤1970*uDegree x-1970*yDegree x-1179*qDegree x+1541*(x 4+x 5)-2400*x 6+786*(-64)+590*((x 18-x 19)/2+yDegree x/4)+134*((6*(x 18-x 19)+yDegree x)/8)+34*fund ∧ (uBRN x db dp ∧ 62*db+62*dp≤62*uDegree x-62*yDegree x-37*qDegree x+57*(x 4+x 5)-76*x 6+25*(-64)+19*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+2*fund))) ∨
 ((45*db+45*dp≤45*uDegree x-36*yDegree x-27*qDegree x+18*(x 4+x 5)-55*x 6-2304*(1)+9*((yDegree x-1016)/8)+14*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8)+fund) ∧ (45*db+45*dp≤45*uDegree x-45*yDegree x-27*qDegree x+55*(x 4+x 5)-55*x 6+18*(-128)+55*((x 15-2*x 19)/8)+14*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8)+1*fund ∧ (uBRO x db dp ∧ 25*db+25*dp≤25*uDegree x-25*yDegree x-15*qDegree x+23*(x 4+x 5)-30*x 6+10*(-128)+21*(yDegree x/8-127)+8*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+1*fund))) ∨
 ((50*db+50*dp≤50*uDegree x-30*yDegree x-30*qDegree x+20*(x 4+x 5)-56*x 6-2560*(1)+15*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+fund) ∧ (uBRP x db dp ∧ 62*db+62*dp≤62*uDegree x-62*yDegree x-37*qDegree x+57*(x 4+x 5)-76*x 6+25*(-128)+19*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+2*fund)) ∨
 ((35*db+35*dp≤35*uDegree x-33*yDegree x-21*qDegree x-43*x 6-3584*(1)+26*(1)+11*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+fund) ∧ (uBRQ x db dp ∧ 25*db+25*dp≤25*uDegree x-25*yDegree x-15*qDegree x+23*(x 4+x 5)-30*x 6+10*(-256)+21*(1)+8*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+1*fund)) ∨
 (176*db+176*dp≤176*uDegree x-175*yDegree x-105*qDegree x+213*(x 4+x 5)-213*x 6+70*(-256)+53*((x 18-x 19)/2+yDegree x/4)+12*((6*(x 18-x 19)+yDegree x)/8)+3*fund ∧ uBRR x db dp)
end ProximityPrize.SubmissionBinaryLower.T60
end
