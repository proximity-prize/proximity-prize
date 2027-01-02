import ProximityPrize.SubmissionBinaryLower.CapsBilling65
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ucl
section
open BetaKernel.Table
set_option maxHeartbeats 2000000
structure cP0 (x:ℕ→ℚ)(e:ℚ):Prop where
 low:0<=e
 ldet:x 10+x 12+3*e+5<=2*x 1
 lphi:2*x 13+x 12+5*e+3<=2*x 1
 ldeg:2*x 13+1<=x 8+x 9
 lbs:x 9+2*e+2<=x 1
 fst:2*(x 17+x 14)+e<=2*x 16+x 1-4 \/
  4*(x 17+x 14)+3*e<=4*x 16+2*(x 9+x 1-x 13)-x 12-7
 sh:x 11+e<=x 13+x 1-4\/lZ.umR x
 lk:x 10+5*e+5<=2*x 1
 lq:2*x 13+7*e+3<=2*x 1
lemma cP0.jS{x:ℕ→ℚ}{e:ℚ}(h:cP0 x e)(d:bcD x):
  x 11-x 13-x 1+7/2-x 12/2+e<=0 \/
   (lZ.umR x/\lZ.utU x /\
    4*(x 17+x 14-x 16)-4*x 1+2*x 13+x 12+11+7*e<=0):=by
 have n:=d.p8
 unfold lZ.uhN at n
 rcases h.sh with a|a
 ·left;linarith only[a,n]
 rcases d.polar with b|b
 ·left
  unfold lZ.umR at a
  unfold lZ.flS at b
  linarith only[a,b,h.ldet,h.low]
 right
 refine⟨a,b,?_⟩
 rcases h.fst with c|c
 ·linarith only[c,h.lphi]
 linarith only[c,h.lbs]
end
end ProximityPrize.SubmissionBinaryLower.ucl
section UnitG48Move
namespace ProximityPrize.SubmissionBinaryLower.ucl
open jZ BetaKernel.Table
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
def al5.eDd(x:ℕ→ℚ)(z a:ℚ):=0<=a /\
 1000000*x 1+2416768*x 4+1208279*x 5-1107703*x 6-74453*z+33295*a<297493000000
structure al5 (x:ℕ→ℚ)(z ee db dt du ix sl back:ℚ):Prop where
 core:bP7 x z
 tail:al5.eDd x z ee
 Ov:cP0 x ix
 dn:0<=db
 tn:0<=dt
 un:0<=du
 sn:0<=sl
 si:sl<=ix
 ht:z+4*dt<=x 8
 ha:x 8+4*ix+sl<=x 1
 hb:x 9+2*ix+sl+2<=x 1
 hm:x 10+4*ix+sl+5<=2*x 1
 bn:0<=back
def al5.hyX(x:ℕ→ℚ)(dt j a o d ix:ℚ):Prop:=
 100000000*x 1+136862000*x 4+130236400*x 5+242650000*j+150274000*dt+165600000*ix+84298*a <=
  30417500000000+120076100*x 6+3051000000*o+415500000*d
def al5.l0j(x:ℕ→ℚ)(dt j a o d ix:ℚ):Prop:=
 100000000*x 1+136862000*x 4+130236400*x 5+213850000*j+139074000*dt+149000000*ix+84298*a <=
  30417500000000+120076100*x 6+3051000000*o+415500000*d
