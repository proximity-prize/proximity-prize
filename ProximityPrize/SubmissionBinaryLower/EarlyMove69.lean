import ProximityPrize.SubmissionBinaryLower.CapsBilling65
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ucl
section
open BetaKernel.Table
set_option maxHeartbeats 2000000
structure GSq (x:ℕ->ℚ) (e:ℚ):Prop where
 low:0<=e
 DUJ:x 10+x 12+3*e+5<=2*x 1
 CZw:2*x 13+x 12+5*e+3<=2*x 1
 BgV:2*x 13+1<=x 8+x 9
 lbs:x 9+2*e+2<=x 1
 fst:2*(x 17+x 14)+e<=2*x 16+x 1-4 \/
  4*(x 17+x 14)+3*e<=4*x 16+2*(x 9+x 1-x 13)-x 12-7
 sh:x 11+e<=x 13+x 1-4\/terminalSmall.umR x
 lk:x 10+5*e+5<=2*x 1
 lq:2*x 13+7*e+3<=2*x 1
theorem GSq.MG {x:ℕ->ℚ} {e:ℚ} (h:GSq x e) (row:DD2 x):
  x 11-x 13-x 1+7/2-x 12/2+e<=0 \/
   (terminalSmall.umR x/\terminalSmall.utU x/\
    4*(x 17+x 14-x 16)-4*x 1+2*x 13+x 12+11+7*e<=0):=by
 have n:=row.p8
 unfold terminalSmall.uhN at n
 rcases h.sh with a|a
 .left;linarith only[a,n]
 rcases row.polar with b|b
 .left
  unfold terminalSmall.umR at a
  unfold terminalSmall.JiD at b
  linarith only[a,b,h.DUJ,h.low]
 right
 refine ⟨a,b,?_⟩
 rcases h.fst with c|c
 .linarith only[c,h.CZw]
 linarith only[c,h.lbs]
end
end ProximityPrize.SubmissionBinaryLower.ucl
section UnitG48Move
namespace ProximityPrize.SubmissionBinaryLower.ucl
open ube BetaKernel.Table
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
def A1i.tail51 (x:ℕ->ℚ) (z ee:ℚ):=0<=ee/\
 1000000*x 1+2416768*x 4+1208279*x 5-1107703*x 6-74453*z+33295*ee<295936000000
structure A1i (x:ℕ->ℚ) (z ee db dt du ix sl back:ℚ):Prop where
 core:EXy x z
 tail:A1i.tail51 x z ee
 AAS:GSq x ix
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
def A1i.uA25 (x:ℕ->ℚ) (dt j APy o d ix:ℚ):Prop:=
 100000000*x 1+136862000*x 4+130236400*x 5+242650000*j+150274000*dt+165600000*ix+84298*APy<=
  30417500000000+120076100*x 6+3051000000*o+415500000*d
def A1i.uCSZ (x:ℕ->ℚ) (dt j APy o d ix:ℚ):Prop:=
 100000000*x 1+136862000*x 4+130236400*x 5+213850000*j+139074000*dt+149000000*ix+84298*APy<=
  30417500000000+120076100*x 6+3051000000*o+415500000*d
end ProximityPrize.SubmissionBinaryLower.ucl
end UnitG48Move
