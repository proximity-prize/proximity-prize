import ProximityPrize.SubmissionBinaryLower.Price71
import ProximityPrize.SubmissionBinaryLower.RatioBill69
import ProximityPrize.SubmissionBinaryLower.Bare69
import ProximityPrize.SubmissionBinaryLower.Price60
set_option Elab.async false

set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430 B6430Wall1R BetaKernel.Table
set_option maxHeartbeats 3600000
set_option maxRecDepth 7500
theorem RatioPrice69 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 (pay:RatioBill69 x z db (2*dt+du) dt) :
 Price71 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 obtain ⟨ba,bbt,bc,bd,be,_,extra⟩:=pay
 unfold qDegree uDegree yDegree at ba bbt bc bd be extra
 have div:=cut_disjunction base.row
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.Predicate0 at n0;unfold terminalSmall.Predicate1 at n1;unfold terminalSmall.Predicate2 at n3
 unfold terminalSmall.Predicate8 at p8;unfold terminalSmall.Predicate9 at p9;unfold terminalSmall.Predicate10 at p10
 unfold terminalSmall.Predicate11 at p11;unfold terminalSmall.Predicate12 at p12;unfold terminalSmall.Predicate13 at p13
 unfold terminalSmall.Predicate14 at p14;unfold terminalSmall.Predicate15 at p15;unfold terminalSmall.Predicate16 at p16
 unfold terminalSmall.Predicate17 at p17
 refine ⟨?_,?_,?_,?_⟩
 ·rcases div with cc|⟨c,p,bb⟩
  ·linarith only[mv.tn,n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,cc,gate.cross15,mv.dn,mv.un,mv.roof.low,mv.ht,mv.hm,ba,mv.sn]
  unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  linarith only[mv.tn,n0,n1,n3,p8,p9,p11,p14,p15,p16,gate.cross15,mv.dn,mv.un,mv.ht,mv.hb,mv.hm,c,p,bb,ba,mv.sn]
 ·linarith only[n1,p8,p9,p10,p11,p14,p15,p17,gate.short41b,mv.dn,mv.tn,mv.un,ba,bbt,bc]
 ·intro eqdb eqdt eqdu eqix;left;linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,mv.dn,mv.tn,mv.un,mv.bn,ba,bbt,bc]
 ·intro j l g jn hn jn1 ln l1 gn gd hbad
  refine ⟨?_,?_⟩
  ·rcases extra with row|row
   ·left
    linarith only[mv.tn,gate.short41b,fit.volume,mv.dn,mv.un,mv.bn,bbt,n0,n1,p8,p9,p10,p14,p15,p17,l1,gn,hbad,mv.roof.ldet,mv.roof.lbs,row]
   ·obtain ⟨row,light|hh3⟩:=row
    ·exfalso
     unfold LightRow72 qDegree uDegree yDegree at light
     linarith only[base.short39,mv.un,bc,be,p8,p9,p10,p11,p14,p15,p17,jn,hn,ln,l1,gn,gd,row,light]
    right;right;right;right;right
    rcases hh3 with nzlog|flat|nil
    ·unfold LogRow72 qDegree uDegree yDegree at nzlog
     linarith only[gate.crossFour68,mv.roof.low,mv.roof.ldet,mv.roof.lbs,mv.un,mv.sn,mv.ht,mv.ha,mv.floor71,bbt,be,n0,n1,p8,p14,p15,p17,jn,ln,gd,hbad,nzlog]
    ·unfold FlatRow72 qDegree uDegree yDegree at flat
     linarith only[gate.crossFour68,mv.roof.low,mv.roof.ldet,mv.roof.lphi,mv.roof.lbs,mv.dn,mv.un,mv.sn,mv.ht,mv.ha,mv.floor71,bbt,be,n0,p8,p13,p14,p15,p17,jn,l1,gn,hbad,flat]
    ·unfold FlatNilRow72 qDegree uDegree yDegree at nil
     linarith only[gate.crossFour68,mv.roof.low,mv.roof.ldet,mv.roof.lbs,mv.un,mv.sn,mv.ht,mv.ha,mv.floor71,bbt,bc,n0,n1,p8,p14,p15,p17,jn,ln,gd,hbad,nil]
  ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.short41b,mv.dn,mv.tn,mv.un,mv.bn,mv.ht,mv.ha,mv.hb,mv.hm,jn,ba,bbt,bc,bd,be,mv.sn,hbad]
end ProximityPrize.SubmissionBinaryLower.T60
