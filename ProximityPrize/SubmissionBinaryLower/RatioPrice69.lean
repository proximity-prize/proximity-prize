import ProximityPrize.SubmissionBinaryLower.StableGuard72
import ProximityPrize.SubmissionBinaryLower.PriceAstra73
import ProximityPrize.SubmissionBinaryLower.Price71
import ProximityPrize.SubmissionBinaryLower.RatioBill69
import ProximityPrize.SubmissionBinaryLower.Bare69
import ProximityPrize.SubmissionBinaryLower.Price60
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430 B6430Wall1R BetaKernel.Table
set_option maxHeartbeats 3600000
set_option maxRecDepth 7500
theorem ratioSpan72 {x:ℕ→ℚ} {z ee db dt du ix sl back cash:ℚ}
 (gate:StableGuard72 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 (pay:RatioBill69 x z db (2*dt+du) dt cash) (paid : cash ≤ back) :
 15*(db+dt+ix)+10*(x 4+dt)+ix≤160000 := by
 have base:=mv.core
 obtain ⟨ba,bbt,bc,bd,be,_,_,extra⟩:=pay
 unfold qDegree uDegree yDegree at ba bbt bc bd be extra
 have div:=cut_disjunction base.row
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.Predicate0 at n0;unfold terminalSmall.Predicate1 at n1;unfold terminalSmall.Predicate2 at n3
 unfold terminalSmall.Predicate8 at p8;unfold terminalSmall.Predicate9 at p9;unfold terminalSmall.Predicate10 at p10
 unfold terminalSmall.Predicate11 at p11;unfold terminalSmall.Predicate12 at p12;unfold terminalSmall.Predicate13 at p13
 unfold terminalSmall.Predicate14 at p14;unfold terminalSmall.Predicate15 at p15;unfold terminalSmall.Predicate16 at p16
 unfold terminalSmall.Predicate17 at p17
 ·rcases div with cc|⟨c,p,bb⟩
  ·linarith only[n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,cc,gate.cross15,mv.dn,mv.un,mv.roof.low,mv.ht,mv.hm,ba,mv.sn]
  unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  linarith only[n0,n1,n3,p8,p9,p11,p14,p15,p16,gate.cross15,mv.dn,mv.un,mv.ht,mv.hb,mv.hm,c,p,bb,ba,mv.sn]

theorem RatioPrice69 {x:ℕ→ℚ} {z ee db dt du ix sl back cash:ℚ}
 (gate:StableGuard72 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 (pay:RatioBill69 x z db (2*dt+du) dt cash) (paid : cash ≤ back) :
 Price71 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 have span72:=ratioSpan72 gate fit mv bound pay paid
 obtain ⟨ba,bbt,bc,bd,be,_,_,extra⟩:=pay
 unfold qDegree uDegree yDegree at ba bbt bc bd be extra
 have div:=cut_disjunction base.row
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.Predicate0 at n0;unfold terminalSmall.Predicate1 at n1;unfold terminalSmall.Predicate2 at n3
 unfold terminalSmall.Predicate8 at p8;unfold terminalSmall.Predicate9 at p9;unfold terminalSmall.Predicate10 at p10
 unfold terminalSmall.Predicate11 at p11;unfold terminalSmall.Predicate12 at p12;unfold terminalSmall.Predicate13 at p13
 unfold terminalSmall.Predicate14 at p14;unfold terminalSmall.Predicate15 at p15;unfold terminalSmall.Predicate16 at p16
 unfold terminalSmall.Predicate17 at p17
 refine ⟨.inl span72,?_,?_,?_⟩
 ·linarith only[n1,p8,p9,p10,p11,p14,p15,p17,gate.short41b,mv.dn,mv.tn,mv.un,ba,bbt,bc]
 ·intro eqdb eqdt eqdu eqix
  rcases extra with _|⟨_,hb⟩
  ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,mv.dn,mv.tn,mv.un,mv.bn,ba,bbt,bc]
  ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,mv.dn,mv.tn,mv.un,gate.short41b,bbt,bc,hb,paid]
 ·intro j l g jn hn jn1 ln l1 gn gd hbad
  refine ⟨?_,?_⟩
  ·rcases extra with row|row
   ·exfalso
    linarith only [n0,n1,p8,p9,p11,p14,p15,p17,mv.dn,mv.tn,mv.un,mv.sn,mv.hb,
      mv.sn.trans mv.si,gate.short41b,fit.volume,bbt,row]
   ·right;right;right;right;right
    obtain ⟨_,hb⟩ := row
    have bill := priceAstra73 (t:=x 1) (n:=x 4) (m:=x 5) (v:=x 6)
      (x8:=x 8) (x9:=x 9) (x10:=x 10) (x12:=x 12) (x14:=x 14) (x15:=x 15)
      (x17:=x 17) (x18:=x 18) (x19:=x 19) (back:=back)
      n0 n1 p8 p9 p10 p11 p14 p15 (by linarith only[p17])
      mv.dn mv.tn mv.un (mv.sn.trans mv.si) jn ln gd mv.bn hbad gate.short41b
      (by linarith only[bbt]) (by linarith only[bc]) (by linarith only[hb,paid])
    linarith only[bill]
  ·rcases extra with _|⟨_,hb⟩
   ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.short41b,mv.dn,mv.tn,mv.un,mv.bn,mv.ht,mv.ha,mv.hb,mv.hm,jn,ba,bbt,bc,bd,be,mv.sn,hbad]
   ·linarith only[n0,p8,p9,p10,p11,p14,p15,p17,gate.short41b,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,jn,ba,bbt,bc,hb,paid]
end ProximityPrize.SubmissionBinaryLower.T60
