import ProximityPrize.SubmissionBinaryLower.StableGuard72
import ProximityPrize.SubmissionBinaryLower.OrderBills69
import ProximityPrize.SubmissionBinaryLower.CapsBilling65
import ProximityPrize.SubmissionBinaryLower.EighthGuardExtra72
set_option linter.all false

section UnitExpenseCut65
section
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open BetaKernel.Table B6430Wall1R
set_option maxHeartbeats 3600000
set_option maxRecDepth 8000
open T60
private theorem expense_cut_d0 {x:ℕ → ℚ} {z:ℚ} (row:DegreeRows x)
  (hz:z≤x 8)
  (short39:1000*x 1+1302*(2*x 4+x 5)≤315373000+1197*x 6)
  (tight42:1000*x 1+1317*(x 4+x 5)≤318477000+1145*x 6)
  (cc:x 11-x 13-x 1+7/2-x 12/2≤0)
  (direct:directObjective x z < (295515923869/1000000)) (lead:leadingObjective x z < (297835248260/1000000)) (even:evenObjective47 x z < (290227268289/1000000))
  (extra65:StableGuard72 x z)
  (e8full:eighthGuardExtra72 x z)
  (log:Bill x z):False:=by
 simp only [directObjective, leadingObjective, evenObjective47] at direct lead even
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=row
 unfold terminalSmall.Predicate0 at n0; unfold terminalSmall.Predicate1 at n1; unfold terminalSmall.Predicate2 at n3
 unfold terminalSmall.Predicate8 at p8; unfold terminalSmall.Predicate9 at p9; unfold terminalSmall.Predicate10 at p10
 unfold terminalSmall.Predicate11 at p11; unfold terminalSmall.Predicate12 at p12; unfold terminalSmall.Predicate13 at p13
 unfold terminalSmall.Predicate14 at p14; unfold terminalSmall.Predicate15 at p15; unfold terminalSmall.Predicate16 at p16
 unfold terminalSmall.Predicate17 at p17; unfold sRow qDegree at s
 have e8gate:=e8full.1
 cases log with
  | sm log =>
    unfold qDegree uDegree yDegree at log
    linarith only [log, direct, lead, even, s, n0, n1, n3, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, odd, hz, short39, tight42, cc]
  | sp log =>
    unfold qDegree uDegree yDegree at log
    linarith only [log, direct, lead, even, s, n0, n1, n3, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, odd, hz, short39, tight42, cc]
  | f2wide70 ht e0 log =>
    unfold qDegree uDegree yDegree at log
    unfold yDegree at ht e0
    linarith only [p11, extra65.cross15, p15, cc, p13, p16, p10, n0, p9, extra65.crossFour68, log, e0, p17]
  | f2short70 ht e2 log =>
    unfold qDegree uDegree yDegree at log
    unfold yDegree at ht e2
    linarith only [n0, n1, p9, p10, p11, p13, p15, p16, p17, extra65.short41b, extra65.cross3, extra65.cross15, cc, ht, log, e2]
  | f2flat72 ht e2 log =>
    unfold qDegree uDegree yDegree at log
    unfold yDegree at ht e2
    linarith only [extra65.cross3, s, p15, p14, p9, log, e2, p17, extra65.short41b, n1, n0, p10]
  | f2guard70 ht e0 log =>
    unfold qDegree uDegree yDegree at log
    unfold yDegree at ht e0
    linarith only [n0, n1, p8, p9, p10, p11, p14, p15, p17, s, extra65.cross3, extra65.crossFour68, log, ht, e0]
  | f2final70 ht e0 log =>
    unfold qDegree uDegree yDegree at log
    unfold yDegree at ht e0
    linarith only [p15, log, cc, p17, p10, p13, p11, extra65.crossFour68, n0, p16, p9]
  | f3 log =>
    unfold qDegree uDegree yDegree at log
    linarith only [log, n0, p8, p9, p10, p11, p13, p14, p15, p16, extra65.short41b, cc]
  | zhnilnew66 log =>
    unfold qDegree uDegree yDegree at log
    linarith only [log, n0, n1, n3, p9, p10, p11, p13, p14, p15, p16, extra65.short41b, cc]
  | zhfirstnew66 log =>
    unfold qDegree uDegree yDegree at log
    linarith only [p9, n3, p10, p15, extra65.short41b, p14, s, n1, p13, p17, cc, n0, log, p11, p16]
  | zhlastnew66 log =>
    unfold qDegree uDegree yDegree at log
    linarith only [p14, p8, log, p15, p9, p17, n0, p11, p10, n1, extra65.short41b]
  | zh4new66 log =>
    unfold qDegree uDegree yDegree at log
    linarith only [log, extra65.short41b, extra65.short63, extra65.cross3, extra65.cross13, extra65.cross15, extra65.cross18, extra65.crossFour68, extra65.cross22, direct, lead, even, s, n0, n1, n3, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, odd, hz, short39, tight42, cc]
  | zh5plain67 log =>
    unfold qDegree uDegree yDegree at log
    linarith only [p17, n1, p11, p16, extra65.short41b, p13, p10, n0, log, p15, cc, p9, p14]
  | zh5log67 log =>
    unfold qDegree uDegree yDegree at log
    linarith only [log, n0, n1, n3, p8, p9, p10, p11, p14, p15, extra65.short41b]
  | zh6new66 log =>
    unfold qDegree uDegree yDegree at log
    linarith only [p11, p17, extra65.short41b, cc, p15, p9, p10, p13, p16, log, n0, p14]
  | uhstd63 log =>
    unfold qDegree uDegree yDegree at log
    linarith only [n0, p8, p9, p10, p11, p14, p15, p17, extra65.short41b, log]
  | z3low67 log =>
    unfold qDegree uDegree yDegree at log
    linarith only [p17, p8, p15, extra65.short41b, odd, log, s, p14, p10, p11, p9, n1, n0]
  | z3high67 high cases72 ep thin head wide =>
    unfold qDegree uDegree yDegree at thin head wide
    unfold yDegree at high cases72
    unfold eighthGuard72 at e8gate
    rcases cases72 with sm|lg
    ·have size:x 20≤32000:=by
      linarith only [p15,n0,n1,e8gate.1,s,p10,high,sm,p9,extra65.short63,thin,p11,p8,p17,p14,hz]
     have g:x 1+4*x 4+2*x 5-2*x 6≤278120:=by
      linarith only [p17,e8gate.2.1,high,p10,p9,sm,head,p8,extra65.short63,p15,p11]
     have slot:0≤901326774-x 1-3806*z-3568*(x 4+x 5)+11128*x 6+4*x 20:=by
      linarith only [p10,p15,extra65.short63,hz,sm,p17,high,head,p11,n0,p8,n1,p9,e8gate.1,e8gate.2.1]
     have sharp:=e8full.2 size g slot
     linarith only [n1,high,sm,thin,p9,p15,p10,n0,hz,p8,p11,sharp,p17,ep]
    ·linarith only [n0,extra65.short63,p15,p8,p14,wide,p10,p11,p17,p9,lg,n1]
  | u3lo63 low log =>
    unfold qDegree uDegree yDegree at log
    unfold yDegree at low
    linarith only [p11, p14, p13, p10, p17, extra65.short63, p16, p9, p15, n0, cc, log]
  | u3hi63 high log =>
    unfold qDegree uDegree yDegree at log
    unfold yDegree at high
    linarith only [p11, extra65.short63, high, p10, n0, p17, p8, p14, log, p15, p9]
  | llone65 log =>
    unfold qDegree uDegree yDegree at log
    linarith only [log, p8, p11, p14, extra65.short41b, odd, n3, p9, p10, p15, p17, n0, n1]
  -- The grid estimate bounds the profile size. The common off-grid zeros
  -- then supply the remaining credit through the specialized slope factors.
  | e8lo63 r0 r1 r2 r3 off capM gate fee cnt =>
    unfold qDegree uDegree yDegree at r0 fee cnt
    unfold eighthGuard72 at e8gate
    have size:x 20+x 5≤33000:=by linarith only[n0,n1,p9,p10,p11,p13,p14,p15,p16,p17,cc,e8gate.1,fee]
    have bound:x 4+x 5≤60000:=by linarith only[p16,p10,p15,p9,r0,p14,cc,p13,extra65.cross3,odd,extra65.short41b,p11,s,n0,p17]
    have paid:=gate size bound
    linarith only [paid,p9,p15,p16,p10,p13,cc,e8gate.1,n1,n0,p11,odd,p17,capM,cnt]
  | d8 log =>
    unfold qDegree uDegree yDegree at log
    linarith only [log, direct, lead, even, s, n0, n1, n3, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, odd, hz, short39, tight42, cc]
private theorem expense_cut_d1 {x:ℕ → ℚ} {z:ℚ} (row:DegreeRows x)
  (hz:z≤x 8)
  (short39:1000*x 1+1302*(2*x 4+x 5)≤315373000+1197*x 6)
  (tight42:1000*x 1+1317*(x 4+x 5)≤318477000+1145*x 6)
  (c:terminalSmall.Predicate33 x) (p:terminalSmall.Predicate35 x)
  (bb:4*(x 17+x 14-x 16)-4*x 1+2*x 13+x 12+11≤0)
  (direct:directObjective x z < (295515923869/1000000)) (lead:leadingObjective x z < (297835248260/1000000)) (even:evenObjective47 x z < (290227268289/1000000))
  (extra65:StableGuard72 x z)
  (e8full:eighthGuardExtra72 x z)
  (log:Bill x z):False:=by
 simp only [directObjective, leadingObjective, evenObjective47] at direct lead even
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=row
 unfold terminalSmall.Predicate0 at n0; unfold terminalSmall.Predicate1 at n1; unfold terminalSmall.Predicate2 at n3
 unfold terminalSmall.Predicate8 at p8; unfold terminalSmall.Predicate9 at p9; unfold terminalSmall.Predicate10 at p10
 unfold terminalSmall.Predicate11 at p11; unfold terminalSmall.Predicate12 at p12; unfold terminalSmall.Predicate13 at p13
 unfold terminalSmall.Predicate14 at p14; unfold terminalSmall.Predicate15 at p15; unfold terminalSmall.Predicate16 at p16
 unfold terminalSmall.Predicate17 at p17; unfold sRow qDegree at s
 unfold terminalSmall.Predicate33 at c; unfold terminalSmall.Predicate35 at p
 have e8gate:=e8full.1
 cases log with
  | sm log =>
    unfold qDegree uDegree yDegree at log
    linarith only [log, direct, lead, even, s, n0, n1, n3, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, odd, hz, short39, tight42, c, p, bb]
  | sp log =>
    unfold qDegree uDegree yDegree at log
    linarith only [log, direct, lead, even, s, n0, n1, n3, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, odd, hz, short39, tight42, c, p, bb]
  | f2wide70 ht e0 log =>
    unfold qDegree uDegree yDegree at log
    unfold yDegree at ht e0
    linarith only [extra65.crossFour68, p9, e0, log, extra65.cross15, ht, p, p11, p13, c, p12, n0, p16, p17]
  | f2short70 ht e2 log =>
    unfold qDegree uDegree yDegree at log
    unfold yDegree at ht e2
    linarith only [bb, p9, p13, n1, ht, extra65.cross15, p12, extra65.cross3, p11, extra65.short41b, c, p16, log, p17, n0, e2]
  | f2flat72 ht e2 log =>
    unfold qDegree uDegree yDegree at log
    unfold yDegree at ht e2
    linarith only [e2, log, p15, p9, s, n0, extra65.cross3, extra65.short41b, p10, n1, p14, p17]
  | f2guard70 ht e0 log =>
    unfold qDegree uDegree yDegree at log
    unfold yDegree at ht e0
    linarith only [n0, n1, p9, p11, p13, p16, p17, s, c, p, bb, extra65.cross3, extra65.crossFour68, log, ht, e0]
  | f2final70 ht e0 log =>
    unfold qDegree uDegree yDegree at log
    unfold yDegree at ht e0
    linarith only [p16, p13, p8, p15, c, extra65.crossFour68, p11, p12, p10, n0, log, p9]
  | f3 log =>
    unfold qDegree uDegree yDegree at log
    linarith only [log, p14, p9, p13, p12, extra65.short41b, p11, bb, p, c, p10, n0, p15, p16]
  | zhnilnew66 log =>
    unfold qDegree uDegree yDegree at log
    linarith only [log, n3, n1, bb, p11, extra65.short41b, p10, p, c, p16, n0, p9, p14, p15]
  | zhfirstnew66 log =>
    unfold qDegree uDegree yDegree at log
    linarith only [p16, s, p8, c, p10, p, log, p12, p13, p11, extra65.short41b, p15, n0, p14, p9, n1]
  | zhlastnew66 log =>
    unfold qDegree uDegree yDegree at log
    linarith only [p14, p17, log, p15, p8, n1, extra65.short41b, p11, n0, p10, p9]
  | zh4new66 log =>
    unfold qDegree uDegree yDegree at log
    linarith only [log, extra65.short41b, extra65.short63, extra65.cross3, extra65.cross13, extra65.cross15, extra65.cross18, extra65.crossFour68, extra65.cross22, direct, lead, even, s, n0, n1, n3, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, odd, hz, short39, tight42, c, p, bb]
  | zh5plain67 log =>
    unfold qDegree uDegree yDegree at log
    linarith only [c, n1, p10, p12, p9, p13, log, extra65.short41b, n0, p16, p8, p11, p15, p14]
  | zh5log67 log =>
    unfold qDegree uDegree yDegree at log
    linarith only [log, n0, n1, n3, p8, p9, p10, p11, p14, p15, extra65.short41b]
  | zh6new66 log =>
    unfold qDegree uDegree yDegree at log
    linarith only [p10, c, p11, extra65.short41b, p8, p12, p9, p14, log, n0, p13, p16, p15]
  | uhstd63 log =>
    unfold qDegree uDegree yDegree at log
    linarith only [p8, p11, log, p17, extra65.short41b, p10, n0, p9, p14, p15]
  | z3low67 log =>
    unfold qDegree uDegree yDegree at log
    linarith only [p11, n0, p17, p14, s, p9, log, p10, n1, odd, p15, extra65.short41b, p8]
  | z3high67 high cases72 ep thin head wide =>
    unfold qDegree uDegree yDegree at thin head wide
    unfold yDegree at high cases72
    unfold eighthGuard72 at e8gate
    rcases cases72 with sm|lg
    ·have size:x 20≤32000:=by
      linarith only [p15,n0,n1,e8gate.1,s,p10,high,sm,p9,extra65.short63,thin,p11,p8,p17,p14,hz]
     have g:x 1+4*x 4+2*x 5-2*x 6≤278120:=by
      linarith only [p17,e8gate.2.1,high,p10,p9,sm,head,p8,extra65.short63,p15,p11]
     have slot:0≤901326774-x 1-3806*z-3568*(x 4+x 5)+11128*x 6+4*x 20:=by
      linarith only [p10,p15,extra65.short63,hz,sm,p17,high,head,p11,n0,p8,n1,p9,e8gate.1,e8gate.2.1]
     have sharp:=e8full.2 size g slot
     linarith only [n1,high,sm,thin,p9,p15,p10,n0,hz,p8,p11,sharp,p17,ep]
    ·linarith only [n0,extra65.short63,p15,p8,p14,wide,p10,p11,p17,p9,lg,n1]
  | u3lo63 low log =>
    unfold qDegree uDegree yDegree at log
    unfold yDegree at low
    linarith only [p14, p10, p15, p11, extra65.short63, p13, p9, p8, c, p12, n0, p16, log]
  | u3hi63 high log =>
    unfold qDegree uDegree yDegree at log
    unfold yDegree at high
    linarith only [p17, high, p15, p9, p14, p10, n0, log, extra65.short63, p8, p11]
  | llone65 log =>
    unfold qDegree uDegree yDegree at log
    linarith only [log, p8, p11, p14, extra65.short41b, odd, n3, p9, p10, p15, p17, n0, n1]
  | e8lo63 r0 r1 r2 r3 off capM gate fee cnt =>
    unfold qDegree uDegree yDegree at r0 fee cnt
    unfold eighthGuard72 at e8gate
    have size:x 20+x 5≤33000:=by linarith only[p16,p9,p15,n1,p14,p8,fee,c,p10,e8gate.1,p12,p13,n0,p11]
    have bound:x 4+x 5≤60000:=by linarith only[c,p16,p9,bb,s,p14,n0,p10,extra65.cross3,p11,r0,p12,extra65.short41b,p13,p17,p15]
    have paid:=gate size bound
    linarith only [paid,n1,p12,odd,p10,p13,bb,c,p16,p11,capM,p15,cnt,p9,e8gate.1,n0]
  | d8 log =>
    unfold qDegree uDegree yDegree at log
    linarith only [log, direct, lead, even, s, n0, n1, n3, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, odd, hz, short39, tight42, c, p, bb]
theorem expense_cut {x:ℕ → ℚ} {z:ℚ} (row:DegreeRows x)
  (hz:z≤x 8)
  (short39:1000*x 1+1302*(2*x 4+x 5)≤315373000+1197*x 6)
  (tight42:1000*x 1+1317*(x 4+x 5)≤318477000+1145*x 6)
  (extra65:StableGuard72 x z)
  (e8full:eighthGuardExtra72 x z)
  (log:Bill x z):terminalPrices x z:=by
 unfold terminalPrices
 by_contra fail
 push Not at fail
 obtain ⟨direct,lead,even⟩:=fail
 rcases cut_disjunction row with cc | ⟨c,p,bb⟩
 ·exact expense_cut_d0 row hz short39 tight42 cc direct lead even extra65 e8full log
 ·exact expense_cut_d1 row hz short39 tight42 c p bb direct lead even extra65 e8full log
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end
end UnitExpenseCut65
