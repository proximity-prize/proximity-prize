import ProximityPrize.SubmissionBinaryLower.OrderBills69
import ProximityPrize.SubmissionBinaryLower.CapsBilling65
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
  (short39:1000*x 1+1306*(2*x 4+x 5)≤313650000+1197*x 6)
  (tight42:1000*x 1+1317*(x 4+x 5)≤316350000+1145*x 6)
  (cc:x 11-x 13-x 1+7/2-x 12/2≤0)
  (direct:directObjective x z < 293481) (lead:leadingObjective x z < 295724) (even:evenObjective47 x z < 288403)
  (extra65:StableGuard63 x z)
  (e8gate:eighthGuard64 x z)
  (log:Bill x z∨wall1RowII48 x):False:=by
 simp only [directObjective, leadingObjective, evenObjective47] at direct lead even
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=row
 unfold terminalSmall.Predicate0 at n0; unfold terminalSmall.Predicate1 at n1; unfold terminalSmall.Predicate2 at n3
 unfold terminalSmall.Predicate8 at p8; unfold terminalSmall.Predicate9 at p9; unfold terminalSmall.Predicate10 at p10
 unfold terminalSmall.Predicate11 at p11; unfold terminalSmall.Predicate12 at p12; unfold terminalSmall.Predicate13 at p13
 unfold terminalSmall.Predicate14 at p14; unfold terminalSmall.Predicate15 at p15; unfold terminalSmall.Predicate16 at p16
 unfold terminalSmall.Predicate17 at p17; unfold sRow qDegree at s
 rcases log with h|h
 ·cases h with
  | sm log => unfold qDegree uDegree yDegree at log;linarith only[log,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,cc]
  | sp log => unfold qDegree uDegree yDegree at log;linarith only[log,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,cc]
  | f2lower69 e0 log => unfold qDegree uDegree yDegree at log; unfold yDegree at e0; linarith only[cc,n0,n1,n3,p8,p9,p11,p13,p16,extra65.cross15,extra65.crossFour68,log,e0]
  | f2upper69 e0 log => unfold qDegree uDegree yDegree at log; unfold yDegree at e0; linarith only[cc,n0,n3,p8,p9,p11,p13,p14,p16,p17,extra65.cross13,extra65.cross15,extra65.crossFour68,log,e0]
  | f2width69 e0 log => unfold qDegree uDegree yDegree at log; unfold yDegree at e0; linarith only[cc,n0,n1,n3,p8,p9,p11,p13,p14,p16,p17,extra65.cross3,extra65.crossFour68,log,e0]
  | f2lowrow69 e0 e1 log => unfold qDegree uDegree yDegree at log; unfold yDegree at e0 e1; linarith only[cc,n0,n1,n3,p8,p9,p11,p13,p14,p16,p17,extra65.cross3,extra65.crossFour68,log,e1]
  | f2tight69 e0 e1 e2 log => unfold qDegree uDegree yDegree at log; unfold yDegree at e0 e1 e2; linarith only[cc,n0,n1,n3,p8,p9,p11,p13,p16,p17,extra65.cross15,extra65.crossFour68,log,e0,e2]
  | f2highrow69 e0 e1 log => unfold qDegree uDegree yDegree at log; unfold yDegree at e0 e1; linarith only[cc,n0,n1,n3,p8,p9,p10,p11,p13,p14,p15,p16,extra65.cross3,extra65.crossFour68,log,e0]
  | f3 log => unfold qDegree uDegree yDegree at log;linarith only[log,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,cc]
  | zhnilnew66 log => unfold qDegree uDegree yDegree at log;linarith only[log,extra65.short41b,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,cc]
  | zhfirstnew66 log => unfold qDegree uDegree yDegree at log;linarith only[log,extra65.short41b,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,cc]
  | zhlastnew66 log => unfold qDegree uDegree yDegree at log;linarith only[log,extra65.short41b,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,cc]
  | zh4new66 log => unfold qDegree uDegree yDegree at log;linarith only[log,extra65.short41b,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,cc]
  | zh5plain67 log => unfold qDegree uDegree yDegree at log;linarith only[log,extra65.short41b,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,cc]
  | zh5log67 log => unfold qDegree uDegree yDegree at log;linarith only[log,extra65.short41b,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,cc]
  | zh6new66 log => unfold qDegree uDegree yDegree at log;linarith only[log,extra65.short41b,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,cc]
  | uhstd63 log => unfold qDegree uDegree yDegree at log; linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,extra65.short41b,extra65.short63,log]
  | z3low67 log => unfold qDegree uDegree yDegree at log;linarith only[log,extra65.short41b,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,cc]
  | z3high67 high log => unfold qDegree uDegree yDegree at log;unfold yDegree at high;unfold eighthGuard64 at e8gate;linarith only[high,e8gate.2.1,log,extra65.short41b,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,cc]
  | u3lo63 log => unfold qDegree uDegree yDegree at log; linarith only[hz,cc,even,n0,p9,p10,p11,p13,p14,p15,p16,p17,odd,extra65.short41b,extra65.short63,log]
  | u3hi63 high log => unfold qDegree uDegree yDegree at log; unfold yDegree at high; linarith only[cc,n0,n1,p9,p10,p11,p13,p14,p15,p16,p17,extra65.short41b,extra65.short63,log,high]
  | llone65 log => unfold qDegree uDegree yDegree at log;linarith only[log,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,cc]
  | llshort69 log => unfold qDegree uDegree yDegree at log; linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,extra65.short41b,extra65.short63,log]
  | llarc69 hy0 hy1 log => unfold qDegree uDegree yDegree at log; unfold yDegree at hy0 hy1; linarith only[cc,n0,n1,n3,p8,p9,p10,p11,p13,p14,p15,p16,extra65.short41b,hy0,log]
  | lllow69 hy0 hy1 log => unfold qDegree uDegree yDegree at log; unfold yDegree at hy0 hy1; linarith only[cc,n0,n1,n3,p8,p9,p10,p11,p13,p14,p15,p16,extra65.short41b,hy0,log]
  | lldeep69 hy0 hy1 log => unfold qDegree uDegree yDegree at log; unfold yDegree at hy0 hy1; linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,extra65.short41b,hy0,log]
  | llwide69 hy0 log => unfold qDegree uDegree yDegree at log; unfold yDegree at hy0; linarith only[cc,n0,n1,n3,p8,p9,p10,p11,p13,p14,p15,p16,extra65.short41b,hy0,log]
  | llbroad69 hy0 log => unfold qDegree uDegree yDegree at log; unfold yDegree at hy0; linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,extra65.short41b,hy0,log]
  | e8lo63 r0 r1 r2 r3 =>
    unfold eighthGuard64 at e8gate
    unfold qDegree uDegree yDegree at r0 r1 r2 r3
    have size:x 20≤21500:=by linarith only[r0,extra65.short41b,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,e8gate.1,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,cc]
    have w0:0≤-57790327-x 1+4156*x 20-748*x 4-748*x 5+5488*x 6:=by linarith only[r1,extra65.short41b,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,e8gate.1,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,cc]
    have w1:0≤855947552-x 1-2820*z+2702*x 20-2576*x 4-2576*x 5+10540*x 6:=by linarith only[r2,extra65.short41b,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,e8gate.1,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,cc]
    obtain ⟨lft,rgt⟩:=e8gate.2.2 size
    linarith only[r3,lft w0,rgt w1,extra65.short41b,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,e8gate.1,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,cc]
  | d8 log => unfold qDegree uDegree yDegree at log;linarith only[log,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,cc]
 ·unfold wall1RowII48 qDegree uDegree yDegree at h
  rcases h with a|⟨a,d⟩|⟨a,d⟩|⟨a,d⟩|⟨a,d,h⟩|⟨a,d,h⟩|⟨a,d,h⟩|⟨a,d⟩|⟨a,d,h⟩|⟨a,d⟩|⟨a,d,h⟩|⟨a,d⟩|⟨a,d,h⟩|⟨a,d⟩|⟨a,d,h⟩|⟨a,d⟩ <;> linarith [extra65.short41b,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,cc]
private theorem expense_cut_d1 {x:ℕ → ℚ} {z:ℚ} (row:DegreeRows x)
  (hz:z≤x 8)
  (short39:1000*x 1+1306*(2*x 4+x 5)≤313650000+1197*x 6)
  (tight42:1000*x 1+1317*(x 4+x 5)≤316350000+1145*x 6)
  (c:terminalSmall.Predicate33 x) (p:terminalSmall.Predicate35 x)
  (bb:4*(x 17+x 14-x 16)-4*x 1+2*x 13+x 12+11≤0)
  (direct:directObjective x z < 293481) (lead:leadingObjective x z < 295724) (even:evenObjective47 x z < 288403)
  (extra65:StableGuard63 x z)
  (e8gate:eighthGuard64 x z)
  (log:Bill x z∨wall1RowII48 x):False:=by
 simp only [directObjective, leadingObjective, evenObjective47] at direct lead even
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=row
 unfold terminalSmall.Predicate0 at n0; unfold terminalSmall.Predicate1 at n1; unfold terminalSmall.Predicate2 at n3
 unfold terminalSmall.Predicate8 at p8; unfold terminalSmall.Predicate9 at p9; unfold terminalSmall.Predicate10 at p10
 unfold terminalSmall.Predicate11 at p11; unfold terminalSmall.Predicate12 at p12; unfold terminalSmall.Predicate13 at p13
 unfold terminalSmall.Predicate14 at p14; unfold terminalSmall.Predicate15 at p15; unfold terminalSmall.Predicate16 at p16
 unfold terminalSmall.Predicate17 at p17; unfold sRow qDegree at s
 unfold terminalSmall.Predicate33 at c; unfold terminalSmall.Predicate35 at p
 rcases log with h|h
 ·cases h with
  | sm log => unfold qDegree uDegree yDegree at log;linarith only[log,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,c,p,bb]
  | sp log => unfold qDegree uDegree yDegree at log;linarith only[log,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,c,p,bb]
  | f2lower69 e0 log => unfold qDegree uDegree yDegree at log; unfold yDegree at e0; linarith only[c,p,bb,n0,n1,n3,p9,p10,p11,p13,p15,p16,p17,extra65.short41b,extra65.crossFour68,log]
  | f2upper69 e0 log => unfold qDegree uDegree yDegree at log; unfold yDegree at e0; linarith only[c,p,bb,n0,n3,p9,p11,p13,p14,p16,p17,extra65.cross13,extra65.cross15,extra65.crossFour68,log,e0]
  | f2width69 e0 log => unfold qDegree uDegree yDegree at log; unfold yDegree at e0; linarith only[c,p,bb,n0,n1,n3,p9,p10,p11,p13,p15,p16,p17,extra65.cross3,extra65.crossFour68,log,e0]
  | f2lowrow69 e0 e1 log => unfold qDegree uDegree yDegree at log; unfold yDegree at e0 e1; linarith only[c,p,bb,n0,n1,n3,p9,p11,p13,p14,p16,p17,extra65.cross3,extra65.crossFour68,log,e0]
  | f2tight69 e0 e1 e2 log => unfold qDegree uDegree yDegree at log; unfold yDegree at e0 e1 e2; linarith only[c,p,bb,n0,n1,n3,p9,p11,p13,p16,p17,extra65.short41b,extra65.crossFour68,log,e0,e2]
  | f2highrow69 e0 e1 log => unfold qDegree uDegree yDegree at log; unfold yDegree at e0 e1; linarith only[c,p,bb,n0,n1,n3,p9,p11,p13,p14,p16,p17,extra65.cross3,extra65.crossFour68,log,e0]
  | f3 log => unfold qDegree uDegree yDegree at log;linarith only[log,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,c,p,bb]
  | zhnilnew66 log => unfold qDegree uDegree yDegree at log;linarith only[log,extra65.short41b,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,c,p,bb]
  | zhfirstnew66 log => unfold qDegree uDegree yDegree at log;linarith only[log,extra65.short41b,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,c,p,bb]
  | zhlastnew66 log => unfold qDegree uDegree yDegree at log;linarith only[log,extra65.short41b,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,c,p,bb]
  | zh4new66 log => unfold qDegree uDegree yDegree at log;linarith only[log,extra65.short41b,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,c,p,bb]
  | zh5plain67 log => unfold qDegree uDegree yDegree at log;linarith only[log,extra65.short41b,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,c,p,bb]
  | zh5log67 log => unfold qDegree uDegree yDegree at log;linarith only[log,extra65.short41b,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,c,p,bb]
  | zh6new66 log => unfold qDegree uDegree yDegree at log;linarith only[log,extra65.short41b,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,c,p,bb]
  | uhstd63 log => unfold qDegree uDegree yDegree at log; linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,extra65.short41b,extra65.short63,log]
  | z3low67 log => unfold qDegree uDegree yDegree at log;linarith only[log,extra65.short41b,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,c,p,bb]
  | z3high67 high log => unfold qDegree uDegree yDegree at log;unfold yDegree at high;unfold eighthGuard64 at e8gate;linarith only[high,e8gate.2.1,log,extra65.short41b,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,c,p,bb]
  | u3lo63 log => unfold qDegree uDegree yDegree at log; linarith only[hz,c,p,bb,even,n0,p9,p10,p11,p13,p14,p15,p16,p17,extra65.short41b,extra65.short63,log]
  | u3hi63 high log => unfold qDegree uDegree yDegree at log; unfold yDegree at high; linarith only[c,p,bb,n0,n1,p9,p10,p11,p13,p15,p16,p17,extra65.short41b,extra65.short63,log,high]
  | llone65 log => unfold qDegree uDegree yDegree at log;linarith only[log,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,c,p,bb]
  | llshort69 log => unfold qDegree uDegree yDegree at log; linarith only[c,p,bb,n0,n1,p8,p9,p10,p11,p14,p15,p16,extra65.short41b,extra65.short63,log]
  | llarc69 hy0 hy1 log => unfold qDegree uDegree yDegree at log; unfold yDegree at hy0 hy1; linarith only[c,p,bb,n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,extra65.short41b,hy0,log]
  | lllow69 hy0 hy1 log => unfold qDegree uDegree yDegree at log; unfold yDegree at hy0 hy1; linarith only[c,p,bb,n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,extra65.short41b,hy0,log]
  | lldeep69 hy0 hy1 log => unfold qDegree uDegree yDegree at log; unfold yDegree at hy0 hy1; linarith only[c,p,bb,n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,extra65.short41b,hy0,log]
  | llwide69 hy0 log => unfold qDegree uDegree yDegree at log; unfold yDegree at hy0; linarith only[c,p,bb,n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,extra65.short41b,hy0,log]
  | llbroad69 hy0 log => unfold qDegree uDegree yDegree at log; unfold yDegree at hy0; linarith only[c,p,bb,n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,extra65.short41b,hy0,log]
  | e8lo63 r0 r1 r2 r3 =>
    unfold eighthGuard64 at e8gate
    unfold qDegree uDegree yDegree at r0 r1 r2 r3
    have size:x 20≤21500:=by linarith only[r0,extra65.short41b,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,e8gate.1,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,c,p,bb]
    have w0:0≤-57790327-x 1+4156*x 20-748*x 4-748*x 5+5488*x 6:=by linarith only[r1,extra65.short41b,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,e8gate.1,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,c,p,bb]
    have w1:0≤855947552-x 1-2820*z+2702*x 20-2576*x 4-2576*x 5+10540*x 6:=by linarith only[r2,extra65.short41b,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,e8gate.1,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,c,p,bb]
    obtain ⟨lft,rgt⟩:=e8gate.2.2 size
    linarith only[r3,lft w0,rgt w1,extra65.short41b,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,e8gate.1,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,c,p,bb]
  | d8 log => unfold qDegree uDegree yDegree at log;linarith only[log,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,c,p,bb]
 ·unfold wall1RowII48 qDegree uDegree yDegree at h
  rcases h with a|⟨a,d⟩|⟨a,d⟩|⟨a,d⟩|⟨a,d,h⟩|⟨a,d,h⟩|⟨a,d,h⟩|⟨a,d⟩|⟨a,d,h⟩|⟨a,d⟩|⟨a,d,h⟩|⟨a,d⟩|⟨a,d,h⟩|⟨a,d⟩|⟨a,d,h⟩|⟨a,d⟩ <;> linarith [extra65.short41b,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,c,p,bb]
theorem expense_cut {x:ℕ → ℚ} {z:ℚ} (row:DegreeRows x)
  (hz:z≤x 8)
  (short39:1000*x 1+1306*(2*x 4+x 5)≤313650000+1197*x 6)
  (tight42:1000*x 1+1317*(x 4+x 5)≤316350000+1145*x 6)
  (extra65:StableGuard63 x z)
  (e8gate:eighthGuard64 x z)
  (log:Bill x z∨wall1RowII48 x):terminalPrices x z:=by
 unfold terminalPrices
 by_contra fail
 push Not at fail
 obtain ⟨direct,lead,even⟩:=fail
 rcases cut_disjunction row with cc | ⟨c,p,bb⟩
 ·exact expense_cut_d0 row hz short39 tight42 cc direct lead even extra65 e8gate log
 ·exact expense_cut_d1 row hz short39 tight42 c p bb direct lead even extra65 e8gate log
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end
end UnitExpenseCut65
