import ProximityPrize.SubmissionBinaryLower.StableGuard63
import ProximityPrize.SubmissionBinaryLower.Bills65
set_option Elab.async false
section
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open BetaKernel.Table B6430Wall1R
set_option maxHeartbeats 3600000
set_option maxRecDepth 8000
open T60
private theorem expense_cut_d0 {x:ℕ → ℚ} {z:ℚ} (row:DegreeRows x)
  (hz:z≤x 8)
  (short39:1000*x 1+1310*(2*x 4+x 5)≤311357926+1197*x 6)
  (tight42:1000*x 1+1317*(x 4+x 5)≤313582256+1145*x 6)
  (cc:x 11-x 13-x 1+7/2-x 12/2≤0)
  (direct:directObjective x z < 291169) (lead:leadingObjective x z < 293339) (even:evenObjective47 x z < 286382)
  (e8gate:eighthGuard64 x z)
  (hard:StableGuard63 x z) (z0:0≤z) (x7p:0≤x 7)
  (log:Bill x z∨wall1RowII48 x):False:=by
 simp only [directObjective, leadingObjective, evenObjective47] at direct lead even
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=row
 unfold terminalSmall.Predicate0 at n0; unfold terminalSmall.Predicate1 at n1; unfold terminalSmall.Predicate2 at n3
 unfold terminalSmall.Predicate8 at p8; unfold terminalSmall.Predicate9 at p9; unfold terminalSmall.Predicate10 at p10
 unfold terminalSmall.Predicate11 at p11; unfold terminalSmall.Predicate12 at p12; unfold terminalSmall.Predicate13 at p13
 unfold terminalSmall.Predicate14 at p14; unfold terminalSmall.Predicate15 at p15; unfold terminalSmall.Predicate16 at p16
 unfold terminalSmall.Predicate17 at p17; unfold sRow qDegree at s
 rcases hard with ⟨shB,sh63,c3,c13,c15,c18⟩
 unfold eighthGuard64 at e8gate
 rcases log with h|h
 ·cases h with
  | sm log => unfold qDegree uDegree yDegree at log;linarith only[shB,sh63,c3,c13,c15,c18,z0,x7p,e8gate,log,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,cc]
  | sp log => unfold qDegree uDegree yDegree at log;linarith only[shB,sh63,c3,c13,c15,c18,z0,x7p,e8gate,log,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,cc]
  | f2 log => unfold qDegree uDegree yDegree at log;linarith only[shB,sh63,c3,c13,c15,c18,z0,x7p,e8gate,log,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,cc]
  | f3 log => unfold qDegree uDegree yDegree at log;linarith only[shB,sh63,c3,c13,c15,c18,z0,x7p,e8gate,log,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,cc]
  | zh log => unfold qDegree uDegree yDegree at log;linarith only[shB,sh63,c3,c13,c15,c18,z0,x7p,e8gate,log,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,cc]
  | uhstd63 log => unfold qDegree uDegree yDegree at log;linarith only[shB,sh63,c3,c13,c15,c18,z0,x7p,e8gate,log,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,cc]
  | z3 log => unfold qDegree uDegree yDegree at log;linarith only[shB,sh63,c3,c13,c15,c18,z0,x7p,e8gate,log,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,cc]
  | u3lo63 log => unfold qDegree uDegree yDegree at log;linarith only[shB,sh63,c3,c13,c15,c18,z0,x7p,e8gate,log,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,cc]
  | ll log => unfold qDegree uDegree yDegree at log;linarith only[shB,sh63,c3,c13,c15,c18,z0,x7p,e8gate,log,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,cc]
  | e8lo63 nc hp cap log => unfold qDegree uDegree yDegree at log;linarith only[hp,cap,shB,sh63,c3,c13,c15,c18,z0,x7p,e8gate,log,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,cc]
  | d8 log => unfold qDegree uDegree yDegree at log;linarith only[shB,sh63,c3,c13,c15,c18,z0,x7p,e8gate,log,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,cc]
 ·unfold wall1RowII48 qDegree uDegree yDegree at h
  rcases h with a|⟨a,d⟩|⟨a,d⟩|⟨a,d,h⟩ <;> linarith [direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,cc]
private theorem expense_cut_d1 {x:ℕ → ℚ} {z:ℚ} (row:DegreeRows x)
  (hz:z≤x 8)
  (short39:1000*x 1+1310*(2*x 4+x 5)≤311357926+1197*x 6)
  (tight42:1000*x 1+1317*(x 4+x 5)≤313582256+1145*x 6)
  (c:terminalSmall.Predicate33 x) (p:terminalSmall.Predicate35 x)
  (bb:4*(x 17+x 14-x 16)-4*x 1+2*x 13+x 12+11≤0)
  (direct:directObjective x z < 291169) (lead:leadingObjective x z < 293339) (even:evenObjective47 x z < 286382)
  (e8gate:eighthGuard64 x z)
  (hard:StableGuard63 x z) (z0:0≤z) (x7p:0≤x 7)
  (log:Bill x z∨wall1RowII48 x):False:=by
 simp only [directObjective, leadingObjective, evenObjective47] at direct lead even
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=row
 unfold terminalSmall.Predicate0 at n0; unfold terminalSmall.Predicate1 at n1; unfold terminalSmall.Predicate2 at n3
 unfold terminalSmall.Predicate8 at p8; unfold terminalSmall.Predicate9 at p9; unfold terminalSmall.Predicate10 at p10
 unfold terminalSmall.Predicate11 at p11; unfold terminalSmall.Predicate12 at p12; unfold terminalSmall.Predicate13 at p13
 unfold terminalSmall.Predicate14 at p14; unfold terminalSmall.Predicate15 at p15; unfold terminalSmall.Predicate16 at p16
 unfold terminalSmall.Predicate17 at p17; unfold sRow qDegree at s
 unfold terminalSmall.Predicate33 at c; unfold terminalSmall.Predicate35 at p
 rcases hard with ⟨shB,sh63,c3,c13,c15,c18⟩
 unfold eighthGuard64 at e8gate
 rcases log with h|h
 ·cases h with
  | sm log => unfold qDegree uDegree yDegree at log;linarith only[shB,sh63,c3,c13,c15,c18,z0,x7p,e8gate,log,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,c,p,bb]
  | sp log => unfold qDegree uDegree yDegree at log;linarith only[shB,sh63,c3,c13,c15,c18,z0,x7p,e8gate,log,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,c,p,bb]
  | f2 log => unfold qDegree uDegree yDegree at log;linarith only[shB,sh63,c3,c13,c15,c18,z0,x7p,e8gate,log,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,c,p,bb]
  | f3 log => unfold qDegree uDegree yDegree at log;linarith only[shB,sh63,c3,c13,c15,c18,z0,x7p,e8gate,log,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,c,p,bb]
  | zh log => unfold qDegree uDegree yDegree at log;linarith only[shB,sh63,c3,c13,c15,c18,z0,x7p,e8gate,log,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,c,p,bb]
  | uhstd63 log => unfold qDegree uDegree yDegree at log;linarith only[shB,sh63,c3,c13,c15,c18,z0,x7p,e8gate,log,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,c,p,bb]
  | z3 log => unfold qDegree uDegree yDegree at log;linarith only[shB,sh63,c3,c13,c15,c18,z0,x7p,e8gate,log,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,c,p,bb]
  | u3lo63 log => unfold qDegree uDegree yDegree at log;linarith only[shB,sh63,c3,c13,c15,c18,z0,x7p,e8gate,log,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,c,p,bb]
  | ll log => unfold qDegree uDegree yDegree at log;linarith only[shB,sh63,c3,c13,c15,c18,z0,x7p,e8gate,log,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,c,p,bb]
  | e8lo63 nc hp cap log => unfold qDegree uDegree yDegree at log;linarith only[hp,cap,shB,sh63,c3,c13,c15,c18,z0,x7p,e8gate,log,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,c,p,bb]
  | d8 log => unfold qDegree uDegree yDegree at log;linarith only[shB,sh63,c3,c13,c15,c18,z0,x7p,e8gate,log,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,c,p,bb]
 ·unfold wall1RowII48 qDegree uDegree yDegree at h
  rcases h with a|⟨a,d⟩|⟨a,d⟩|⟨a,d,h⟩ <;> linarith [direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,c,p,bb]
theorem expense_cut {x:ℕ → ℚ} {z:ℚ} (row:DegreeRows x)
  (hz:z≤x 8)
  (short39:1000*x 1+1310*(2*x 4+x 5)≤311357926+1197*x 6)
  (tight42:1000*x 1+1317*(x 4+x 5)≤313582256+1145*x 6)
  (e8gate:eighthGuard64 x z)
  (hard:StableGuard63 x z) (z0:0≤z) (x7p:0≤x 7)
  (log:Bill x z∨wall1RowII48 x):terminalPrices x z:=by
 unfold terminalPrices
 by_contra fail
 push Not at fail
 obtain ⟨direct,lead,even⟩:=fail
 rcases cut_disjunction row with cc | ⟨c,p,bb⟩
 ·exact expense_cut_d0 row hz short39 tight42 cc direct lead even e8gate hard z0 x7p log
 ·exact expense_cut_d1 row hz short39 tight42 c p bb direct lead even e8gate hard z0 x7p log
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end
