import ProximityPrize.SubmissionBinaryLower.Fits65
import ProximityPrize.SubmissionBinaryLower.Price60
import ProximityPrize.SubmissionBinaryLower.EarlyPsiTall65
import ProximityPrize.SubmissionBinaryLower.EarlyPsiMid65
import ProximityPrize.SubmissionBinaryLower.EarlyPsiHigh65
import ProximityPrize.SubmissionBinaryLower.EarlyPsiCost365
import ProximityPrize.SubmissionBinaryLower.EarlyPsiLow65
import ProximityPrize.SubmissionBinaryLower.EarlySkipTall65
import ProximityPrize.SubmissionBinaryLower.EarlySkipMid65
import ProximityPrize.SubmissionBinaryLower.EarlySkipHigh65
import ProximityPrize.SubmissionBinaryLower.EarlySkipCost365
import ProximityPrize.SubmissionBinaryLower.StableGuard63
import ProximityPrize.SubmissionBinaryLower.EarlyPsi64
import ProximityPrize.SubmissionBinaryLower.EarlyAux64
import ProximityPrize.SubmissionBinaryLower.EarlySkip64
import ProximityPrize.SubmissionBinaryLower.Strong53

set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 240000000
set_option maxRecDepth 6400
/-- At height sixteen retain the second valuation from the same
    partition. The bounds on the motion are common to both applications. -/
theorem early60 {x:ℕ→ℚ} {z db dt back δ:ℚ} (gate:StableGuard63 x z) (b:Plain53 x z) (_ri:wall1RowI x) (_le:lossE x)
 (a:Early53 db dt back δ (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) ∧
  MixWitness62 16 db dt back δ (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z))
 (dn:0≤db) (tn:0≤δ) (un:2*δ≤dt):Fits65 x z ∧
  ∀ {ee ix sl du:ℚ}, dt=2*δ+du → Base53 x z ee db δ du ix sl back →
    x 4+x 5≤18600 → du≤db → Price60 (x 1) (x 4) (x 5) (x 6) db δ du ix back:=by
 unfold wall1RowI qDegree uDegree yDegree at _ri
 unfold lossE at _le
 obtain ⟨⟨mn,split⟩,sel,joint,cr,xr,sr,w2,band,fee,_,mfee,duo⟩:=a
 simp only[Fee53] at fee
 cases sel with
 | aux =>
  exfalso
  have row:=duo ⟨25004,25004,-23544,10341,9099,-5566,-3222,0,2978,0,0,22378,-8385,1582,781,247,64⟩ 263 ⟨by decide,by decide,by decide,earlyaux64⟩
  norm_num[Line53.total,Line53.offset] at row
  simp only[MixFee62] at mfee
  rcases split with ⟨cut,h⟩|⟨cut,h⟩
  ·rw[max_eq_left cut] at fee
   linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.cor,b.op1,b.r0,mn,cut,h,dn,tn,un,band.cap,band.cc,band.xx,fee,mfee,row,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.p12,b.p13,b.p14,b.odd,b.s,b.tight42,b.op3,b.op2,b.r1,b.r2,b.r3,band.zn,_ri,_le]
  ·rw[max_eq_right cut] at fee
   linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.cor,b.op1,b.r0,mn,cut,h,dn,tn,un,band.cap,band.cc,band.xx,fee,mfee,row,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.p12,b.p13,b.p14,b.odd,b.s,b.tight42,b.op3,b.op2,b.r1,b.r2,b.r3,band.zn,_ri,_le]
 | psi =>
  have rowTall:=duo ⟨100000060,100000060,-93871158,33108312,44471367,-40806787,-22050786,4,3478583,0,0,11210330,-22899495,10,3125000,795039,890498⟩ 0 ⟨by decide,by decide,by decide,earlyPsiTall65⟩
  have rowMid:=duo ⟨100000060,100000060,-101670214,33997961,50235312,-84233073,-25396122,7269739,5463397,68466226,0,1868353,-24592481,10,3125000,0,1343620⟩ 0 ⟨by decide,by decide,by decide,earlyPsiMid65⟩
  have rowHigh:=duo ⟨100000060,100000060,-276081250,58189909,79850906,38030635,-41810151,11829722,8394531,10060,0,2049025,-39782816,10,5234911,1406654,1624812⟩ 0 ⟨by decide,by decide,by decide,earlyPsiHigh65⟩
  have rowCost3:=duo ⟨100000060,100000060,-93609729,32406207,45182408,-22411505,-23564674,396959,5028836,0,285177,10411952,-22419704,10,2817543,492910,1074544⟩ 0 ⟨by decide,by decide,by decide,earlyPsiCost365⟩
  have rowLow:=duo ⟨100000060,100000060,-169228776,59462821,80395881,40,-40537239,4,8048310,39858542,0,19929361,-42348756,10,5623526,626753,1997166⟩ 0 ⟨by decide,by decide,by decide,earlyPsiLow65⟩
  norm_num[Line53.total,Line53.offset] at rowTall rowMid rowHigh rowCost3 rowLow
  simp only[MixFee62] at mfee
  have f16:=band.fine16 rfl
  have lay:=band.layer16 rfl
  rcases split with ⟨cut,h⟩|⟨cut,h⟩
  ·rw[max_eq_left cut] at fee mfee
   rcases lay with sm|tall|mid
   ·constructor
    ·constructor
     ·linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.cor,b.op1,b.r0,mn,cut,h,dn,tn,un,band.cap,band.cc,band.xx,fee,mfee,f16,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.p12,b.p13,b.p14,b.odd,b.s,b.tight42,b.op3,b.op2,b.r1,b.r2,b.r3,band.zn,_ri,_le,sm,rowLow]
     ·linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.cor,b.op1,b.r0,mn,cut,h,dn,tn,un,band.cap,band.cc,band.xx,fee,mfee,f16,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.p12,b.p13,b.p14,b.odd,b.s,b.tight42,b.op3,b.op2,b.r1,b.r2,b.r3,band.zn,_ri,_le,sm,rowHigh]
     ·linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.cor,b.op1,b.r0,mn,cut,h,dn,tn,un,band.cap,band.cc,band.xx,fee,mfee,f16,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.p12,b.p13,b.p14,b.odd,b.s,b.tight42,b.op3,b.op2,b.r1,b.r2,b.r3,band.zn,_ri,_le,sm,rowHigh]
     ·linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.cor,b.op1,b.r0,mn,cut,h,dn,tn,un,band.cap,band.cc,band.xx,fee,mfee,f16,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.p12,b.p13,b.p14,b.odd,b.s,b.tight42,b.op3,b.op2,b.r1,b.r2,b.r3,band.zn,_ri,_le,sm,rowHigh]
     ·linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.cor,b.op1,b.r0,mn,cut,h,dn,tn,un,band.cap,band.cc,band.xx,fee,mfee,f16,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.p12,b.p13,b.p14,b.odd,b.s,b.tight42,b.op3,b.op2,b.r1,b.r2,b.r3,band.zn,_ri,_le,sm,rowHigh]
     ·linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.cor,b.op1,b.r0,mn,cut,h,dn,tn,un,band.cap,band.cc,band.xx,fee,mfee,f16,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.p12,b.p13,b.p14,b.odd,b.s,b.tight42,b.op3,b.op2,b.r1,b.r2,b.r3,band.zn,_ri,_le,sm,rowHigh]
     ·linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.cor,b.op1,b.r0,mn,cut,h,dn,tn,un,band.cap,band.cc,band.xx,fee,mfee,f16,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.p12,b.p13,b.p14,b.odd,b.s,b.tight42,b.op3,b.op2,b.r1,b.r2,b.r3,band.zn,_ri,_le,sm,rowHigh]
     ·linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.cor,b.op1,b.r0,mn,cut,h,dn,tn,un,band.cap,band.cc,band.xx,fee,mfee,f16,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.p12,b.p13,b.p14,b.odd,b.s,b.tight42,b.op3,b.op2,b.r1,b.r2,b.r3,band.zn,_ri,_le,sm,rowHigh]
     ·linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.cor,b.op1,b.r0,mn,cut,h,dn,tn,un,band.cap,band.cc,band.xx,fee,mfee,f16,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.p12,b.p13,b.p14,b.odd,b.s,b.tight42,b.op3,b.op2,b.r1,b.r2,b.r3,band.zn,_ri,_le,sm,rowHigh]
     ·linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.cor,b.op1,b.r0,mn,cut,h,dn,tn,un,band.cap,band.cc,band.xx,fee,mfee,f16,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.p12,b.p13,b.p14,b.odd,b.s,b.tight42,b.op3,b.op2,b.r1,b.r2,b.r3,band.zn,_ri,_le,sm,rowHigh]
     ·linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.cor,b.op1,b.r0,mn,cut,h,dn,tn,un,band.cap,band.cc,band.xx,fee,mfee,f16,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.p12,b.p13,b.p14,b.odd,b.s,b.tight42,b.op3,b.op2,b.r1,b.r2,b.r3,band.zn,_ri,_le,sm,rowHigh]
    ·intro ee ix sl du eq bs low u0
     constructor
     ·linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.cor,b.op1,b.r0,mn,cut,h,dn,tn,un,band.cap,band.cc,band.xx,fee,mfee,f16,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.p12,b.p13,b.p14,b.odd,b.s,b.tight42,b.op3,b.op2,b.r1,b.r2,b.r3,band.zn,_ri,_le,sm,eq,low,u0,bs.bn,bs.en,bs.tail,bs.dn,bs.tn,bs.un,bs.sn,bs.si,bs.ht,bs.ha,bs.hb,bs.hm,bs.ixn,bs.r0,bs.r1,bs.r2,bs.r3,bs.r4,bs.r5,bs.r6,bs.r7,rowHigh]
     ·linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.cor,b.op1,b.r0,mn,cut,h,dn,tn,un,band.cap,band.cc,band.xx,fee,mfee,f16,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.p12,b.p13,b.p14,b.odd,b.s,b.tight42,b.op3,b.op2,b.r1,b.r2,b.r3,band.zn,_ri,_le,sm,eq,low,u0,bs.bn,bs.en,bs.tail,bs.dn,bs.tn,bs.un,bs.sn,bs.si,bs.ht,bs.ha,bs.hb,bs.hm,bs.ixn,bs.r0,bs.r1,bs.r2,bs.r3,bs.r4,bs.r5,bs.r6,bs.r7,rowHigh]
     ·intro hdb hdt hdu hix
      linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.cor,b.op1,b.r0,mn,cut,h,dn,tn,un,band.cap,band.cc,band.xx,fee,mfee,f16,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.p12,b.p13,b.p14,b.odd,b.s,b.tight42,b.op3,b.op2,b.r1,b.r2,b.r3,band.zn,_ri,_le,sm,eq,low,u0,bs.bn,bs.en,bs.tail,bs.dn,bs.tn,bs.un,bs.sn,bs.si,bs.ht,bs.ha,bs.hb,bs.hm,bs.ixn,bs.r0,bs.r1,bs.r2,bs.r3,bs.r4,bs.r5,bs.r6,bs.r7,hdb,hdt,hdu,hix,rowMid]
     ·intro j l g jn jt jm ln lm gn gm failure
      exfalso
      linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.cor,b.op1,b.r0,mn,cut,h,dn,tn,un,band.cap,band.cc,band.xx,fee,mfee,f16,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.p12,b.p13,b.p14,b.odd,b.s,b.tight42,b.op3,b.op2,b.r1,b.r2,b.r3,band.zn,_ri,_le,sm,eq,low,u0,bs.bn,bs.en,bs.tail,bs.dn,bs.tn,bs.un,bs.sn,bs.si,bs.ht,bs.ha,bs.hb,bs.hm,bs.ixn,bs.r0,bs.r1,bs.r2,bs.r3,bs.r4,bs.r5,bs.r6,bs.r7,rowCost3,jn,jt,jm,ln,lm,gn,gm,failure]
   ·exfalso
    linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.cor,b.op1,b.r0,mn,cut,h,dn,tn,un,band.cap,band.cc,band.xx,fee,mfee,f16,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.p12,b.p13,b.p14,b.odd,b.s,b.tight42,b.op3,b.op2,b.r1,b.r2,b.r3,band.zn,_ri,_le,tall,rowTall]
   ·exfalso
    linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.cor,b.op1,b.r0,mn,cut,h,dn,tn,un,band.cap,band.cc,band.xx,fee,mfee,f16,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.p12,b.p13,b.p14,b.odd,b.s,b.tight42,b.op3,b.op2,b.r1,b.r2,b.r3,band.zn,_ri,_le,mid,rowMid]
  ·rw[max_eq_right cut] at fee mfee
   rcases lay with sm|tall|mid
   ·constructor
    ·constructor
     ·linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.cor,b.op1,b.r0,mn,cut,h,dn,tn,un,band.cap,band.cc,band.xx,fee,mfee,f16,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.p12,b.p13,b.p14,b.odd,b.s,b.tight42,b.op3,b.op2,b.r1,b.r2,b.r3,band.zn,_ri,_le,sm,rowLow]
     ·linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.cor,b.op1,b.r0,mn,cut,h,dn,tn,un,band.cap,band.cc,band.xx,fee,mfee,f16,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.p12,b.p13,b.p14,b.odd,b.s,b.tight42,b.op3,b.op2,b.r1,b.r2,b.r3,band.zn,_ri,_le,sm,rowHigh]
     ·linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.cor,b.op1,b.r0,mn,cut,h,dn,tn,un,band.cap,band.cc,band.xx,fee,mfee,f16,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.p12,b.p13,b.p14,b.odd,b.s,b.tight42,b.op3,b.op2,b.r1,b.r2,b.r3,band.zn,_ri,_le,sm,rowHigh]
     ·linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.cor,b.op1,b.r0,mn,cut,h,dn,tn,un,band.cap,band.cc,band.xx,fee,mfee,f16,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.p12,b.p13,b.p14,b.odd,b.s,b.tight42,b.op3,b.op2,b.r1,b.r2,b.r3,band.zn,_ri,_le,sm,rowHigh]
     ·linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.cor,b.op1,b.r0,mn,cut,h,dn,tn,un,band.cap,band.cc,band.xx,fee,mfee,f16,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.p12,b.p13,b.p14,b.odd,b.s,b.tight42,b.op3,b.op2,b.r1,b.r2,b.r3,band.zn,_ri,_le,sm,rowHigh]
     ·linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.cor,b.op1,b.r0,mn,cut,h,dn,tn,un,band.cap,band.cc,band.xx,fee,mfee,f16,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.p12,b.p13,b.p14,b.odd,b.s,b.tight42,b.op3,b.op2,b.r1,b.r2,b.r3,band.zn,_ri,_le,sm,rowHigh]
     ·linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.cor,b.op1,b.r0,mn,cut,h,dn,tn,un,band.cap,band.cc,band.xx,fee,mfee,f16,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.p12,b.p13,b.p14,b.odd,b.s,b.tight42,b.op3,b.op2,b.r1,b.r2,b.r3,band.zn,_ri,_le,sm,rowHigh]
     ·linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.cor,b.op1,b.r0,mn,cut,h,dn,tn,un,band.cap,band.cc,band.xx,fee,mfee,f16,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.p12,b.p13,b.p14,b.odd,b.s,b.tight42,b.op3,b.op2,b.r1,b.r2,b.r3,band.zn,_ri,_le,sm,rowHigh]
     ·linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.cor,b.op1,b.r0,mn,cut,h,dn,tn,un,band.cap,band.cc,band.xx,fee,mfee,f16,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.p12,b.p13,b.p14,b.odd,b.s,b.tight42,b.op3,b.op2,b.r1,b.r2,b.r3,band.zn,_ri,_le,sm,rowHigh]
     ·linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.cor,b.op1,b.r0,mn,cut,h,dn,tn,un,band.cap,band.cc,band.xx,fee,mfee,f16,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.p12,b.p13,b.p14,b.odd,b.s,b.tight42,b.op3,b.op2,b.r1,b.r2,b.r3,band.zn,_ri,_le,sm,rowHigh]
     ·linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.cor,b.op1,b.r0,mn,cut,h,dn,tn,un,band.cap,band.cc,band.xx,fee,mfee,f16,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.p12,b.p13,b.p14,b.odd,b.s,b.tight42,b.op3,b.op2,b.r1,b.r2,b.r3,band.zn,_ri,_le,sm,rowHigh]
    ·intro ee ix sl du eq bs low u0
     constructor
     ·linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.cor,b.op1,b.r0,mn,cut,h,dn,tn,un,band.cap,band.cc,band.xx,fee,mfee,f16,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.p12,b.p13,b.p14,b.odd,b.s,b.tight42,b.op3,b.op2,b.r1,b.r2,b.r3,band.zn,_ri,_le,sm,eq,low,u0,bs.bn,bs.en,bs.tail,bs.dn,bs.tn,bs.un,bs.sn,bs.si,bs.ht,bs.ha,bs.hb,bs.hm,bs.ixn,bs.r0,bs.r1,bs.r2,bs.r3,bs.r4,bs.r5,bs.r6,bs.r7,rowHigh]
     ·linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.cor,b.op1,b.r0,mn,cut,h,dn,tn,un,band.cap,band.cc,band.xx,fee,mfee,f16,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.p12,b.p13,b.p14,b.odd,b.s,b.tight42,b.op3,b.op2,b.r1,b.r2,b.r3,band.zn,_ri,_le,sm,eq,low,u0,bs.bn,bs.en,bs.tail,bs.dn,bs.tn,bs.un,bs.sn,bs.si,bs.ht,bs.ha,bs.hb,bs.hm,bs.ixn,bs.r0,bs.r1,bs.r2,bs.r3,bs.r4,bs.r5,bs.r6,bs.r7,rowHigh]
     ·intro hdb hdt hdu hix
      linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.cor,b.op1,b.r0,mn,cut,h,dn,tn,un,band.cap,band.cc,band.xx,fee,mfee,f16,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.p12,b.p13,b.p14,b.odd,b.s,b.tight42,b.op3,b.op2,b.r1,b.r2,b.r3,band.zn,_ri,_le,sm,eq,low,u0,bs.bn,bs.en,bs.tail,bs.dn,bs.tn,bs.un,bs.sn,bs.si,bs.ht,bs.ha,bs.hb,bs.hm,bs.ixn,bs.r0,bs.r1,bs.r2,bs.r3,bs.r4,bs.r5,bs.r6,bs.r7,hdb,hdt,hdu,hix,rowMid]
     ·intro j l g jn jt jm ln lm gn gm failure
      exfalso
      linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.cor,b.op1,b.r0,mn,cut,h,dn,tn,un,band.cap,band.cc,band.xx,fee,mfee,f16,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.p12,b.p13,b.p14,b.odd,b.s,b.tight42,b.op3,b.op2,b.r1,b.r2,b.r3,band.zn,_ri,_le,sm,eq,low,u0,bs.bn,bs.en,bs.tail,bs.dn,bs.tn,bs.un,bs.sn,bs.si,bs.ht,bs.ha,bs.hb,bs.hm,bs.ixn,bs.r0,bs.r1,bs.r2,bs.r3,bs.r4,bs.r5,bs.r6,bs.r7,rowCost3,jn,jt,jm,ln,lm,gn,gm,failure]
   ·exfalso
    linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.cor,b.op1,b.r0,mn,cut,h,dn,tn,un,band.cap,band.cc,band.xx,fee,mfee,f16,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.p12,b.p13,b.p14,b.odd,b.s,b.tight42,b.op3,b.op2,b.r1,b.r2,b.r3,band.zn,_ri,_le,tall,rowTall]
   ·exfalso
    linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.cor,b.op1,b.r0,mn,cut,h,dn,tn,un,band.cap,band.cc,band.xx,fee,mfee,f16,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.p12,b.p13,b.p14,b.odd,b.s,b.tight42,b.op3,b.op2,b.r1,b.r2,b.r3,band.zn,_ri,_le,mid,rowMid]
 | skip =>
  have rowTall:=duo ⟨100000060,100000060,-92847464,34930601,42566575,-31073214,-29164667,4550591,7960315,0,0,2150407,-16003237,10,1122025,3739098,33105⟩ 0 ⟨by decide,by decide,by decide,earlySkipTall65⟩
  have rowMid:=duo ⟨100000060,100000060,-96442534,32865964,47031423,-71716979,-28573931,6728604,7714561,56519257,0,3204936,-18874609,10,1490832,1480886,940969⟩ 0 ⟨by decide,by decide,by decide,earlySkipMid65⟩
  have rowHigh:=duo ⟨100000060,100000060,-261379250,54103488,76586327,30689695,-45896572,4,11702591,0,0,15344918,-31512831,10,2883621,2644397,1338362⟩ 0 ⟨by decide,by decide,by decide,earlySkipHigh65⟩
  have rowCost3:=duo ⟨100000060,100000060,-93992116,31473054,46222239,-22304827,-28505258,2293997,7995250,0,210501,6564537,-17688761,10,1202300,1412490,960243⟩ 0 ⟨by decide,by decide,by decide,earlySkipCost365⟩
  norm_num[Line53.total,Line53.offset] at rowTall rowMid rowHigh rowCost3
  simp only[MixFee62] at mfee
  have f16:=band.fine16 rfl
  have lay:=band.layer16 rfl
  rcases split with ⟨cut,h⟩|⟨cut,h⟩
  ·rw[max_eq_left cut] at fee
   rcases lay with sm|tall|mid
   ·constructor
    ·constructor
     ·linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.cor,b.op1,b.r0,mn,cut,h,dn,tn,un,band.cap,band.cc,band.xx,fee,mfee,f16,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.p12,b.p13,b.p14,b.odd,b.s,b.tight42,b.op3,b.op2,b.r1,b.r2,b.r3,band.zn,_ri,_le,sm,rowHigh]
     ·linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.cor,b.op1,b.r0,mn,cut,h,dn,tn,un,band.cap,band.cc,band.xx,fee,mfee,f16,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.p12,b.p13,b.p14,b.odd,b.s,b.tight42,b.op3,b.op2,b.r1,b.r2,b.r3,band.zn,_ri,_le,sm,rowHigh]
     ·linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.cor,b.op1,b.r0,mn,cut,h,dn,tn,un,band.cap,band.cc,band.xx,fee,mfee,f16,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.p12,b.p13,b.p14,b.odd,b.s,b.tight42,b.op3,b.op2,b.r1,b.r2,b.r3,band.zn,_ri,_le,sm,rowHigh]
     ·linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.cor,b.op1,b.r0,mn,cut,h,dn,tn,un,band.cap,band.cc,band.xx,fee,mfee,f16,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.p12,b.p13,b.p14,b.odd,b.s,b.tight42,b.op3,b.op2,b.r1,b.r2,b.r3,band.zn,_ri,_le,sm,rowHigh]
     ·linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.cor,b.op1,b.r0,mn,cut,h,dn,tn,un,band.cap,band.cc,band.xx,fee,mfee,f16,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.p12,b.p13,b.p14,b.odd,b.s,b.tight42,b.op3,b.op2,b.r1,b.r2,b.r3,band.zn,_ri,_le,sm,rowHigh]
     ·linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.cor,b.op1,b.r0,mn,cut,h,dn,tn,un,band.cap,band.cc,band.xx,fee,mfee,f16,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.p12,b.p13,b.p14,b.odd,b.s,b.tight42,b.op3,b.op2,b.r1,b.r2,b.r3,band.zn,_ri,_le,sm,rowHigh]
     ·linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.cor,b.op1,b.r0,mn,cut,h,dn,tn,un,band.cap,band.cc,band.xx,fee,mfee,f16,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.p12,b.p13,b.p14,b.odd,b.s,b.tight42,b.op3,b.op2,b.r1,b.r2,b.r3,band.zn,_ri,_le,sm,rowHigh]
     ·linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.cor,b.op1,b.r0,mn,cut,h,dn,tn,un,band.cap,band.cc,band.xx,fee,mfee,f16,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.p12,b.p13,b.p14,b.odd,b.s,b.tight42,b.op3,b.op2,b.r1,b.r2,b.r3,band.zn,_ri,_le,sm,rowHigh]
     ·linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.cor,b.op1,b.r0,mn,cut,h,dn,tn,un,band.cap,band.cc,band.xx,fee,mfee,f16,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.p12,b.p13,b.p14,b.odd,b.s,b.tight42,b.op3,b.op2,b.r1,b.r2,b.r3,band.zn,_ri,_le,sm,rowHigh]
     ·linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.cor,b.op1,b.r0,mn,cut,h,dn,tn,un,band.cap,band.cc,band.xx,fee,mfee,f16,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.p12,b.p13,b.p14,b.odd,b.s,b.tight42,b.op3,b.op2,b.r1,b.r2,b.r3,band.zn,_ri,_le,sm,rowHigh]
     ·linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.cor,b.op1,b.r0,mn,cut,h,dn,tn,un,band.cap,band.cc,band.xx,fee,mfee,f16,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.p12,b.p13,b.p14,b.odd,b.s,b.tight42,b.op3,b.op2,b.r1,b.r2,b.r3,band.zn,_ri,_le,sm,rowHigh]
    ·intro ee ix sl du eq bs low u0
     constructor
     ·linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.cor,b.op1,b.r0,mn,cut,h,dn,tn,un,band.cap,band.cc,band.xx,fee,mfee,f16,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.p12,b.p13,b.p14,b.odd,b.s,b.tight42,b.op3,b.op2,b.r1,b.r2,b.r3,band.zn,_ri,_le,sm,eq,low,u0,bs.bn,bs.en,bs.tail,bs.dn,bs.tn,bs.un,bs.sn,bs.si,bs.ht,bs.ha,bs.hb,bs.hm,bs.ixn,bs.r0,bs.r1,bs.r2,bs.r3,bs.r4,bs.r5,bs.r6,bs.r7,rowHigh]
     ·linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.cor,b.op1,b.r0,mn,cut,h,dn,tn,un,band.cap,band.cc,band.xx,fee,mfee,f16,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.p12,b.p13,b.p14,b.odd,b.s,b.tight42,b.op3,b.op2,b.r1,b.r2,b.r3,band.zn,_ri,_le,sm,eq,low,u0,bs.bn,bs.en,bs.tail,bs.dn,bs.tn,bs.un,bs.sn,bs.si,bs.ht,bs.ha,bs.hb,bs.hm,bs.ixn,bs.r0,bs.r1,bs.r2,bs.r3,bs.r4,bs.r5,bs.r6,bs.r7,rowHigh]
     ·intro hdb hdt hdu hix
      linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.cor,b.op1,b.r0,mn,cut,h,dn,tn,un,band.cap,band.cc,band.xx,fee,mfee,f16,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.p12,b.p13,b.p14,b.odd,b.s,b.tight42,b.op3,b.op2,b.r1,b.r2,b.r3,band.zn,_ri,_le,sm,eq,low,u0,bs.bn,bs.en,bs.tail,bs.dn,bs.tn,bs.un,bs.sn,bs.si,bs.ht,bs.ha,bs.hb,bs.hm,bs.ixn,bs.r0,bs.r1,bs.r2,bs.r3,bs.r4,bs.r5,bs.r6,bs.r7,hdb,hdt,hdu,hix,rowMid]
     ·intro j l g jn jt jm ln lm gn gm failure
      exfalso
      linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.cor,b.op1,b.r0,mn,cut,h,dn,tn,un,band.cap,band.cc,band.xx,fee,mfee,f16,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.p12,b.p13,b.p14,b.odd,b.s,b.tight42,b.op3,b.op2,b.r1,b.r2,b.r3,band.zn,_ri,_le,sm,eq,low,u0,bs.bn,bs.en,bs.tail,bs.dn,bs.tn,bs.un,bs.sn,bs.si,bs.ht,bs.ha,bs.hb,bs.hm,bs.ixn,bs.r0,bs.r1,bs.r2,bs.r3,bs.r4,bs.r5,bs.r6,bs.r7,rowCost3,jn,jt,jm,ln,lm,gn,gm,failure]
   ·exfalso
    linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.cor,b.op1,b.r0,mn,cut,h,dn,tn,un,band.cap,band.cc,band.xx,fee,mfee,f16,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.p12,b.p13,b.p14,b.odd,b.s,b.tight42,b.op3,b.op2,b.r1,b.r2,b.r3,band.zn,_ri,_le,tall,rowTall]
   ·exfalso
    linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.cor,b.op1,b.r0,mn,cut,h,dn,tn,un,band.cap,band.cc,band.xx,fee,mfee,f16,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.p12,b.p13,b.p14,b.odd,b.s,b.tight42,b.op3,b.op2,b.r1,b.r2,b.r3,band.zn,_ri,_le,mid,rowMid]
  ·rw[max_eq_right cut] at fee
   rcases lay with sm|tall|mid
   ·constructor
    ·constructor
     ·linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.cor,b.op1,b.r0,mn,cut,h,dn,tn,un,band.cap,band.cc,band.xx,fee,mfee,f16,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.p12,b.p13,b.p14,b.odd,b.s,b.tight42,b.op3,b.op2,b.r1,b.r2,b.r3,band.zn,_ri,_le,sm,rowHigh]
     ·linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.cor,b.op1,b.r0,mn,cut,h,dn,tn,un,band.cap,band.cc,band.xx,fee,mfee,f16,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.p12,b.p13,b.p14,b.odd,b.s,b.tight42,b.op3,b.op2,b.r1,b.r2,b.r3,band.zn,_ri,_le,sm,rowHigh]
     ·linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.cor,b.op1,b.r0,mn,cut,h,dn,tn,un,band.cap,band.cc,band.xx,fee,mfee,f16,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.p12,b.p13,b.p14,b.odd,b.s,b.tight42,b.op3,b.op2,b.r1,b.r2,b.r3,band.zn,_ri,_le,sm,rowHigh]
     ·linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.cor,b.op1,b.r0,mn,cut,h,dn,tn,un,band.cap,band.cc,band.xx,fee,mfee,f16,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.p12,b.p13,b.p14,b.odd,b.s,b.tight42,b.op3,b.op2,b.r1,b.r2,b.r3,band.zn,_ri,_le,sm,rowHigh]
     ·linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.cor,b.op1,b.r0,mn,cut,h,dn,tn,un,band.cap,band.cc,band.xx,fee,mfee,f16,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.p12,b.p13,b.p14,b.odd,b.s,b.tight42,b.op3,b.op2,b.r1,b.r2,b.r3,band.zn,_ri,_le,sm,rowHigh]
     ·linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.cor,b.op1,b.r0,mn,cut,h,dn,tn,un,band.cap,band.cc,band.xx,fee,mfee,f16,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.p12,b.p13,b.p14,b.odd,b.s,b.tight42,b.op3,b.op2,b.r1,b.r2,b.r3,band.zn,_ri,_le,sm,rowHigh]
     ·linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.cor,b.op1,b.r0,mn,cut,h,dn,tn,un,band.cap,band.cc,band.xx,fee,mfee,f16,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.p12,b.p13,b.p14,b.odd,b.s,b.tight42,b.op3,b.op2,b.r1,b.r2,b.r3,band.zn,_ri,_le,sm,rowHigh]
     ·linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.cor,b.op1,b.r0,mn,cut,h,dn,tn,un,band.cap,band.cc,band.xx,fee,mfee,f16,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.p12,b.p13,b.p14,b.odd,b.s,b.tight42,b.op3,b.op2,b.r1,b.r2,b.r3,band.zn,_ri,_le,sm,rowHigh]
     ·linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.cor,b.op1,b.r0,mn,cut,h,dn,tn,un,band.cap,band.cc,band.xx,fee,mfee,f16,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.p12,b.p13,b.p14,b.odd,b.s,b.tight42,b.op3,b.op2,b.r1,b.r2,b.r3,band.zn,_ri,_le,sm,rowHigh]
     ·linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.cor,b.op1,b.r0,mn,cut,h,dn,tn,un,band.cap,band.cc,band.xx,fee,mfee,f16,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.p12,b.p13,b.p14,b.odd,b.s,b.tight42,b.op3,b.op2,b.r1,b.r2,b.r3,band.zn,_ri,_le,sm,rowHigh]
     ·linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.cor,b.op1,b.r0,mn,cut,h,dn,tn,un,band.cap,band.cc,band.xx,fee,mfee,f16,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.p12,b.p13,b.p14,b.odd,b.s,b.tight42,b.op3,b.op2,b.r1,b.r2,b.r3,band.zn,_ri,_le,sm,rowHigh]
    ·intro ee ix sl du eq bs low u0
     constructor
     ·linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.cor,b.op1,b.r0,mn,cut,h,dn,tn,un,band.cap,band.cc,band.xx,fee,mfee,f16,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.p12,b.p13,b.p14,b.odd,b.s,b.tight42,b.op3,b.op2,b.r1,b.r2,b.r3,band.zn,_ri,_le,sm,eq,low,u0,bs.bn,bs.en,bs.tail,bs.dn,bs.tn,bs.un,bs.sn,bs.si,bs.ht,bs.ha,bs.hb,bs.hm,bs.ixn,bs.r0,bs.r1,bs.r2,bs.r3,bs.r4,bs.r5,bs.r6,bs.r7,rowHigh]
     ·linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.cor,b.op1,b.r0,mn,cut,h,dn,tn,un,band.cap,band.cc,band.xx,fee,mfee,f16,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.p12,b.p13,b.p14,b.odd,b.s,b.tight42,b.op3,b.op2,b.r1,b.r2,b.r3,band.zn,_ri,_le,sm,eq,low,u0,bs.bn,bs.en,bs.tail,bs.dn,bs.tn,bs.un,bs.sn,bs.si,bs.ht,bs.ha,bs.hb,bs.hm,bs.ixn,bs.r0,bs.r1,bs.r2,bs.r3,bs.r4,bs.r5,bs.r6,bs.r7,rowHigh]
     ·intro hdb hdt hdu hix
      linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.cor,b.op1,b.r0,mn,cut,h,dn,tn,un,band.cap,band.cc,band.xx,fee,mfee,f16,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.p12,b.p13,b.p14,b.odd,b.s,b.tight42,b.op3,b.op2,b.r1,b.r2,b.r3,band.zn,_ri,_le,sm,eq,low,u0,bs.bn,bs.en,bs.tail,bs.dn,bs.tn,bs.un,bs.sn,bs.si,bs.ht,bs.ha,bs.hb,bs.hm,bs.ixn,bs.r0,bs.r1,bs.r2,bs.r3,bs.r4,bs.r5,bs.r6,bs.r7,hdb,hdt,hdu,hix,rowMid]
     ·intro j l g jn jt jm ln lm gn gm failure
      exfalso
      linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.cor,b.op1,b.r0,mn,cut,h,dn,tn,un,band.cap,band.cc,band.xx,fee,mfee,f16,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.p12,b.p13,b.p14,b.odd,b.s,b.tight42,b.op3,b.op2,b.r1,b.r2,b.r3,band.zn,_ri,_le,sm,eq,low,u0,bs.bn,bs.en,bs.tail,bs.dn,bs.tn,bs.un,bs.sn,bs.si,bs.ht,bs.ha,bs.hb,bs.hm,bs.ixn,bs.r0,bs.r1,bs.r2,bs.r3,bs.r4,bs.r5,bs.r6,bs.r7,rowCost3,jn,jt,jm,ln,lm,gn,gm,failure]
   ·exfalso
    linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.cor,b.op1,b.r0,mn,cut,h,dn,tn,un,band.cap,band.cc,band.xx,fee,mfee,f16,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.p12,b.p13,b.p14,b.odd,b.s,b.tight42,b.op3,b.op2,b.r1,b.r2,b.r3,band.zn,_ri,_le,tall,rowTall]
   ·exfalso
    linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.cor,b.op1,b.r0,mn,cut,h,dn,tn,un,band.cap,band.cc,band.xx,fee,mfee,f16,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,b.p12,b.p13,b.p14,b.odd,b.s,b.tight42,b.op3,b.op2,b.r1,b.r2,b.r3,band.zn,_ri,_le,mid,rowMid]
