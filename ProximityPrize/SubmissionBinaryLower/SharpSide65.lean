import ProximityPrize.SubmissionBinaryLower.SharpA1665
import ProximityPrize.SubmissionBinaryLower.SharpP1665
import ProximityPrize.SubmissionBinaryLower.SharpF1665
import ProximityPrize.SubmissionBinaryLower.Side65
import ProximityPrize.SubmissionBinaryLower.StableGuard63
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 15000000
set_option maxRecDepth 7600
theorem side65 {x:ℕ→ℚ} {z db dt back δ:ℚ} (gate:StableGuard63 x z) (b:Plain53 x z)
 (dn:0≤db) (tn:0≤δ) (un:2*δ≤dt) (bn:0≤back)
 (w:Side65 db dt back δ (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19)
   (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):False:=by
 obtain ⟨m,hm,joint,cr,xr,sr,band,fee,prices⟩:=w
 have mn:=band.mn
 norm_num at mn
 have fine:=band.fine16 rfl
 rcases hm with rfl|rfl|rfl
 ·have row:=prices ⟨100000060,50000060,-46935781,16979032,21810888,-11830279,-7621578,4,4851989,0,0,45884455,-15361564,10,1818756,0,269555⟩ ⟨by decide,by decide,by decide,by rw[if_neg (by decide)];exact sharpF1665⟩
  norm_num[Line53.total,Line53.offset] at row
  simp only[Fee53] at fee
  rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.op1,b.r0,b.r1,b.r2,b.r3,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,dn,tn,un,bn,fee,band.zn,band.cap,band.cc,band.xx,mn,fine,row,cut]
  ·rw[max_eq_right cut] at fee
   linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.op1,b.r0,b.r1,b.r2,b.r3,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,dn,tn,un,bn,fee,band.zn,band.cap,band.cc,band.xx,mn,fine,row,cut]
 ·have row:=prices ⟨100000060,50119608,-47066892,19945580,19057293,-12087769,-5012128,3647399,8298933,0,0,3375228,-18162183,4036798,1851010,222092,672798⟩ ⟨by decide,by decide,by decide,by rw[if_neg (by decide)];exact sharpA1665⟩
  norm_num[Line53.total,Line53.offset] at row
  simp only[Fee53] at fee
  linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.op1,b.r0,b.r1,b.r2,b.r3,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,dn,tn,un,bn,fee,band.zn,band.cap,band.cc,band.xx,mn,fine,row]
 ·have row:=prices ⟨100000060,50593396,-47508511,18257455,21093296,-10649369,-11692563,3050144,2558962,0,0,11059955,-11660496,312948,1364796,197704,934717⟩ ⟨by decide,by decide,by decide,by rw[if_neg (by decide)];exact sharpP1665⟩
  norm_num[Line53.total,Line53.offset] at row
  simp only[Fee53] at fee
  rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.op1,b.r0,b.r1,b.r2,b.r3,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,dn,tn,un,bn,fee,band.zn,band.cap,band.cc,band.xx,mn,fine,row,cut]
  ·rw[max_eq_right cut] at fee
   linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.op1,b.r0,b.r1,b.r2,b.r3,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,dn,tn,un,bn,fee,band.zn,band.cap,band.cc,band.xx,mn,fine,row,cut]
