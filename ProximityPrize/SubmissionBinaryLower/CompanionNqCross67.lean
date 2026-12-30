import ProximityPrize.SubmissionBinaryLower.CrossArithmeticNq67
import ProximityPrize.SubmissionBinaryLower.CpBoost62
local notation "OB" a:arg => (by clear * - a;omega)
local notation "OA" => (by clear * - ;omega)
local notation "OC" a:arg b:arg => (by clear * - a b;omega)
set_option Elab.async false
set_option linter.all false
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
variable {o g a h y m k Q l R T θ KI f d s KZ zd i e b H yy P v w MO:ℤ}
set_option maxHeartbeats 7000000 in
theorem M2q (r:Cell .nq o g a h y m k Q l R T θ KI f d s KZ zd i e b H yy P v w) (pr:AHb .nq k l s a d o i b yy P R H T v)
 (ZJ:ℤ) (AD2:0<=ZJ) (AFG:e=1→i=0->H=0->0<a->1<=ZJ)
 (AZS:d+2*min g KI<=P)
 (Bjx:e=1→i=0→a=1->h=0→m<=1):
 0<=5*k-3*l-6*s+4*a+3*o-4*(a%2)+20*i-1*b+6*P-4*R+2*H+4*w:=by
 have OD:=CdV r pr
 simp only[ABY] at OD
 have Od:=CqM r pr
 have r0:=r.data.site
 have r3:=r.bs
 have r5:=r.data.leading
 have r6:=r.data.middle
 have r7:=r.data.factor
 have r8:=r.data.tX
 have r9:=r.data.Sk
 have NG:=r.data.AD6
 have NZ:=r.data.oA
 have OI:=r.data.ADp
 have OZ:=r.data.source
 have Nu:=r.data.ABq
 have OP:=r.data.Px
 have LQ:=r.data.Zd
 have Oc:=r.data.ADu
 have Ot:=r.data.polar
 have O6:=r.data.AEc
 have PM:=r.data.AJY
 have Oo:=r.data.Uu
 have Pr:=r.data.mX
 have PN:=r.data.AFy
 have VR:=r.data.ALS
 have UW:=r.g0
 have Qo:=r.g1
 have PT:=r.node
 have My:=r.par
 have TS:=r.s0
 have NA:=r.ke
 have Vo:=r.Ov
 have Vg:=r.h0
 have WK:=r.hc
 have Sj:=r.tp
 have XZ:=r.ro
 have Tw:=r.one
 have Rk:=r.WW
 have RC:=r.AIl
 have tr:=r.tr
 have red:=r.red
 have yr0:=r.yr
 have hh:=r.hh
 have la:=r.ZU
 obtain ⟨Sl,PZ,Oe,Rb⟩:=r.nz rfl
 have nonzero:=pr.1 rfl
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.AHq
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨na,nb,⟨nc,nd,ne,nf,ng⟩⟩:=he
 refine S3P (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (w:=w) (g:=g) (e:=e) (m:=m) (KZ:=KZ) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (y:=y) (KI:=KI) (zd:=zd) (P:=P) (rA:=((xr+uu)%2)) (rB:=((xr)%2)) (rC:=((-yy+g)%2)) (rD:=((yr)%2)) (rE:=((-yy+g+xr+yr)%2)) (ZJ:=ZJ) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 .exact OB r0
 .exact OB r3
 .exact OB r0
 .exact OB r0
 .exact OB Vg
 .exact OB WK
 .exact OB hh
 .exact OB r5
 .exact OB r5
 .exact OA
 .exact OA
 .exact OB r9
 .exact OC NG r8
 .exact OB NZ
 .exact OC Nu LQ
 .exact OC Nu LQ
 .exact OB OZ
 .exact OB Qo
 .exact OC r6 r7
 .exact OB UW
 .exact OB TS
 .exact OB OP
 .exact OB yr0
 .exact OB Sl
 .exact OB PZ
 .exact OB Sj
 .exact OB XZ
 .exact OB Pr
 .clear * - Oo r6 r7 r9;omega
 .clear * - NG OI r8 r9;omega
 .clear * - NG O6 r8 r9;omega
 .exact OC LQ PN
 .clear * - LQ Oc Rk r8;omega
 .clear * - LQ Oc RC;omega
 .exact OB ex
 .exact OB ex
 .exact OB ey
 .exact OB ey
 .exact OB eu
 .exact OB eu
 .exact OB ez
 .exact OB tx
 .exact OB tw
 .exact OB nb
 .exact OB nonzero
 .exact OA
 .exact OB nb
 .exact OA
 .exact OA
 .exact OA
 .exact OB nd
 .exact OC LQ My
 .exact OA
 .exact OA
 .exact OA
 .clear * - eu ex na;omega
 .exact OA
 .exact OA
 .exact OA
 .exact OA
 .exact OA
 .exact OC ex Oe
 .exact OB Oe
 .exact OB NA
 .exact OB ex
 .exact OB OD
 .exact OB Od
 .clear * - VR NA r0 NZ;omega
 .exact OB r0
 .exact OC r3 r0
 .exact OC r3 r0
 .clear * - PT LQ r0;omega
 .clear * - PT LQ r0;omega
 .clear * - NA My LQ Oe na nb nc nd ne nf ng;omega
 .clear * - r0 r7 r6 r5 OZ;omega
 .clear * - Vo r0 r3 r5 NZ;omega
 .exact OB AZS
 .clear * - Bjx r0 r7;omega
 .exact OC Ot r8
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
