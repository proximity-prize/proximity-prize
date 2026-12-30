import ProximityPrize.SubmissionBinaryLower.CpTree60r
import ProximityPrize.SubmissionBinaryLower.CpPrior60
local notation "OB" a:arg => (by clear * - a;omega)
local notation "OA" => (by clear * - ;omega)
local notation "OC" a:arg b:arg => (by clear * - a b;omega)
local notation "OD" a:arg b:arg c:arg => (by clear * - a b c;omega)
local notation "OE" a:arg b:arg c:arg d:arg => (by clear * - a b c d;omega)
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
set_option maxRecDepth 9200
set_option maxHeartbeats 8190000
open ucs
variable {o g a h y m k Q l R T θ KI f d s KZ zd i e b H yy P v w:ℤ}
theorem D3X (r:Cell .nr o g a h y m k Q l R T θ KI f d s KZ zd i e b H yy P v w) (pr:AHb .nr k l s a d o i b yy P R H T v):
 0<=ABY .nr k l s a d o (a%2) i b yy P R H T v w:=by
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
 have A4I:=spec.quo rfl
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨na,nb,⟨nc,nd⟩⟩:=he
 clear * - eu ex A4I ey ez hh na nb nc nd nonzero r0 NG NZ OI OZ Nu OP LQ Oc Ot O6 Oo Pr PN VR UW Qo PT r3 My TS NA Vo Vg WK Sj XZ Tw Rk RC Sl PZ Oe Rb r5 r6 r7 r8 r9 red tr tu tv tw tx ty tz yr0
 suffices Drt:0<=4*k-l-5*s+a+d+2*o-(a%2)+16*i-3*b+4*yy-R+2*v+P by simp only[ABY];clear * - Drt;omega
 refine O45 (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (KZ:=KZ) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (y:=y) (KI:=KI) (zd:=zd) (P:=P) (rA:=((-yy+g)%2)) (rB:=((xr)%2)) (rC:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 .exact OB r0
 .exact OB r3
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
 .exact OC NZ r9
 .exact OC Nu LQ
 .exact OC Nu LQ
 .exact OB OZ
 .exact OB OZ
 .exact OB Qo
 .exact OC r6 r7
 .exact OB UW
 .exact OB TS
 .exact OB OP
 .exact OB yr0
 .exact OB red
 .exact OB Sl
 .exact OB PZ
 .exact OD Rb r7 r8
 .exact OB Sj
 .exact OB XZ
 .exact OB Pr
 .exact OC Oo r7
 .exact OE Oo r6 r7 r9
 .exact OC OI r8
 .exact OE NG OI r8 r9
 .exact OC O6 r8
 .exact OE NG O6 r8 r9
 .exact OC Ot r8
 .exact OE r0 LQ UW PT
 .exact OE r0 LQ Qo PT
 .exact OE r0 r3 Vo r5
 .exact OD r0 r3 Vo
 .clear * - r0 NZ r3 Tw r9;omega
 .exact OD r0 VR r5
 .exact OC LQ PN
 .exact OC LQ PN
 .exact OE LQ Oc Rk r8
 .exact OD LQ Oc RC
 .exact OC r8 tr
 .exact OB ex
 .exact OB ex
 .exact OB ey
 .exact OB ey
 .exact OB eu
 .exact OB eu
 .exact OB ez
 .exact OB ez
 .exact OB tx
 .exact OB ty
 .exact OB tz
 .exact OB tu
 .exact OB tv
 .exact OB tw
 .exact OB A4I
 .exact OB nc
 .exact OB nd
 .exact OB nonzero
 .exact OA
 .exact OA
 .exact OB A4I
 .exact OA
 .exact OA
 .exact OB nc
 .exact OA
 .exact OA
 .exact OB nd
 .exact OA
 .exact OE eu ex na nb
 .exact OB ex
 .exact OA
 .exact OB na
 .exact OB nb
 .exact OA
 .exact OA
 .exact OB nb
 .exact OD eu ex nb
 .exact OA
 .exact OA
 .exact OA
 .exact OA
 .exact OA
 .exact OA
 .exact OA
 .exact OB ex
 .exact OA
 .exact OA
 .exact OA
 .exact OA
 .exact OA
 .exact OA
 .exact OA
 .exact OD LQ My NA
 .exact OE eu ex na nb
 .exact OB na
 .exact OB Oe
 .exact OB nb
 .exact OA
 .clear * - eu ex nb LQ My;omega
 .clear * - eu ex nb LQ My;omega
 .exact OA
 .exact OE eu ex na nb
 .exact OC na NA
 .exact OB NA
 .exact OE eu ex na nb
 .exact OB NA
 .clear * - eu ex nb LQ My NA;omega
 .exact OB NA
 .exact OA
 .exact OA
 .exact OB ex
 .exact OA
 .exact OA
 .exact OA
 .exact OB ex
 .exact OB na
 .exact OC nb NA
 .exact OB nb
 .exact OA
 .exact OA
 .exact OB Oe
 .exact OB Oe
 .exact OD na nb Oe
 .exact OB Oe
 .exact OB na
 .exact OB Oe
 .exact OB na
 .exact OB Oe
 .exact OD eu ex nb
 .exact OA
 .exact OE eu ex na nb
 .exact OD na LQ My
 .exact OB NA
 .exact OA
 .exact OB ex
 .exact OB na
 .exact OB NA
 .exact OA
 .exact OB NA
 .exact OB NA
 .exact OA
 .exact OA
 .exact OD eu ex nb
 .exact OC ex nb
 .exact OD LQ My NA
 .exact OC ex nb
 .exact OA
 .exact OB ex
 .exact OB nb
 .exact OB Oe
 .clear * - eu ex nb LQ My;omega
 .exact OC nb Oe
 .exact OA
 .exact OD ex LQ My
 .exact OC na nb
 .exact OB nb
 .exact OA
 .exact OC ex nb
 .exact OB ex
 .exact OE eu ex na nb
 .exact OA
 .exact OA
 .exact OA
 .exact OC na Oe
 .exact OB nb
 .exact OA
 .exact OA
 .exact OA
 .exact OA
 .exact OE eu ex na nb
 .exact OA
 .exact OE eu ex na nb
 .exact OC nb NA
 .exact OE eu ex na nb
 .exact OC nb NA
 .exact OD eu ex nb
 .exact OA
 .exact OD eu ex nb
 .exact OB ex
 .exact OA
 .exact OB NA
 .exact OA
 .exact OB NA
 .exact OB NA
