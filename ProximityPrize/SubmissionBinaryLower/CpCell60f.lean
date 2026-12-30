import ProximityPrize.SubmissionBinaryLower.CpTree60f
import ProximityPrize.SubmissionBinaryLower.CpPrior60
local notation "OB" a:arg => (by clear * - a;omega)
local notation "OA" => (by clear * - ;omega)
local notation "OC" a:arg b:arg => (by clear * - a b;omega)
local notation "OG" a:arg b:arg c:arg d:arg e:arg f:arg => (by clear * - a b c d e f;omega)
local notation "OF" a:arg b:arg c:arg d:arg e:arg => (by clear * - a b c d e;omega)
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
set_option maxRecDepth 9200
set_option maxHeartbeats 9828000
open ucs
variable {o g a h y m k Q l R T θ KI f d s KZ zd i e b H yy P v w:ℤ}
theorem Hgz (r:Cell .ea o g a h y m k Q l R T θ KI f d s KZ zd i e b H yy P v w) (pr:AHb .ea k l s a d o i b yy P R H T v):
 0<=ABY .ea k l s a d o (a%2) i b yy P R H T v w:=by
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
 obtain ⟨Sl,PZ,Oe,Rb,TM,dy⟩:=r.ze rfl
 obtain ⟨J,W,je,we,op⟩:=Amr r.raw rfl
 simp only[Tag.kM,AML.jJ] at op
 obtain ⟨previous,Ext,old₁,old₂⟩:=pr.2 rfl
 obtain ⟨pa,pc⟩:=old₁ true
 obtain ⟨pb,pd⟩:=old₁ false
 simp only[Tag.kM,score,ufZ,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 have pe:=old₂ (by simp[Tag.kM])
 simp only[Tag.kM,uey] at pe
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.AHq
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,⟨ng,nh,ni,nj,nk⟩⟩:=he
 subst zd
 clear * - eu ex ey ez hh je la na nb nc nd ne nf ng nh ni nj nk op pa pc pd pe previous r0 NG NZ OI OZ Nu OP LQ Oc Ot O6 Oo Pr PN VR UW PT r3 My TS NA Vg WK Sj XZ Rk RC Sl PZ Oe r5 r6 r7 r8 r9 red tr tu tv tw tx ty tz we yr0
 refine O4x (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (KZ:=KZ) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%4)) (rB:=((xr+uu)%4)) (rC:=((R-T+xr+uu)%4)) (rD:=((xr)%4)) (rE:=((-yy+g)%4)) (rF:=((yr)%4)) (rG:=((-yy+g+xr+yr)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
 .exact OC NZ r9
 .exact OC Nu LQ
 .exact OC Nu LQ
 .clear * - LQ PZ r6 r7;omega
 .exact OB UW
 .exact OB TS
 .exact OB OP
 .exact OB yr0
 .exact OB red
 .exact OB Oe
 .clear * - r0 OZ Nu LQ PZ r5 r6 r7;omega
 .clear * - r0 OZ Nu LQ PZ r5 r6 r7;omega
 .clear * - r0 OZ Nu LQ PZ r5 r6 r7;omega
 .exact OB Sj
 .exact OB XZ
 .exact OB Pr
 .clear * - LQ Oo PZ r7;omega
 .exact OG LQ Oo PZ r6 r7 r9
 .exact OC OI r8
 .clear * - NG OI r8 r9;omega
 .clear * - NG O6 r8 r9;omega
 .exact OC Ot r8
 .clear * - r0 LQ UW PT Sl PZ r7;omega
 .clear * - r0 VR r5;omega
 .clear * - LQ PN Sl;omega
 .exact OF LQ Oc Rk Sl r8
 .clear * - LQ Oc RC Sl;omega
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
 .exact OB la
 .exact OB la
 .exact OF ex ey je op we
 .exact OB previous
 .exact OB pa
 .exact OB pc
 .exact OB pd
 .exact OB pe
 .exact OG na nb nc nd ne nf
 .exact OG na nb nc nd ne nf
 .exact OF ex ey je op we
 .exact OG na nb nc nd ne nf
 .exact OG na nb nc nd ne nf
 .clear * - na nb nc nd ne nf ng;omega
 .exact OG na nb nc nd ne nf
 .exact OG na nb nc nd ne nf
 .clear * - na nb nc nd ne nf nj;omega
 .exact OG na nb nc nd ne nf
 .exact OG na nb nc nd ne nf
 .exact OG na nb nc nd ne nf
 .clear * - na nb nc nd ne nf nh;omega
 .exact OG na nb nc nd ne nf
 .exact OG na nb nc nd ne nf
 .clear * - na nb nc nd ne nf ni;omega
 .exact OG na nb nc nd ne nf
 .exact OG na nb nc nd ne nf
 .clear * - na nb nc nd ne nf nk;omega
 .exact OB ne
 .exact OF ex ey je op we
 .exact OA
 .exact OA
 .exact OB ne
 .exact OB nf
 .exact OB NA
 .exact OG ex ey je nf op we
 .exact OC nd ne
 .exact OA
 .exact OA
 .exact OA
 .exact OA
 .exact OA
 .exact OB nd
 .exact OG na nb nc nd ne nf
 .exact OF ex ey je op we
 .exact OG na nb nc nd ne nf
 .exact OG na nb nc nd ne nf
 .exact OC ex nc
 .exact OF ex ey je op we
 .exact OF ex ey je op we
 .exact OA
 .exact OA
 .exact OG na nb nc nd ne nf
 .exact OG na nb nc nd ne nf
 .exact OG na nb nc nd ne nf
 .exact OG na nb nc nd ne nf
 .exact OG na nb nc nd ne nf
 .exact OG na nb nc nd ne nf
 .exact OC nd nf
 .exact OF ex ey je op we
 .exact OA
 .exact OG na nb nc nd ne nf
 .exact OF ex ey je op we
 .exact OG na nb nc nd ne nf
 .exact OG na nb nc nd ne nf
 .exact OF ex ey je op we
 .exact OA
 .clear * - ex na nb nc nd ne nf;omega
 .exact OC ex nc
 .exact OG na nb nc nd ne nf
 .exact OG na nb nc nd ne nf
 .exact OG na nb nc nd ne nf
 .exact OA
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .exact OC ex nc
 .exact OG na nb nc nd ne nf
 .exact OG na nb nc nd ne nf
 .exact OG na nb nc nd ne nf
 .exact OG na nb nc nd ne nf
 .exact OB NA
 .exact OG na nb nc nd ne nf
 .exact OG na nb nc nd ne nf
 .exact OG na nb nc nd ne nf
 .exact OG na nb nc nd ne nf
 .exact OB nf
 .exact OC ne nf
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .exact OG ex ey je nd op we
 .exact OC nd nf
 .exact OF ex ey je op we
 .clear * - ex na nb nc nd ne nf;omega
 .exact OG na nb nc nd ne nf
 .exact OG na nb nc nd ne nf
 .exact OG na nb nc nd ne nf
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .exact OG na nb nc nd ne nf
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .exact OG na nb nc nd ne nf
 .exact OF ex ey je op we
 .exact OC ex nc
 .exact OG na nb nc nd ne nf
 .exact OA
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .exact OG na nb nc nd ne nf
 .exact OF ex ey je op we
 .exact OF ex ey je op we
 .exact OG na nb nc nd ne nf
 .exact OA
 .exact OG na nb nc nd ne nf
 .exact OG na nb nc nd ne nf
 .clear * - eu ne LQ My;omega
 .exact OA
 .exact OG ex ey je nd op we
 .exact OG na nb nc nd ne nf
 .exact OG na nb nc nd ne nf
 .exact OG ex ey je nf op we
 .exact OG na nb nc nd ne nf
 .clear * - na nb nc nd ne nf NA;omega
 .exact OG na nb nc nd ne nf
 .exact OG ex ey je op NA we
 .exact OG na nb nc nd ne nf
 .exact OG na nb nc nd ne nf
 .clear * - ex ey je nd nf op we;omega
 .exact OG na nb nc nd ne nf
 .exact OG na nb nc nd ne nf
 .exact OB nf
 .exact OG na nb nc nd ne nf
 .exact OG na nb nc nd ne nf
 .exact OG na nb nc nd ne nf
 .exact OG na nb nc nd ne nf
 .exact OF ex ey je op we
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .exact OB ne
 .exact OA
 .exact OG na nb nc nd ne nf
 .exact OG na nb nc nd ne nf
 .exact OC nd nf
 .exact OG na nb nc nd ne nf
 .exact OC ex nc
 .exact OF ex ey je op we
 .exact OC nd nf
 .clear * - eu ex ey je nd ne op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .exact OG ex ey je op NA we
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .exact OF ex ey je op we
 .exact OG na nb nc nd ne nf
 .exact OG na nb nc nd ne nf
 .clear * - ex na nb nc nd ne nf;omega
 .exact OF ex ey je op we
 .exact OB NA
 .clear * - nd ne nf;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .exact OG ex ey je nd op we
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .exact OG na nb nc nd ne nf
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .exact OG na nb nc nd ne nf
 .exact OG na nb nc nd ne nf
 .exact OF ex ey je op we
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .exact OG na nb nc nd ne nf
 .exact OG na nb nc nd ne nf
 .exact OG na nb nc nd ne nf
 .exact OG ex ey je nf op we
 .exact OF ex ey je op we
 .exact OG na nb nc nd ne nf
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .exact OG na nb nc nd ne nf
 .exact OC ne nf
 .exact OG ex ey je nf op we
 .exact OC ex nc
