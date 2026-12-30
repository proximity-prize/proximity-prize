import ProximityPrize.SubmissionBinaryLower.CpCell60a
import ProximityPrize.SubmissionBinaryLower.CpCell60f
import ProximityPrize.SubmissionBinaryLower.CpCell60i
import ProximityPrize.SubmissionBinaryLower.CpCell60k
import ProximityPrize.SubmissionBinaryLower.CpCell60q
import ProximityPrize.SubmissionBinaryLower.CpCell60r
local notation "OB" a:arg => (by clear * - a;omega)
local notation "OA" => (by clear * - ;omega)
local notation "OC" a:arg b:arg => (by clear * - a b;omega)
local notation "OE" a:arg b:arg c:arg d:arg => (by clear * - a b c d;omega)
local notation "OG" a:arg b:arg c:arg d:arg e:arg f:arg => (by clear * - a b c d e f;omega)
local notation "OH" a:arg b:arg c:arg d:arg e:arg f:arg g:arg => (by clear * - a b c d e f g;omega)
local notation "OD" a:arg b:arg c:arg => (by clear * - a b c;omega)
local notation "OF" a:arg b:arg c:arg d:arg e:arg => (by clear * - a b c d e;omega)
set_option Elab.async false
set_option linter.all false
section UnitCpCharge60
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
set_option maxRecDepth 9200
section
set_option maxHeartbeats 5880000
open ucs
variable {o g a h y m k Q l R T θ KI f d s KZ zd i e b H yy P v w:ℤ}
theorem Hg1 (r:Cell .hb o g a h y m k Q l R T θ KI f d s KZ zd i e b H yy P v w) (pr:AHb .hb k l s a d o i b yy P R H T v):
 0<=ABY .hb k l s a d o (a%2) i b yy P R H T v w:=by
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
 obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,ng,⟨nh,ni⟩⟩:=he
 subst zd
 clear * - eu ex ey ez hh je la na nb nc nd ne nf ng nh ni op pa pb pc pd pe previous r0 NG NZ OI OZ Nu OP LQ Oc Ot O6 Oo Pr PN VR UW PT r3 NA Vo Vg WK Sj XZ Tw Rk RC Sl PZ Oe TM r5 r6 r7 r8 r9 red tr tu tw ty tz we yr0
 refine O41 (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (KZ:=KZ) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%4)) (rB:=((xr)%4)) (rC:=((yr)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
 .exact OE LQ PZ r6 r7
 .exact OB UW
 .exact OB OP
 .exact OB yr0
 .exact OB red
 .exact OB Oe
 .exact OB TM
 .clear * - r0 OZ Nu LQ PZ r5 r6 r7;omega
 .clear * - r0 OZ Nu LQ PZ r5 r6 r7;omega
 .clear * - r0 OZ Nu LQ PZ r5 r6 r7;omega
 .exact OB Sj
 .exact OB XZ
 .exact OB Pr
 .exact OE LQ Oo PZ r7
 .exact OG LQ Oo PZ r6 r7 r9
 .exact OC OI r8
 .exact OE NG OI r8 r9
 .exact OC O6 r8
 .exact OE NG O6 r8 r9
 .exact OC Ot r8
 .exact OH r0 LQ UW PT Sl PZ r7
 .exact OE r0 r3 Vo r5
 .exact OD r0 r3 Vo
 .exact OF r0 NZ r3 Tw r9
 .exact OD r0 VR r5
 .exact OD LQ PN Sl
 .exact OD LQ PN Sl
 .exact OF LQ Oc Rk Sl r8
 .exact OE LQ Oc RC Sl
 .exact OC r8 tr
 .exact OB ex
 .exact OB ex
 .exact OB ey
 .exact OB ey
 .exact OB eu
 .exact OB eu
 .exact OB ez
 .exact OB ez
 .exact OB ty
 .exact OB tz
 .exact OB tu
 .exact OB tw
 .exact OB la
 .exact OB la
 .exact OF ex ey je op we
 .exact OH na nb nc nd ne nf nh
 .exact OH na nb nc nd ne nf ni
 .exact OB previous
 .exact OB pa
 .exact OB pb
 .exact OB pc
 .exact OB pd
 .exact OB pe
 .exact OG na nb nc nd ne nf
 .exact OG na nb nc nd ne nf
 .exact OF ex ey je op we
 .exact OG na nb nc nd ne nf
 .exact OG na nb nc nd ne nf
 .exact OH na nb nc nd ne nf nh
 .exact OG na nb nc nd ne nf
 .exact OG na nb nc nd ne nf
 .exact OH na nb nc nd ne nf ni
 .exact OF ex ey je op we
 .exact OC ne nf
 .exact OC ex nc
 .exact OA
 .exact OA
 .exact OA
 .exact OF ex ey je op we
 .exact OG na nb nc nd ne nf
 .exact OC ex nc
 .exact OB ne
 .exact OB nd
 .exact OB NA
 .exact OA
 .exact OA
 .exact OA
 .exact OA
 .exact OA
 .exact OA
 .exact OA
 .exact OC nd ne
 .exact OC ex nc
 .exact OH na nb nc nd ne nf ng
 .exact OG na nb nc nd ne nf
 .exact OG na nb nc nd ne nf
 .exact OH na nb nc nd ne nf ng
 .clear * - ex ey je na nb nc nd ne nf ng op we;omega
 .exact OG na nb nc nd ne nf
 .exact OB nf
 .clear * - ex ey je na nb nc nd ne nf ng op we;omega
 .exact OD ex nc nf
 .exact OF ex ey je op we
 .exact OB nf
 .exact OB nd
 .exact OG ex ey je op NA we
 .exact OG na nb nc nd ne nf
 .exact OG ex ey je nf op we
 .exact OA
 .exact OG na nb nc nd ne nf
 .exact OG ex ey je op NA we
 .exact OG na nb nc nd ne nf
 .exact OG na nb nc nd ne nf
 .exact OA
 .exact OG na nb nc nd ne nf
 .exact OG na nb nc nd ne nf
 .exact OH na nb nc nd ne nf ng
 .exact OG na nb nc nd ne nf
 .exact OC nf NA
 .exact OB nb
 .exact OF ex ey je op we
 .exact OG ex ey je op NA we
 .exact OG ex ey je nd op we
 .exact OH na nb nc nd ne nf ng
 .exact OB NA
 .exact OG na nb nc nd ne nf
 .exact OA
 .exact OF ex ey je op we
 .exact OG na nb nc nd ne nf
 .exact OG ex ey je nf op we
 .exact OG ex ey je nf op we
 .exact OH na nb nc nd ne nf ng
 .clear * - ex ey je na nb nc nd ne nf ng op we;omega
 .clear * - ex na nb nc nd ne nf ng;omega
end
section
set_option maxHeartbeats 4830000
open ucs
variable {o g a h y m k Q l R T θ KI f d s KZ zd i e b H yy P v w:ℤ}
theorem FLf (r:Cell .pb o g a h y m k Q l R T θ KI f d s KZ zd i e b H yy P v w) (pr:AHb .pb k l s a d o i b yy P R H T v):
 0<=ABY .pb k l s a d o (a%2) i b yy P R H T v w:=by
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
 obtain ⟨pb,pc⟩:=old₁ true
 obtain ⟨pa,pd⟩:=old₁ false
 simp only[Tag.kM,score,ufZ,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 have pe:=old₂ (by simp[Tag.kM])
 simp only[Tag.kM,uey] at pe
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.AHq
 have he:=spec.new
 simp only[Tag.extra] at he
 have na:=he
 subst zd
 clear * - eu ex ey ez hh je la na op pa pb pc pd pe previous r0 NG NZ OI OZ Nu OP LQ Ot O6 Oo Pr PN VR UW PT r3 My TS NA Vg WK Sj XZ Sl PZ Oe TM r5 r6 r7 r8 r9 red tr tv tw tx ty tz we yr0
 refine O4u (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (KZ:=KZ) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R+T)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
 .exact OE LQ PZ r6 r7
 .exact OB UW
 .exact OB TS
 .exact OB OP
 .exact OB yr0
 .exact OB red
 .exact OB Oe
 .exact OB TM
 .clear * - r0 OZ Nu LQ PZ r5 r6 r7;omega
 .clear * - r0 OZ Nu LQ PZ r5 r6 r7;omega
 .clear * - r0 OZ Nu LQ PZ r5 r6 r7;omega
 .exact OB Sj
 .exact OB XZ
 .exact OB Pr
 .exact OE LQ Oo PZ r7
 .exact OG LQ Oo PZ r6 r7 r9
 .exact OE NG OI r8 r9
 .exact OE NG O6 r8 r9
 .exact OC Ot r8
 .exact OH r0 LQ UW PT Sl PZ r7
 .exact OD r0 VR r5
 .exact OD LQ PN Sl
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
 .exact OB tv
 .exact OB tw
 .exact OB la
 .exact OF ex ey je op we
 .exact OB previous
 .exact OB pa
 .exact OB pb
 .exact OB pc
 .exact OB pd
 .exact OB pe
 .exact OA
 .exact OF ex ey je op we
 .exact OB na
 .exact OB NA
 .exact OD LQ My NA
 .exact OA
 .exact OD na LQ My
 .exact OA
 .exact OA
 .exact OA
 .exact OA
 .exact OB NA
 .exact OC na NA
 .exact OC na NA
 .exact OE eu na LQ My
 .exact OC eu na
 .exact OA
 .exact OA
 .exact OA
 .exact OC LQ My
 .exact OA
 .exact OA
 .exact OA
 .exact OA
 .exact OA
 .exact OB NA
 .exact OB na
 .exact OD LQ My NA
 .exact OC eu na
 .exact OC eu na
 .exact OA
 .exact OC LQ My
 .exact OC eu na
 .exact OC eu na
 .exact OA
 .exact OA
 .exact OC na NA
 .exact OA
 .exact OA
 .exact OA
 .exact OB NA
 .exact OC eu na
 .exact OC eu na
 .exact OA
 .exact OC eu na
 .exact OA
 .exact OC eu na
 .exact OC eu na
 .exact OB na
 .exact OB na
 .exact OE eu na LQ My
 .exact OA
 .exact OA
 .exact OC eu na
end
section
set_option maxHeartbeats 4032000
open ucs
variable {o g a h y m k Q l R T θ KI f d s KZ zd i e b H yy P v w:ℤ}
theorem Iyd (r:Cell .Aap o g a h y m k Q l R T θ KI f d s KZ zd i e b H yy P v w) (pr:AHb .Aap k l s a d o i b yy P R H T v):
 0<=ABY .Aap k l s a d o (a%2) i b yy P R H T v w:=by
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
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.AHq
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,ng,nh,ni,nj,nk⟩:=he
 subst zd
 clear * - eu ex ey ez hh na nb nc nd ne nf ng nh ni nj nk previous r0 NG NZ OI OZ Nu OP LQ Oc Ot O6 Oo PN VR UW PT r3 TS NA Vo Vg WK Sj Tw Rk RC Sl PZ Oe r5 r6 r7 r8 r9 red tr tw ty tz yr0
 refine O4z (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (w:=w) (g:=g) (e:=e) (m:=m) (KZ:=KZ) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((yr)%4)) (rB:=((xr)%4)) (rC:=((uu)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
 .exact OE LQ PZ r6 r7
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
 .exact OE LQ Oo PZ r7
 .exact OC OI r8
 .exact OE NG OI r8 r9
 .exact OE NG O6 r8 r9
 .exact OC Ot r8
 .exact OH r0 LQ UW PT Sl PZ r7
 .exact OE r0 r3 Vo r5
 .exact OD r0 r3 Vo
 .exact OF r0 NZ r3 Tw r9
 .exact OD r0 VR r5
 .exact OD LQ PN Sl
 .exact OD LQ PN Sl
 .exact OF LQ Oc Rk Sl r8
 .exact OE LQ Oc RC Sl
 .exact OC r8 tr
 .exact OB ex
 .exact OB ex
 .exact OB ey
 .exact OB ey
 .exact OB eu
 .exact OB eu
 .exact OB ez
 .exact OB ez
 .exact OB ty
 .exact OB tz
 .exact OB tw
 .exact OH na nb nc nd ne nf ni
 .exact OH na nb nc nd ne nf nj
 .exact OH na nb nc nd ne nf nk
 .exact OB previous
 .exact OG na nb nc nd ne nf
 .exact OH na nb nc nd ne nf ni
 .exact OG na nb nc nd ne nf
 .exact OH na nb nc nd ne nf nj
 .exact OG na nb nc nd ne nf
 .exact OH na nb nc nd ne nf nk
 .exact OB ne
 .exact OB nd
 .exact OH na nb nc nd ne nf nh
 .exact OH na nb nc nd ne nf ng
 .exact OA
 .exact OA
 .exact OA
 .exact OA
 .exact OA
 .exact OA
 .exact OB nf
 .exact OB ne
 .exact OG na nb nc nd ne nf
 .exact OA
 .exact OA
 .exact OA
 .exact OB NA
 .exact OA
 .exact OG na nb nc nd ne nf
 .exact OC ex nc
 .exact OA
 .exact OG na nb nc nd ne nf
 .exact OG na nb nc nd ne nf
 .exact OG na nb nc nd ne nf
 .exact OA
 .exact OB nc
 .exact OG na nb nc nd ne nf
 .exact OC nc NA
 .exact OE ex ey nc nd
 .exact OD ex nc nf
 .exact OH na nb nc nd ne nf ng
end
section
set_option maxHeartbeats 4494000
open ucs
variable {o g a h y m k Q l R T θ KI f d s KZ zd i e b H yy P v w:ℤ}
theorem PeK (r:Cell .qa o g a h y m k Q l R T θ KI f d s KZ zd i e b H yy P v w) (pr:AHb .qa k l s a d o i b yy P R H T v):
 0<=ABY .qa k l s a d o (a%2) i b yy P R H T v w:=by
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
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.AHq
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨na,nb,⟨nc,nd,ne,nf,ng⟩⟩:=he
 subst zd
 clear * - eu ex ey ez hh je la nb nd ne op previous r0 NG NZ OI OZ Nu OP LQ Ot O6 Oo PN UW PT r3 TS NA Vg WK Sj XZ Sl PZ Oe TM r5 r6 r7 r8 r9 tr tv tw tx ty tz we yr0
 refine O4v (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (w:=w) (g:=g) (e:=e) (m:=m) (KZ:=KZ) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%2)) (rB:=((xr+uu)%2)) (rC:=((xr)%2)) (rD:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
 .exact OB r9
 .exact OC NG r8
 .exact OB NZ
 .exact OC NZ r9
 .exact OC Nu LQ
 .exact OC Nu LQ
 .exact OE LQ PZ r6 r7
 .exact OB UW
 .exact OB TS
 .exact OB OP
 .exact OB yr0
 .exact OB Oe
 .exact OB TM
 .clear * - r0 OZ Nu LQ PZ r5 r6 r7;omega
 .clear * - r0 OZ Nu LQ PZ r5 r6 r7;omega
 .exact OB Sj
 .exact OB XZ
 .exact OE LQ Oo PZ r7
 .exact OG LQ Oo PZ r6 r7 r9
 .exact OC OI r8
 .exact OE NG OI r8 r9
 .exact OC O6 r8
 .exact OE NG O6 r8 r9
 .exact OC Ot r8
 .exact OH r0 LQ UW PT Sl PZ r7
 .exact OD LQ PN Sl
 .exact OD LQ PN Sl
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
 .exact OB tv
 .exact OB tw
 .exact OB la
 .exact OB la
 .exact OB la
 .exact OB nb
 .exact OB nd
 .exact OB previous
 .exact OA
 .exact OA
 .exact OA
 .exact OA
 .exact OB nb
 .exact OA
 .exact OA
 .exact OB nd
 .exact OA
 .exact OA
 .exact OB ne
 .exact OB NA
 .exact OF ex ey je op we
 .exact OA
 .exact OA
 .exact OA
 .exact OA
 .exact OA
 .exact OA
 .exact OA
 .exact OA
 .exact OA
 .exact OA
 .exact OA
 .exact OA
 .exact OA
 .exact OA
 .exact OB ex
 .exact OA
 .exact OB NA
 .exact OB NA
 .exact OA
 .exact OA
 .exact OF ex ey je op we
 .exact OB NA
 .exact OA
 .exact OA
 .exact OA
 .exact OA
 .exact OA
 .exact OA
 .exact OC eu ex
 .exact OG eu ex ey je op we
 .exact OG eu ex ey je op we
 .exact OA
 .exact OG eu ex ey je op we
 .exact OA
 .exact OB NA
 .exact OB NA
 .exact OA
end
section
set_option maxHeartbeats 3600000
open ucs
variable {o g a h y m k Q l R T θ KI f d s KZ zd i e b H yy P v w:ℤ}
section
theorem Hg0 (r:Cell .eb o g a h y m k Q l R T θ KI f d s KZ zd i e b H yy P v w) (pr:AHb .eb k l s a d o i b yy P R H T v):
 0<=ABY .eb k l s a d o (a%2) i b yy P R H T v w:=by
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
 obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,ng,nh,ni⟩:=he
 subst zd
 clear * - eu ex ey ez hh je na nb nc nd ne nf ng nh op pc pd pe previous r0 NG NZ OI OZ Nu OP LQ Oc Ot O6 Oo Pr PN UW PT r3 TS Vg WK Sj XZ Rk RC Sl PZ Oe TM r5 r6 r7 r8 r9 red tu tv tz we yr0
 refine O4y (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (KZ:=KZ) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
 .exact OB r9
 .exact OC NG r8
 .exact OB NZ
 .exact OC NZ r9
 .exact OC Nu LQ
 .exact OC Nu LQ
 .exact OE LQ PZ r6 r7
 .exact OB UW
 .exact OB TS
 .exact OB OP
 .exact OB yr0
 .exact OB red
 .exact OB Oe
 .exact OB TM
 .clear * - r0 OZ Nu LQ PZ r5 r6 r7;omega
 .clear * - r0 OZ Nu LQ PZ r5 r6 r7;omega
 .exact OB Sj
 .exact OB XZ
 .exact OB Pr
 .exact OE LQ Oo PZ r7
 .exact OC OI r8
 .exact OE NG OI r8 r9
 .exact OC O6 r8
 .exact OE NG O6 r8 r9
 .exact OC Ot r8
 .exact OH r0 LQ UW PT Sl PZ r7
 .exact OD LQ PN Sl
 .exact OF LQ Oc Rk Sl r8
 .exact OE LQ Oc RC Sl
 .exact OB ex
 .exact OB ex
 .exact OB ey
 .exact OB eu
 .exact OB eu
 .exact OB ez
 .exact OB ez
 .exact OB tz
 .exact OB tu
 .exact OB tv
 .exact OF ex ey je op we
 .exact OB previous
 .exact OB pc
 .exact OB pd
 .exact OB pe
 .exact OG na nb nc nd ne nf
 .exact OF ex ey je op we
 .exact OA
 .clear * - ex ey je na nb nc nd ne nf ng nh op we;omega
 .clear * - ex ey je na nb nc nd ne nf ng nh op we;omega
 .clear * - ex ey je na nb nc nd ne nf ng nh op we;omega
 .clear * - ex ey je na nb nc nd ne nf ng nh op we;omega
 .clear * - ex ey je na nb nc nd ne nf ng nh op we;omega
 .clear * - ex ey je na nb nc nd ne nf ng nh op we;omega
 .clear * - ex ey je na nb nc nd ne nf ng nh op we;omega
 .clear * - ex ey je na nb nc nd ne nf ng nh op we;omega
 .exact OA
 .exact OG na nb nc nd ne nf
 .clear * - ex ey je na nb nc nd ne nf ng nh op we;omega
 .clear * - ex ey je na nb nc nd ne nf ng nh op we;omega
 .clear * - ex ey je na nb nc nd ne nf ng nh op we;omega
 .clear * - ex ey je na nb nc nd ne nf ng nh op we;omega
 .clear * - ex ey je na nb nc nd ne nf ng nh op we;omega
 .clear * - ex ey je na nb nc nd ne nf ng nh op we;omega
 .clear * - ex ey je na nb nc nd ne nf ng nh op we;omega
 .clear * - ex ey je na nb nc nd ne nf ng nh op we;omega
end
section
theorem Dov (r:Cell .eight o g a h y m k Q l R T θ KI f d s KZ zd i e b H yy P v w) (pr:AHb .eight k l s a d o i b yy P R H T v):
 0<=ABY .eight k l s a d o (a%2) i b yy P R H T v w:=by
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
 have na:=he
 subst zd
 clear * - eu ex ey ez hh je la op pa pb pc pd pe previous r0 NG NZ OI OZ Nu OP LQ Oc Ot O6 Oo Pr PN UW PT r3 NA Vo Vg WK Sj XZ Tw Rk Sl PZ Oe TM r5 r6 r7 r8 r9 red tr tv we yr0
 suffices Drt:0<=7*k-l-7*s+2*a+3*d-o-(a%2)+23*i-8*b+R+H by simp only[ABY];clear * - Drt;omega
 refine O43 (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (g:=g) (e:=e) (m:=m) (KZ:=KZ) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
 .exact OE LQ PZ r6 r7
 .exact OB UW
 .exact OB OP
 .exact OB yr0
 .exact OB red
 .exact OB Oe
 .exact OB TM
 .clear * - r0 OZ Nu LQ PZ r5 r6 r7;omega
 .exact OB Sj
 .exact OB XZ
 .exact OB Pr
 .exact OE LQ Oo PZ r7
 .exact OG LQ Oo PZ r6 r7 r9
 .exact OC OI r8
 .exact OE NG OI r8 r9
 .exact OC O6 r8
 .exact OE NG O6 r8 r9
 .exact OC Ot r8
 .exact OH r0 LQ UW PT Sl PZ r7
 .exact OD r0 r3 Vo
 .exact OF r0 NZ r3 Tw r9
 .exact OD LQ PN Sl
 .exact OD LQ PN Sl
 .exact OF LQ Oc Rk Sl r8
 .exact OC r8 tr
 .exact OB ex
 .exact OB ex
 .exact OB ey
 .exact OB ey
 .exact OB eu
 .exact OB ez
 .exact OB tv
 .exact OB la
 .exact OB previous
 .exact OB pa
 .exact OB pd
 .exact OB pb
 .exact OB pc
 .exact OB pe
 .exact OB NA
 .exact OF ex ey je op we
 .exact OA
 .exact OA
 .exact OA
 .exact OA
 .exact OF ex ey je op we
 .exact OA
 .exact OF ex ey je op we
 .exact OF ex ey je op we
 .exact OG ex ey je op NA we
 .exact OG ex ey je op NA we
 .exact OG ex ey je op NA we
 .exact OF ex ey je op we
 .exact OF ex ey je op we
end
section
theorem Hgy (r:Cell .qb o g a h y m k Q l R T θ KI f d s KZ zd i e b H yy P v w) (pr:AHb .qb k l s a d o i b yy P R H T v):
 0<=ABY .qb k l s a d o (a%2) i b yy P R H T v w:=by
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
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.AHq
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨na,nb,⟨nc,nd⟩⟩:=he
 subst zd
 clear * - eu ex ey ez je la nc nd op pa pb previous r0 NG NZ OI OZ Nu OP LQ Oc Ot O6 Oo Pr PN UW PT r3 TS NA Vo Vg WK Sj RC Sl PZ Oe r5 r6 r7 r8 r9 red tr tu tw ty we yr0
 refine O4w (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (KZ:=KZ) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rB:=((xr)%2)) (rC:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 .exact OB r0
 .exact OB r3
 .exact OB r0
 .exact OB r0
 .exact OB Vg
 .exact OB WK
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
 .exact OE LQ PZ r6 r7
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
 .exact OB Pr
 .exact OE LQ Oo PZ r7
 .exact OE NG OI r8 r9
 .exact OE NG O6 r8 r9
 .exact OC Ot r8
 .exact OH r0 LQ UW PT Sl PZ r7
 .exact OE r0 r3 Vo r5
 .exact OD r0 r3 Vo
 .exact OD LQ PN Sl
 .exact OE LQ Oc RC Sl
 .exact OC r8 tr
 .exact OB ex
 .exact OB ex
 .exact OB ey
 .exact OB ey
 .exact OB eu
 .exact OB eu
 .exact OB ez
 .exact OB ez
 .exact OB ty
 .exact OB tu
 .exact OB tw
 .exact OB la
 .exact OF ex ey je op we
 .exact OB nc
 .exact OB nd
 .exact OB previous
 .exact OB pa
 .exact OB pb
 .exact OA
 .exact OA
 .exact OB nc
 .exact OA
 .exact OA
 .exact OB NA
 .exact OA
 .exact OF ex ey je op we
 .exact OA
 .exact OA
 .exact OA
 .exact OA
 .exact OA
 .exact OA
 .exact OA
 .exact OA
 .exact OA
 .exact OB ex
 .exact OB ex
 .exact OB ex
 .exact OB ex
 .exact OA
 .exact OB ex
end
end
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
set_option maxRecDepth 6400
set_option maxHeartbeats 1700000
open ucs
variable {o g a h y m k Q l R T θ KI f d s KZ zd i e b H yy P v w:ℤ}
section
set_option maxHeartbeats 3900000 in
theorem PeL (r:Cell .lg o g a h y m k Q l R T θ KI f d s KZ zd i e b H yy P v w):
 0<=ABY .lg k l s a d o (a%2) i b yy P R H T v w:=by
 simp only[ABY]
 have r0:=r.data.site
 have r3:=r.bs
 have r5:=r.data.leading
 have r6:=r.data.middle
 have r7:=r.data.factor
 have r8:=r.data.tX
 have r9:=r.data.Sk
 have NZ:=r.data.oA
 have OI:=r.data.ADp
 have OP:=r.data.Px
 have Oo:=r.data.Uu
 have PN:=r.data.AFy
 have UW:=r.g0
 have PT:=r.node
 have My:=r.par
 have NA:=r.ke
 have Vg:=r.h0
 have Sj:=r.tp
 have XZ:=r.ro
 obtain ⟨Sl,PZ,Oe,Rb,TM,dy⟩:=r.ze rfl
 obtain ⟨J,W,St,Sx,op⟩:=Amr r.raw rfl
 simp only[Tag.kM,AML.jJ] at op
 obtain ⟨r50,r51,ZM⟩:=op
 have r53:=r.tr
 have Yh:=r.hh
 subst zd
 clear * - r0 NZ OI OP Oo PN UW PT r3 My NA Vg Sj XZ PZ Oe St Sx r5 r51 ZM r53 Yh r6 r7 r8 r9
 grind (liaSteps:=96471) (splits:=44) -ring
end
section
theorem PeM (r:Cell .np o g a h y m k Q l R T θ KI f d s KZ zd i e b H yy P v w):
 0<=ABY .np k l s a d o (a%2) i b yy P R H T v w:=by
 simp only[ABY]
 have r0:=r.data.site
 have r6:=r.data.middle
 have r7:=r.data.factor
 have r8:=r.data.tX
 have r9:=r.data.Sk
 have NG:=r.data.AD6
 have OI:=r.data.ADp
 have OZ:=r.data.source
 have Nu:=r.data.ABq
 have LQ:=r.data.Zd
 have Oo:=r.data.Uu
 have Pr:=r.data.mX
 have Sj:=r.tp
 have XZ:=r.ro
 obtain ⟨Sl,PZ,Oe,Rb⟩:=r.nz rfl
 have TM:=r.tr
 have St:=r.hh
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,t1,t2,spec⟩:=r.raw.AHq
 have A4I:=spec.prod rfl
 clear * - ex A4I r0 NG OI OZ Nu LQ Oo Pr Sj XZ Sl PZ Oe Rb TM St r6 r7 r8 r9
 grind -ring
end
section
theorem Iyf (r:Cell .ns o g a h y m k Q l R T θ KI f d s KZ zd i e b H yy P v w):
 0<=ABY .ns k l s a d o (a%2) i b yy P R H T v w:=by
 simp only[ABY]
 have r3:=r.bs
 have r5:=r.data.leading
 have r6:=r.data.middle
 have r8:=r.data.tX
 have r9:=r.data.Sk
 have NG:=r.data.AD6
 have NZ:=r.data.oA
 have OI:=r.data.ADp
 have LQ:=r.data.Zd
 have Ot:=r.data.polar
 have My:=r.par
 obtain ⟨Sl,PZ,Oe,Rb⟩:=r.nz rfl
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,t1,t2,spec⟩:=r.raw.AHq
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨hg,hh,hx,hy,hu,hz⟩:=he
 clear * - ex hg hh hu hx hy hz NG NZ OI LQ Ot r3 My PZ Rb r5 r6 r8 r9
 grind -ring
end
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
theorem charge {c:Tag} {o g a h y m k Q l R T θ KI f d s KZ zd i e b H yy P v w:ℤ} (r:Cell c o g a h y m k Q l R T θ KI f d s KZ zd i e b H yy P v w)
 (p:AHb c k l s a d o i b yy P R H T v):0<=ABY c k l s a d o (a%2) i b yy P R H T v w:=by
 cases c with
 | pa=>exact PeJ r p
 | pb=>exact FLf r p
 | qa=>exact PeK r p
 | qb=>exact Hgy r p
 | lg=>exact PeL r
 | ea=>exact Hgz r p
 | eb=>exact Hg0 r p
 | Aap=>exact Iyd r p
 | ha=>exact Iye r p
 | hb=>exact Hg1 r p
 | four=>exact Hg2 r p
 | eight=>exact Dov r p
 | np=>exact PeM r
 | nq=>exact CdV r p
 | nr=>exact D3X r p
 | ns=>exact Iyf r
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end UnitCpCharge60
section UnitCpTotal60
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
section
open Polynomial ubl ubY ucB ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
open ucs
set_option maxHeartbeats 1800000
set_option maxRecDepth 6400
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation "∂" => Ou
local notation "deg" => Mb
attribute [local irreducible] LY
private theorem Dtb (p:K[X]) (pn:p≠0):KT p≠0:=
 fun z=>pn ((IsFractionRing.injective K[X] E) (by simpa [KT] using z))
variable {D:Mt} {s:Ra D} {p q:K[X]} {R T:E} {r:K[X]}
 {A:Ym s p q R T} {c:Tag} {v w:G}
theorem SLS (A:Ym s p q R T) (bn:D.gj 1≠0):
 4*(height A+(A.Ow.den.natDegree:ℤ))<=((D.gj 2).natDegree:ℤ)+(((D.gj 1).natDegree:ℤ)-2097152)-
  2*deg A.Ow.next:=by
 have Mn:LY≠0:=by
  intro z
  have d:=udu
  rw[z,natDegree_zero] at d
  omega
 have Yne:KT A.Y≠0:=
  Dtb _ (uic (c:=C A.eta) A.Ow.coprime).ne_zero
 have fac:udN D=A.Ow.next^2*KT A.Y:=A.Ow.factor
 have degree:=congrArg Mb fac
 unfold udN at degree
 rw[ufz (Dtb _ (mul_ne_zero D.ucc bn)) (Dtb _ Mn),
   uc8 (pow_ne_zero 2 A.Ow.next_ne) Yne,udA A.Ow.next_ne,
   AAJ,AAJ,AAJ,
   natDegree_mul D.ucc bn,udu] at degree
 have Opx:4*max A.Ow.num.natDegree A.Ow.den.natDegree<=A.Y.natDegree:=
  HC2 (C A.eta) A.Ow.num A.Ow.den (natDegree_C _) A.Ow.ASI
 unfold height
 omega
private theorem G2l (A:Ym s p q R T):524288<=A.nu.natDegree:=by
 let U:=((Polynomial.X:K[X])+(C A.eta)^2*Polynomial.X^2)
 have right:((C A.gamma)^4*U).natDegree<=2:=by
  have t:U.natDegree<=2:=by
   have a:=natDegree_add_le (Polynomial.X:K[X]) ((C A.eta)^2*Polynomial.X^2)
   have b:=natDegree_mul_le (p:=(C A.eta)^2) (q:=(Polynomial.X:K[X])^2)
   simp only[natDegree_pow,natDegree_C,natDegree_X,mul_zero,zero_add,mul_one] at a b
   exact a.trans (max_le (by decide) b)
  have d:=natDegree_mul_le (p:=(C A.gamma)^4) (q:=U)
  rw[natDegree_pow,natDegree_C,mul_zero,zero_add] at d
  exact d.trans t
 have form:LY=A.nu^4+(C A.gamma)^4*U:=A.loc
 have d:=natDegree_add_le (A.nu^4) ((C A.gamma)^4*U)
 rw[<-form,udu,natDegree_pow] at d
 omega
theorem O0l (A:Ym s p q R T) (Rn:R≠0) (Tn:T≠0)
  (norm:(D.f1.map KT).eval (iV s)/KT (D.gj 2)=
   (KT LY)^3*R^4+(KT LY)^4*T^4)
  (ZU:Ym.Aaa D s-2097152<4*Mb R)
  (ts:Mb T+524288<=Mb R):
  deg R=deg T+524288:=by
 have pair:=A.u2l Tn norm
 have GTZ:A.nu.natDegree=524288:=by
  have hb:=G2l A
  let U:=((Polynomial.X:K[X])+(C A.eta)^2*Polynomial.X^2)
  have right:((C A.gamma)^4*U).natDegree<=2:=by
   have t:U.natDegree<=2:=by
    have a:=natDegree_add_le (Polynomial.X:K[X]) ((C A.eta)^2*Polynomial.X^2)
    have b:=natDegree_mul_le (p:=(C A.eta)^2) (q:=(Polynomial.X:K[X])^2)
    simp only[natDegree_pow,natDegree_C,natDegree_X,mul_zero,zero_add,mul_one] at a b
    exact a.trans (max_le (by decide) b)
   have d:=natDegree_mul_le (p:=(C A.gamma)^4) (q:=U)
   rw[natDegree_pow,natDegree_C,mul_zero,zero_add] at d
   exact d.trans t
  have form:LY=A.nu^4+(C A.gamma)^4*U:=A.loc
  have hi:((C A.gamma)^4*U).natDegree<(A.nu^4).natDegree:=by rw[natDegree_pow];omega
  have d:=natDegree_add_eq_left_of_natDegree_lt hi
  rw[<-form,udu,natDegree_pow] at d
  omega
 have nn:KT A.nu≠0:=by
  intro z
  have nu:A.nu=0:=(IsFractionRing.injective K[X] E) (by simpa [KT] using z)
  rw[nu,natDegree_zero] at GTZ
  omega
 have lo:Mb R<=Mb T+524288:=by
  by_contra! h
  have hi:Mb (KT A.nu*T)<Mb R:=by
   rw[uc8 nn Tn,AAJ,GTZ]
   omega
  obtain ⟨un,eq⟩:=usV (mul_ne_zero nn Tn) Rn hi
  rw[add_comm] at un eq
  have low:=pair.2.resolve_left un
  omega
 exact le_antisymm lo ts
theorem M1W
  (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q)
  (hp:A.P=0):height A=(max B.num.natDegree B.den.natDegree:ℤ)-A.Ow.den.natDegree:=by
 obtain ⟨u,un,hd,hn,_⟩:=A.u1t B hp
 have mult (p:K[X]):(C u*p).natDegree=p.natDegree:=by
  by_cases h:p=0
  .rw[h,mul_zero]
  rw[natDegree_mul (C_ne_zero.mpr un) h,natDegree_C,zero_add]
 rw[hd,hn,mult,mult]
 rfl
theorem Pass.yL (j:Pass A r c v w)
  (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q):
 A.P=0->v≠0/\
   Mb v<=c.kM.Kw ((Ym.Aaa D s-2097152)/2+2*Mb T)
    ((max B.num.natDegree B.den.natDegree:ℤ)-A.Ow.den.natDegree) (Mb R)/\
   ∀ x:L,
    let o:=ord x (ext A.Ow.next)
    let l:= -ord x (ext (ud5 s q r))
    let a:=ord x (ext (KT (D.gj 2)))
    let g:=ord x (ext (KT A.G))
    let z:=ord x (ext (KT B.den))
    let H:=ord x (ext (udG p q r))
    ∃ J W:ℤ,2*J=o-l+2*z-2*a/\2*W=H-2*a/\
     c.kM.jJ (g-z) J W (ord x (ext R)) (ord x (ext T)) (ord x v):=by
 intro hp
 refine ⟨j.vn,by rw[<-M1W B hp];exact j.vc,?_⟩
 intro x
 obtain ⟨u,un,hd,_⟩:=A.u1t B hp
 have eq:ord x (ext (KT B.den))=ord x (ext (KT A.Ow.den)):=by
  rw[hd,map_mul,map_mul,Tp x ((_root_.map_ne_zero ext).mpr (Dtb _ (C_ne_zero.mpr un)))
   ((_root_.map_ne_zero ext).mpr (Dtb _ A.Ow.ASI)),uiZ,zero_add]
 dsimp only
 rw[eq]
 exact Amr (j.AGx x) (j.oY.mpr hp)
theorem Rt1 (A:Ym s p q R T)
  (p0:s.P0≠0) (qn:q≠0) (r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (norm:(D.f1.map KT).eval (iV s)/KT (D.gj 2)=
   (KT LY)^3*R^4+(KT LY)^4*T^4) (o:ℤ)
  (fo:o=deg A.Ow.next+2*(A.Ow.den.natDegree:ℤ))
  (dq:(q.natDegree:ℤ)=1048576+o):
  2*distance A=deg (KT q*ud5 s q r)-2*o:=by
 have pn:=A.EYc r p0 p2 q2 r2 norm
 have un:=ukT s p0 q r q2 r2
 rw[uc8 (Dtb _ qn) un,AAJ,A.Dzf r p2 q2 r2 norm,
   uc8 A.Ow.next_ne (pow_ne_zero 2 pn),udA pn]
 unfold distance
 omega
end
section
open Polynomial ubl ubY ucB
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ucs
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 4900
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
private theorem nz (p:K[X]) (pn:p≠0):KT p≠0:=
 fun z=>pn ((IsFractionRing.injective K[X] E) (by simpa [KT] using z))
attribute [local irreducible] LY
private noncomputable def support (u:G):Finset L:=
 (ratModel u).num.roots.toFinset∪(ratModel u).denom.roots.toFinset
private theorem ujZ (u:E) (un:u≠0) (s:Finset L) (h:support (ext u)⊆s):
  (∑ x∈s,ord x (ext u))=Mb u:=by
 rw[ujp _ _ (Finset.subset_union_left.trans h) (Finset.subset_union_right.trans h)]
 exact uec jK u un
theorem collect {D:Mt} {s:Ra D}
  {p q:K[X]} {R T:E} (A:Ym s p q R T)
  (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q)
  (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0) (r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Rn:R≠0) (Tn:T≠0) (Φn:A.Akq B≠0)
  (norm:(D.f1.map KT).eval (iV s)/KT (D.gj 2)=
   (KT LY)^3*R^4+(KT LY)^4*T^4)
  (width:D.Mg+1-5*wY+2*(D.n0+D.n1)<531403)
  (Kw:∀ i,D.k i<=3)
  (ADn:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  {c:Tag} {v w:G} (j:Pass A r c v w):
  let k:=Mb (udG p q r)-4*(D.n3:ℤ)
  let l:= -Mb (ud5 s q r)
  let Qw:ℤ:=A.secondPhiPoleDegree B
  let i:ℤ:=(D.n0+D.n1:ℕ)
  let a:ℤ:=(D.gj 2).natDegree
  let d:=Mb B.next
  let o:=Mb A.Ow.next
  let b:ℤ:=D.n1
  let z:ℤ:=(uby.Px (D.gj 2)).natDegree
  let y:ℤ:=A.Ow.den.natDegree
  0<=ABY c k l Qw a d o z i b y (Mb A.P) (Mb R) D.n3 (Mb T)
   (c.kM.Kw ((Ym.Aaa D s-2097152)/2+2*Mb T) (height A) (Mb R))
   (BEt c (c.limit (Ym.Aaa D s) (distance A) (height A))
    (a+2*Mb R-(k+4*(D.n3:ℤ))/2) (height A+Mb R-distance A)):=by
 let k:=udG p q r
 let u:=ud5 s q r
 let a:=KT (D.gj 2)
 let Φ:=ext (A.Akq B)
 let pΦ:=(ratModel Φ).denom.roots.toFinset
 let Ay0:=support (ext k)∪support (ext u)
 let BB2:=support (ext B.next)∪(support (ext A.P)∪support (ext a))
 let ADK:=((D.gj 2).map jK).roots.toFinset
 let CNN:=(pΦ∪uil D)∪((ui8 D∪ADK)∪support (ext A.Ow.next))
 let den:=KT A.Ow.den
 let Cdi:=support (ext den)∪(support v∪((support (ext R)∪support (ext T))∪support w))
 let set:=(Ay0∪BB2)∪(CNN∪Cdi)
 have ck:support (ext k)⊆set:=
  Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)
 have cu:support (ext u)⊆set:=
  Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left)
 have cf:support (ext B.next)⊆set:=
  Finset.subset_union_left.trans (Finset.subset_union_right.trans Finset.subset_union_left)
 have cp:support (ext A.P)⊆set:=Finset.subset_union_left.trans
  (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_left))
 have ca:support (ext a)⊆set:=Finset.subset_union_right.trans
  (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_left))
 have AtV:CNN⊆set:=Finset.subset_union_left.trans Finset.subset_union_right
 have BgG:Cdi⊆set:=Finset.subset_union_right.trans Finset.subset_union_right
 have cd:support (ext den)⊆set:=Finset.subset_union_left.trans BgG
 have cv:support v⊆set:=Finset.subset_union_left.trans (Finset.subset_union_right.trans BgG)
 have crt:support (ext R)∪support (ext T)⊆set:=
  Finset.subset_union_left.trans (Finset.subset_union_right.trans (Finset.subset_union_right.trans BgG))
 have cw:support w⊆set:=
  Finset.subset_union_right.trans (Finset.subset_union_right.trans (Finset.subset_union_right.trans BgG))
 have cr:support (ext R)⊆set:=Finset.subset_union_left.trans crt
 have tsT:=ujZ T Tn set (Finset.subset_union_right.trans crt)
 have rs:=ujZ R Rn set cr
 have ct:pΦ⊆set:=Finset.subset_union_left.trans (Finset.subset_union_left.trans AtV)
 have cc:uil D⊆set:=Finset.subset_union_right.trans (Finset.subset_union_left.trans AtV)
 have co:ui8 D∪ADK⊆set:=Finset.subset_union_left.trans (Finset.subset_union_right.trans AtV)
 have cl:support (ext A.Ow.next)⊆set:=Finset.subset_union_right.trans (Finset.subset_union_right.trans AtV)
 have ks:=ujZ k (ukF s p q r p2 q2 r2) set ck
 have us:=ujZ u (ukT s p0 q r q2 r2) set cu
 have fs:=ujZ B.next B.next_ne set cf
 have ts:=uxK Φ set ct
 have three:=uo9 D Kw set cc
 have slots:=umP D set
 have Ay7:=ujZ a (nz _ D.ucc) set ca
 have BbB:(∑ x∈set,ord x (ext a))=((D.gj 2).natDegree:ℤ):=by
  dsimp only[a] at Ay7
  rw[AAJ] at Ay7
  exact Ay7
 let z:ℤ:=(uby.Px (D.gj 2)).natDegree
 let odd (x:L):=ord x (ext a)%2
 have Ar7:(∑ x∈set,odd x)=z:=by
  have h:=unq jK (D.gj 2) D.ucc set
   (Finset.subset_union_right.trans co)
  unfold z
  rw[h,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only[odd,a]
  rw[ucj];omega
 let b:=uem D
 have bs:(∑ x∈set,b x)=(D.n1:ℤ):=urE D set (Finset.subset_union_left.trans co)
 have ls:=ujZ A.Ow.next A.Ow.next_ne _ cl
 let Qw (x:L):=((-ord x Φ).toNat:ℤ)
 have zs:(∑ x∈set,Qw x)=((A.secondPhiPoleDegree B):ℤ):=by
  dsimp only[Qw]
  rw[<-Nat.cast_sum,ts]
  rfl
 have pn (x:L):Qw x=max 0 (-ord x Φ):=by dsimp only[Qw];omega
 let val (x:L):=ord x (ext k)-4*udQ D x
 have vs:(∑ x∈set,val x)=Mb k-4*(D.n3:ℤ):=by
  dsimp only[val]
  rw[Finset.sum_sub_distrib,<-Finset.mul_sum,ks,three]
 have ds:(∑ x∈set,ord x (ext den))=(A.Ow.den.natDegree:ℤ):=by
  have h:=ujZ den (nz _ A.Ow.ASI) set cd
  dsimp only[den] at h
  rwa [AAJ] at h
 have dv:(∑ x∈set,ord x v)=Mb v:=
  ujp v set (Finset.subset_union_left.trans cv) (Finset.subset_union_right.trans cv)
 have dw:(∑ x∈set,ord x w)=Mb w:=
  ujp w set (Finset.subset_union_left.trans cw) (Finset.subset_union_right.trans cw)
 have ps:(∑ x∈set,ord x (ext A.P))=Mb A.P:=by
  by_cases h:A.P=0
  .rw[ujp _ _ (Finset.subset_union_left.trans cp) (Finset.subset_union_right.trans cp),
     h,map_zero]
   simp[Mb]
  exact ujZ A.P h set cp
 have row (x:L) (_:x∈set):
   0<=ABY c (val x) (-ord x (ext u)) (Qw x) (ord x (ext a)) (ord x (ext B.next))
    (ord x (ext A.Ow.next)) (odd x) (oM D x) (b x) (ord x (ext den))
    (ord x (ext A.P)) (ord x (ext R)) (udQ D x) (ord x (ext T)) (ord x v) (ord x w):=by
  obtain ⟨e,m,KZ,Bmq⟩:=site A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width Kw ADn x j
  rw[pn]
  exact charge Bmq (AAo A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width Kw ADn x j)
 have cost:=Finset.sum_nonneg row
 have form:=SKs c set val (fun x=> -ord x (ext u)) Qw (fun x=>ord x (ext a))
    (fun x=>ord x (ext B.next)) (fun x=>ord x (ext A.Ow.next)) odd (oM D) b
    (fun x=>ord x (ext den)) (fun x=>ord x (ext A.P)) (fun x=>ord x (ext R)) (udQ D)
    (fun x=>ord x (ext T)) (fun x=>ord x v) (fun x=>ord x w)
 rw[form,vs,Finset.sum_neg_distrib,us,zs,BbB,fs,ls,Ar7,bs,ds,ps,rs,three,tsT,dv,dw] at cost
 exact SKr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cost slots j.vc (by simpa only[sub_add_cancel] using j.FVz)
end
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end UnitCpTotal60
