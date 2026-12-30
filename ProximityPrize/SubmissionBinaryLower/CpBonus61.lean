import ProximityPrize.SubmissionBinaryLower.BonusArithmeticG61
import ProximityPrize.SubmissionBinaryLower.CpTotal60
local notation "OB" a:arg => (by clear * - a;omega)
local notation "OC" a:arg b:arg => (by clear * - a b;omega)
local notation "OE" a:arg b:arg c:arg d:arg => (by clear * - a b c d;omega)
local notation "OD" a:arg b:arg c:arg => (by clear * - a b c;omega)
local notation "OG" a:arg b:arg c:arg d:arg e:arg f:arg => (by clear * - a b c d e f;omega)
local notation "OA" => (by clear * - ;omega)
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
section
set_option maxRecDepth 9200
set_option maxHeartbeats 1800000
def ue7 (c:Tag) (k l s a d o z i b yy P R H T v w:ℤ):ℤ:=match c with
 | .eb=>253*k-254*s+260*a-180*d+234*o+180*z+660*i-240*b+50*yy-100*H+100*v
 | .ha=>46*k-28*l-20*s+20*a+40*d-20*o-8*z+148*i+74*yy-8*R+16*H+37*v+16*w
 | .nr=>4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy)
 | _=>ABY c k l s a d o z i b yy P R H T v w
end
section
set_option maxRecDepth 9200
set_option maxHeartbeats 1800000
open ucs
variable {o g a h y m k Q l R T θ KI f d s KZ zd i e b H yy P v w:ℤ}
theorem Msd (r:Cell .eb o g a h y m k Q l R T θ KI f d s KZ zd i e b H yy P v w)
    (pr:AHb .eb k l s a d o i b yy P R H T v):
    0<=ue7 .eb k l s a d o (a%2) i b yy P R H T v w:=by
  have r0:=r.data.site;have r3:=r.bs;have r5:=r.data.leading;have r6:=r.data.middle
  have r7:=r.data.factor;have r8:=r.data.tX;have r9:=r.data.Sk;have NG:=r.data.AD6
  have NZ:=r.data.oA;have OI:=r.data.ADp;have OZ:=r.data.source;have Nu:=r.data.ABq
  have OP:=r.data.Px;have LQ:=r.data.Zd;have Oc:=r.data.ADu;have Ot:=r.data.polar
  have O6:=r.data.AEc;have Oo:=r.data.Uu;have Pr:=r.data.mX;have PN:=r.data.AFy
  have UW:=r.g0;have PT:=r.node;have TS:=r.s0;have NA:=r.ke
  have Vo:=r.Ov;have Vg:=r.h0;have WK:=r.hc;have Sj:=r.tp
  have XZ:=r.ro;have Tw:=r.one;have Rk:=r.WW;have RC:=r.AIl
  have red:=r.red;have yr0:=r.yr;have hh:=r.hh;have la:=r.ZU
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
  change 0<=253*k-254*s+260*a-180*d+234*o+180*(a%2)+660*i-240*b+50*yy-100*H+100*v
  refine S7Z (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (KZ:=KZ) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  .exact OB r0
  .exact OB r0
  .exact OB Vg
  .exact OB WK
  .exact OB hh
  .exact OB r5
  .exact OB r5
  .exact OB r9
  .exact OC NG r8
  .exact OB NZ
  .exact OC Nu LQ
  .exact OC Nu LQ
  .exact OE LQ PZ r6 r7
  .exact OB UW
  .exact OB TS
  .exact OB OP
  .exact OB red
  .exact OB Oe
  .exact OB TM
  .clear * - r0 OZ Nu LQ PZ r5 r6 r7;omega
  .clear * - r0 OZ Nu LQ PZ r5 r6 r7;omega
  .exact OB Sj
  .exact OB Pr
  .exact OE LQ Oo PZ r7
  .exact OC OI r8
  .exact OE NG OI r8 r9
  .exact OE NG O6 r8 r9
  .exact OC Ot r8
  .clear * - r0 LQ UW PT Sl PZ r7;omega
  .exact OD LQ PN Sl
  .clear * - LQ Oc Rk Sl r8;omega
  .exact OE LQ Oc RC Sl
  .exact OB ex
  .exact OB ex
  .exact OB ey
  .exact OB eu
  .exact OB ez
  .exact OB tz
  .exact OB tv
  .clear * - ex ey je op we;omega
  .exact OB previous
  .exact OB pc
  .exact OB pd
  .exact OB pe
  .exact OG na nb nc nd ne nf
  .clear * - ex ey je op we;omega
  .exact OA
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
  .exact OA
  .exact OB r3
  .exact OB r0
  .exact OA
  .exact OE r0 r3 Vo r5
  .clear * - la;obtain h|h:=le_total (yy+R) (g+T);{ left;rw[min_eq_left h] at la;omega };{ right;rw[min_eq_right h] at la;omega }
  .clear * - la;obtain h|h:=le_total (yy+R) (g+T);{ left;omega };{ rw[min_eq_right h] at la;rcases la.2 with h'|h';{ left;omega };{ right;omega } }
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
theorem u2t (r:Cell .nr o g a h y m k Q l R T θ KI f d s KZ zd i e b H yy P v w)
    (pr:AHb .nr k l s a d o i b yy P R H T v):
    0<=ue7 .nr k l s a d o (a%2) i b yy P R H T v w:=by
  by_cases hb0:b=0
  . have h:=D3X r pr
    simp only [ABY,ue7] at h ⊢
    omega
  have r0:=r.data.site;have r3:=r.bs;have Vg:=r.h0;have WK:=r.hc
  have hb1:b=1:=OD r0 r3 hb0
  have hi1:i=1:=OD r0 r3 hb1
  have he1:e=1:=OC r0 hi1
  have hH0:H=0:=OD Vg WK hi1
  have r5:=r.data.leading;have r6:=r.data.middle;have r7:=r.data.factor;have r8:=r.data.tX
  have r9:=r.data.Sk;have NG:=r.data.AD6;have NZ:=r.data.oA;have OI:=r.data.ADp
  have OZ:=r.data.source;have Nu:=r.data.ABq;have OP:=r.data.Px;have LQ:=r.data.Zd
  have Oc:=r.data.ADu;have Ot:=r.data.polar;have O6:=r.data.AEc;have Oo:=r.data.Uu
  have Pr:=r.data.mX;have PN:=r.data.AFy;have VR:=r.data.ALS;have UW:=r.g0
  have Qo:=r.g1;have PT:=r.node;have My:=r.par;have TS:=r.s0
  have NA:=r.ke;have Vo:=r.Ov;have Sj:=r.tp;have XZ:=r.ro
  have Tw:=r.one;have Rk:=r.WW;have RC:=r.AIl;have tr:=r.tr
  have red:=r.red;have yr0:=r.yr;have hh:=r.hh
  obtain ⟨Sl,PZ,Oe,Rb⟩:=r.nz rfl
  have nonzero:=pr.1 rfl
  obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.AHq
  have A4I:=spec.quo rfl;have he:=spec.new
  simp only[Tag.extra] at he
  obtain ⟨na,nb,⟨nc,nd⟩⟩:=he
  change 0<=4*k-l-5*s+a+d+2*o-(a%2)+16*i-4*b+P-R+2*(v+2*yy)
  refine S7b (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (KZ:=KZ) (xr:=xr) (yr:=yr) (zz:=zz) (y:=y) (KI:=KI) (zd:=zd) (P:=P) (rA:=((-yy+g)%2)) (rB:=((xr)%2)) (rC:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  .exact OB r0
  .exact OB Vg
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
  .exact OB OP
  .exact OB yr0
  .exact OB Sl
  .exact OB PZ
  .exact OD Rb r7 r8
  .exact OB Sj
  .exact OB XZ
  .exact OB Pr
  .exact OE Oo r6 r7 r9
  .exact OE NG OI r8 r9
  .exact OE NG O6 r8 r9
  .exact OE r0 LQ UW PT
  .exact OE r0 LQ Qo PT
  .exact OE r0 r3 Vo r5
  .exact OD r0 r3 Vo
  .clear * - r0 NZ r3 Tw r9;omega
  .exact OC LQ PN
  .exact OE LQ Oc Rk r8
  .exact OD LQ Oc RC
  .exact OB ex
  .exact OB ex
  .exact OB ey
  .exact OB ey
  .exact OB ez
  .exact OB ty
  .exact OB A4I
  .exact OB nc
  .exact OB nd
  .exact OB nonzero
  .exact OA
  .exact OB A4I
  .exact OA
  .exact OB nc
  .exact OA
  .exact OB nd
  .exact OA
  .exact OA
  .exact OE eu ex na nb
  .exact OA
  .exact OB NA
  .exact OB NA
  .exact OA
  .exact OA
  .exact OB na
  .exact OA
  .exact OB NA
  .exact hb1
  .exact hi1
  .exact he1
  .exact hH0
theorem MsM (r:Cell .ha o g a h y m k Q l R T θ KI f d s KZ zd i e b H yy P v w)
    (pr:AHb .ha k l s a d o i b yy P R H T v):
    0<=ue7 .ha k l s a d o (a%2) i b yy P R H T v w:=by
  have r0:=r.data.site;have r3:=r.bs;have r5:=r.data.leading;have r6:=r.data.middle
  have r7:=r.data.factor;have r8:=r.data.tX;have r9:=r.data.Sk;have NG:=r.data.AD6
  have NZ:=r.data.oA;have OI:=r.data.ADp;have OZ:=r.data.source;have Nu:=r.data.ABq
  have OP:=r.data.Px;have LQ:=r.data.Zd;have Oc:=r.data.ADu;have Ot:=r.data.polar
  have O6:=r.data.AEc;have Oo:=r.data.Uu;have Pr:=r.data.mX;have PN:=r.data.AFy
  have VR:=r.data.ALS;have UW:=r.g0;have PT:=r.node;have My:=r.par
  have TS:=r.s0;have NA:=r.ke;have Vg:=r.h0;have WK:=r.hc
  have Sj:=r.tp;have XZ:=r.ro;have Rk:=r.WW;have RC:=r.AIl
  have tr:=r.tr;have red:=r.red;have yr0:=r.yr;have hh:=r.hh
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
  obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,⟨ng,nh,ni,nj,nk⟩,nl⟩:=he
  subst zd
  change 0<=46*k-28*l-20*s+20*a+40*d-20*o-8*(a%2)+148*i+74*yy-8*R+16*H+37*v+16*w
  refine S7a (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%4)) (rB:=((xr+uu)%4)) (rE:=((xr)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
  .exact OE LQ PZ r6 r7
  .exact OB UW
  .exact OB TS
  .exact OB OP
  .exact OB red
  .exact OB Oe
  .exact OB TM
  .clear * - r0 OZ Nu LQ PZ r5 r6 r7;omega
  .clear * - r0 OZ Nu LQ PZ r5 r6 r7;omega
  .exact OB Sj
  .exact OC OI r8
  .exact OE NG OI r8 r9
  .exact OE NG O6 r8 r9
  .clear * - r0 LQ UW PT Sl PZ r7;omega
  .clear * - LQ Oc Rk Sl r8;omega
  .exact OE LQ Oc RC Sl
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
  .exact OB tw
  .clear * - ex ey je op we;omega
  .clear * - na nb nc nd ne nf nl;omega
  .exact OB previous
  .exact OB pa
  .exact OB pc
  .exact OB pd
  .exact OB pe
  .exact OG na nb nc nd ne nf
  .exact OG na nb nc nd ne nf
  .clear * - ex ey je op we;omega
  .exact OG na nb nc nd ne nf
  .exact OG na nb nc nd ne nf
  .clear * - na nb nc nd ne nf nl;omega
  .exact OG na nb nc nd ne nf
  .exact OG na nb nc nd ne nf
  .clear * - na nb nc nd ne nf nh;omega
  .exact OB nd
  .clear * - ex ey je na nb nc nd ne nf op we;omega
  .exact OB NA
  .clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
  .exact OA
  .exact OA
  .clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
  .exact OA
  .clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
  .exact OA
  .clear * - ex ey je op we;omega
  .exact OA
  .exact OA
  .clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
  .exact OG na nb nc nd ne nf
  .clear * - ex ey je op we;omega
  .exact OA
  .exact OG na nb nc nd ne nf
  .exact OB NA
  .clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
  .exact OG na nb nc nd ne nf
  .exact OA
  .exact OA
  .exact OG na nb nc nd ne nf
  .exact OA
  .clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
  .clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
  .exact OG na nb nc nd ne nf
  .clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
  .exact OB nd
  .exact OA
  .clear * - ex ey je na nb nc nd ne nf op we;omega
  .clear * - ex ey je na nb nc nd ne nf op we;omega
  .exact OG na nb nc nd ne nf
  .clear * - ex ey je na nb nc nd ne nf op we;omega
  .exact OA
  .clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
  .clear * - ex ey je na nb nc nd ne nf op we;omega
  .clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
  .exact OG na nb nc nd ne nf
  .clear * - ex ey je na nb nc nd ne nf op we;omega
  .clear * - ex ey je na nb nc nd ne nf op we;omega
  .clear * - ex ey je na nb nc nd ne nf op we;omega
  .clear * - ex ey je na nb nc nd ne nf op we;omega
  .clear * - ex ey je na nb nc nd ne nf op we;omega
  .clear * - ex ey je na nb nc nd ne nf op we;omega
  .clear * - ex ey je na nb nc nd ne nf op we;omega
  .clear * - ex ey je na nb nc nd ne nf op we;omega
  .clear * - ex ey je na nb nc nd ne nf op we;omega
  .clear * - ex ey je na nb nc nd ne nf op we;omega
theorem G1C {c:Tag} (r:Cell c o g a h y m k Q l R T θ KI f d s KZ zd i e b H yy P v w)
    (p:AHb c k l s a d o i b yy P R H T v):
    0<=ue7 c k l s a d o (a%2) i b yy P R H T v w:=by
  cases c with
  | eb=>exact Msd r p
  | ha=>exact MsM r p
  | nr=>exact u2t r p
  | _=>exact charge r p
end
section
open scoped Classical BigOperators
open Polynomial ubl ubY ucB ucP ucs
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 1800000
set_option maxRecDepth 6400
theorem SKQ {F:Type} (c:Tag) (set:Finset F) (k l s a d o z i b yy P R H T v w:F->ℤ):
    (∑ x∈set,ue7 c (k x) (l x) (s x) (a x) (d x) (o x) (z x) (i x) (b x) (yy x) (P x) (R x) (H x) (T x) (v x) (w x))=
    ue7 c (∑ x∈set,k x) (∑ x∈set,l x) (∑ x∈set,s x) (∑ x∈set,a x) (∑ x∈set,d x) (∑ x∈set,o x) (∑ x∈set,z x)
     (∑ x∈set,i x) (∑ x∈set,b x) (∑ x∈set,yy x) (∑ x∈set,P x) (∑ x∈set,R x) (∑ x∈set,H x) (∑ x∈set,T x)
     (∑ x∈set,v x) (∑ x∈set,w x):=by
  cases c<;>simp only[ue7,ABY,Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum]
theorem SKP (c:Tag) (k l s a d o z i b yy P R H T v w j ALt W₀:ℤ)
    (r:0<=ue7 c k l s a d o z i b yy P R H T v w) (ij:i<=j) (vv:v<=ALt) (ww:w<=W₀):
    0<=ue7 c k l s a d o z j b yy P R H T ALt W₀:=by
  cases c<;>simp only[ue7,ABY] at*<;>omega
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
attribute [local irreducible] LY
private theorem K4 (p:K[X]) (pn:p≠0):KT p≠0:=
  fun z=>pn ((IsFractionRing.injective K[X] E) (by simpa [KT] using z))
private noncomputable def K2 (u:G):Finset L:=
  (ratModel u).num.roots.toFinset∪(ratModel u).denom.roots.toFinset
private theorem K3 (u:E) (un:u≠0) (s:Finset L) (h:K2 (ext u)⊆s):
    (∑ x∈s,ord x (ext u))=Mb u:=by
  rw[ujp _ _ (Finset.subset_union_left.trans h) (Finset.subset_union_right.trans h)]
  exact uec jK u un
theorem Rpk {D:Mt} {s:Ra D}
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
    0<=ue7 c k l Qw a d o z i b y (Mb A.P) (Mb R) D.n3 (Mb T)
     (c.kM.Kw ((Ym.Aaa D s-2097152)/2+2*Mb T) (height A) (Mb R))
     (c.limit (Ym.Aaa D s) (distance A) (height A)):=by
  let k:=udG p q r
  let u:=ud5 s q r
  let a:=KT (D.gj 2)
  let Φ:=ext (A.Akq B)
  let pΦ:=(ratModel Φ).denom.roots.toFinset
  let Ay0:=K2 (ext k)∪K2 (ext u)
  let BB2:=K2 (ext B.next)∪(K2 (ext A.P)∪K2 (ext a))
  let ADK:=((D.gj 2).map jK).roots.toFinset
  let CNN:=(pΦ∪uil D)∪((ui8 D∪ADK)∪K2 (ext A.Ow.next))
  let den:=KT A.Ow.den
  let Cdi:=K2 (ext den)∪(K2 v∪((K2 (ext R)∪K2 (ext T))∪K2 w))
  let set:=(Ay0∪BB2)∪(CNN∪Cdi)
  have ck:K2 (ext k)⊆set:=
   Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  have cu:K2 (ext u)⊆set:=
   Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  have cf:K2 (ext B.next)⊆set:=
   Finset.subset_union_left.trans (Finset.subset_union_right.trans Finset.subset_union_left)
  have cp:K2 (ext A.P)⊆set:=Finset.subset_union_left.trans
   (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_left))
  have ca:K2 (ext a)⊆set:=Finset.subset_union_right.trans
   (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_left))
  have AtV:CNN⊆set:=Finset.subset_union_left.trans Finset.subset_union_right;have BgG:Cdi⊆set:=Finset.subset_union_right.trans Finset.subset_union_right;have cd:K2 (ext den)⊆set:=Finset.subset_union_left.trans BgG;have cv:K2 v⊆set:=Finset.subset_union_left.trans (Finset.subset_union_right.trans BgG)
  have crt:K2 (ext R)∪K2 (ext T)⊆set:=
   Finset.subset_union_left.trans (Finset.subset_union_right.trans (Finset.subset_union_right.trans BgG))
  have cw:K2 w⊆set:=
   Finset.subset_union_right.trans (Finset.subset_union_right.trans (Finset.subset_union_right.trans BgG))
  have cr:K2 (ext R)⊆set:=Finset.subset_union_left.trans crt;have tsT:=K3 T Tn set (Finset.subset_union_right.trans crt);have rs:=K3 R Rn set cr;have ct:pΦ⊆set:=Finset.subset_union_left.trans (Finset.subset_union_left.trans AtV)
  have cc:uil D⊆set:=Finset.subset_union_right.trans (Finset.subset_union_left.trans AtV);have co:ui8 D∪ADK⊆set:=Finset.subset_union_left.trans (Finset.subset_union_right.trans AtV);have cl:K2 (ext A.Ow.next)⊆set:=Finset.subset_union_right.trans (Finset.subset_union_right.trans AtV);have ks:=K3 k (ukF s p q r p2 q2 r2) set ck
  have us:=K3 u (ukT s p0 q r q2 r2) set cu;have fs:=K3 B.next B.next_ne set cf;have ts:=uxK Φ set ct;have three:=uo9 D Kw set cc
  have slots:=umP D set;have Ay7:=K3 a (K4 _ D.ucc) set ca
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
  have bs:(∑ x∈set,b x)=(D.n1:ℤ):=urE D set (Finset.subset_union_left.trans co);have ls:=K3 A.Ow.next A.Ow.next_ne _ cl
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
   have h:=K3 den (K4 _ A.Ow.ASI) set cd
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
   exact K3 A.P h set cp
  have row (x:L) (_:x∈set):
    0<=ue7 c (val x) (-ord x (ext u)) (Qw x) (ord x (ext a)) (ord x (ext B.next))
     (ord x (ext A.Ow.next)) (odd x) (oM D x) (b x) (ord x (ext den))
     (ord x (ext A.P)) (ord x (ext R)) (udQ D x) (ord x (ext T)) (ord x v) (ord x w):=by
   obtain ⟨e,m,KZ,Bmq⟩:=site A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width Kw ADn x j
   rw[pn]
   exact G1C Bmq (AAo A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width Kw ADn x j)
  have cost:=Finset.sum_nonneg row;have form:=SKQ c set val (fun x=> -ord x (ext u)) Qw (fun x=>ord x (ext a))
     (fun x=>ord x (ext B.next)) (fun x=>ord x (ext A.Ow.next)) odd (oM D) b
     (fun x=>ord x (ext den)) (fun x=>ord x (ext A.P)) (fun x=>ord x (ext R)) (udQ D)
     (fun x=>ord x (ext T)) (fun x=>ord x v) (fun x=>ord x w)
  rw[form,vs,Finset.sum_neg_distrib,us,zs,BbB,fs,ls,Ar7,bs,ds,ps,rs,three,tsT,dv,dw] at cost
  exact SKP _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cost slots j.vc j.lc
end
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
