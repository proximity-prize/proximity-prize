import ProximityPrize.SubmissionBinaryLower.CrossArithmeticNq67
import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option Elab.async false
set_option linter.all false
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem Kcm (r:Cell .nq o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:klv .nq k l s a d o i b yy P R H T v)
 (exc:ℤ) (exc0:0<=exc) (exc1:e=1->i=0->H=0->0<a->1<=exc)
 (a7:d+2*min g g₁<=P)
 (ab:e=1->i=0->a=1->h=0->m<=1):
 0<=5*k-3*l-6*s+4*a+3*o-4*(a%2)+20*i-1*b+6*P-4*R+2*H+4*w:=by
 have a8:=row_q r pr
 simp only[grade] at a8
 have a9:=kEp r pr
 have r0:=r.data.site
 have r3:=r.bs
 have r5:=r.data.leading
 have r6:=r.data.middle
 have r7:=r.data.factor
 have r8:=r.data.wronskian
 have r9:=r.data.plane
 have r10:=r.data.plane_upper
 have r11:=r.data.determinant
 have r12:=r.data.companion
 have r13:=r.data.source
 have ak:=r.data.second_source
 have ap:=r.data.denominator
 have r18:=r.data.second_factor
 have al:=r.data.second_wronskian
 have r20:=r.data.polar
 have r21:=r.data.polar_lower
 have r22:=r.data.leading_odd
 have r23:=r.data.quartic
 have r24:=r.data.fourth
 have r25:=r.data.second_companion
 have r26:=r.data.parity37
 have r27:=r.g0
 have r28:=r.g1
 have r29:=r.node
 have am:=r.par
 have r31:=r.s0
 have aj:=r.ke
 have r33:=r.boost
 have aw:=r.h0
 have r35:=r.hc
 have aq:=r.tp
 have ao:=r.ro
 have r40:=r.one
 have r41:=r.sharp
 have av:=r.sharper
 have tr:=r.tr
 have red:=r.red
 have aA:=r.yr
 have hh:=r.hh
 have la:=r.large
 obtain ⟨r43,r44,ai,r46⟩:=r.nz rfl
 have nonzero:=pr.1 rfl
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨na,nb,⟨nc,nd,ne,nf,ng⟩⟩:=he
 refine Kdy (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (y:=y) (g₁:=g₁) (zd:=zd) (P:=P) (rA:=((xr+uu)%2)) (rB:=((xr)%2)) (rC:=((-yy+g)%2)) (rD:=((yr)%2)) (rE:=((-yy+g+xr+yr)%2)) (exc:=exc) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r3;omega
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - aw;omega
 ·clear * - r35;omega
 ·clear * - hh;omega
 ·clear * - r5;omega
 ·clear * - r5;omega
 ·clear * -;omega
 ·clear * -;omega
 ·clear * - r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - ak r18;omega
 ·clear * - ak r18;omega
 ·clear * - r13;omega
 ·clear * - r28;omega
 ·clear * - r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r31;omega
 ·clear * - ap;omega
 ·clear * - aA;omega
 ·clear * - r43;omega
 ·clear * - r44;omega
 ·clear * - aq;omega
 ·clear * - ao;omega
 ·clear * - r24;omega
 ·clear * - r23 r6 r7 r9;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r18 r25;omega
 ·clear * - r18 al r41 r8;omega
 ·clear * - r18 al av;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - tx;omega
 ·clear * - tw;omega
 ·clear * - nb;omega
 ·clear * - nonzero;omega
 ·clear * -;omega
 ·clear * - nb;omega
 ·clear * -;omega
 ·clear * -;omega
 ·clear * -;omega
 ·clear * - nd;omega
 ·clear * - r18 am;omega
 ·clear * -;omega
 ·clear * -;omega
 ·clear * -;omega
 ·clear * - eu ex na;omega
 ·clear * -;omega
 ·clear * -;omega
 ·clear * -;omega
 ·clear * -;omega
 ·clear * -;omega
 ·clear * - ex ai;omega
 ·clear * - ai;omega
 ·clear * - aj;omega
 ·clear * - ex;omega
 ·clear * - a8;omega
 ·clear * - a9;omega
 ·clear * - r26 aj r0 r11;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r29 r18 r0;omega
 ·clear * - r29 r18 r0;omega
 ·clear * - aj am r18 ai na nb nc nd ne nf ng;omega
 ·clear * - r0 r7 r6 r5 r13;omega
 ·clear * - r33 r0 r3 r5 r11;omega
 ·clear * - a7;omega
 ·clear * - ab r0 r7;omega
 ·clear * - r20 r8;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
