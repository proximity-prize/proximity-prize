import ProximityPrize.SubmissionBinaryLower.CpTree60r
import ProximityPrize.SubmissionBinaryLower.CpPrior60
set_option Elab.async false

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 9200
set_option maxHeartbeats 8190000
open Companion32
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w:ℤ}
theorem row_r (r:Cell .nr o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .nr k l s a d o i b yy P R H T v):
 0≤grade .nr k l s a d o (a%2) i b yy P R H T v w:=by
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
 have r15:=r.data.second_source
 have r17:=r.data.denominator
 have r18:=r.data.second_factor
 have r19:=r.data.second_wronskian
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
 have r30:=r.par
 have r31:=r.s0
 have r32:=r.ke
 have r33:=r.boost
 have r34:=r.h0
 have r35:=r.hc
 have r38:=r.tp
 have r39:=r.ro
 have r40:=r.one
 have r41:=r.sharp
 have r42:=r.sharper
 have tr:=r.tr
 have red:=r.red
 have yr0:=r.yr
 have hh:=r.hh
 have la:=r.large
 obtain ⟨r43,r44,r45,r46⟩:=r.nz rfl
 have nonzero:=pr.1 rfl
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have ext₀:=spec.quo rfl
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨na,nb,⟨nc,nd⟩⟩:=he
 clear * - eu ex ext₀ ey ez hh na nb nc nd nonzero r0 r10 r11 r12 r13 r15 r17 r18 r19 r20 r21 r23 r24 r25 r26 r27 r28 r29 r3 r30 r31 r32 r33 r34 r35 r38 r39 r40 r41 r42 r43 r44 r45 r46 r5 r6 r7 r8 r9 red tr tu tv tw tx ty tz yr0
 suffices hsol:0≤4*k-l-5*s+a+d+2*o-(a%2)+16*i-3*b+4*yy-R+2*v+P by simp only[grade];clear * - hsol;omega
 refine tree_r (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (y:=y) (g₁:=g₁) (zd:=zd) (P:=P) (rA:=((-yy+g)%2)) (rB:=((xr)%2)) (rC:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r3;omega
 ·clear * - r3;omega
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r35;omega
 ·clear * - hh;omega
 ·clear * - r5;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r11 r9;omega
 ·clear * - r15 r18;omega
 ·clear * - r15 r18;omega
 ·clear * - r13;omega
 ·clear * - r13;omega
 ·clear * - r28;omega
 ·clear * - r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r31;omega
 ·clear * - r17;omega
 ·clear * - yr0;omega
 ·clear * - red;omega
 ·clear * - r43;omega
 ·clear * - r44;omega
 ·clear * - r46 r7 r8;omega
 ·clear * - r38;omega
 ·clear * - r39;omega
 ·clear * - r24;omega
 ·clear * - r23 r7;omega
 ·clear * - r23 r6 r7 r9;omega
 ·clear * - r12 r8;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r21 r8;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r20 r8;omega
 ·clear * - r0 r18 r27 r29;omega
 ·clear * - r0 r18 r28 r29;omega
 ·clear * - r0 r3 r33 r5;omega
 ·clear * - r0 r3 r33;omega
 ·clear * - r0 r11 r3 r40 r9;omega
 ·clear * - r0 r26 r5;omega
 ·clear * - r18 r25;omega
 ·clear * - r18 r25;omega
 ·clear * - r18 r19 r41 r8;omega
 ·clear * - r18 r19 r42;omega
 ·clear * - r8 tr;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - ez;omega
 ·clear * - tx;omega
 ·clear * - ty;omega
 ·clear * - tz;omega
 ·clear * - tu;omega
 ·clear * - tv;omega
 ·clear * - tw;omega
 ·clear * - ext₀;omega
 ·clear * - nc;omega
 ·clear * - nd;omega
 ·clear * - nonzero;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ext₀;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - nc;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - nd;omega
 ·clear * - ;omega
 ·clear * - eu ex na nb;omega
 ·clear * - ex;omega
 ·clear * - ;omega
 ·clear * - na;omega
 ·clear * - nb;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - nb;omega
 ·clear * - eu ex nb;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ex;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r18 r30 r32;omega
 ·clear * - eu ex na nb;omega
 ·clear * - na;omega
 ·clear * - r45;omega
 ·clear * - nb;omega
 ·clear * - ;omega
 ·clear * - eu ex nb r18 r30;omega
 ·clear * - eu ex nb r18 r30;omega
 ·clear * - ;omega
 ·clear * - eu ex na nb;omega
 ·clear * - na r32;omega
 ·clear * - r32;omega
 ·clear * - eu ex na nb;omega
 ·clear * - r32;omega
 ·clear * - eu ex nb r18 r30 r32;omega
 ·clear * - r32;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ex;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ex;omega
 ·clear * - na;omega
 ·clear * - nb r32;omega
 ·clear * - nb;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r45;omega
 ·clear * - r45;omega
 ·clear * - na nb r45;omega
 ·clear * - r45;omega
 ·clear * - na;omega
 ·clear * - r45;omega
 ·clear * - na;omega
 ·clear * - r45;omega
 ·clear * - eu ex nb;omega
 ·clear * - ;omega
 ·clear * - eu ex na nb;omega
 ·clear * - na r18 r30;omega
 ·clear * - r32;omega
 ·clear * - ;omega
 ·clear * - ex;omega
 ·clear * - na;omega
 ·clear * - r32;omega
 ·clear * - ;omega
 ·clear * - r32;omega
 ·clear * - r32;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - eu ex nb;omega
 ·clear * - ex nb;omega
 ·clear * - r18 r30 r32;omega
 ·clear * - ex nb;omega
 ·clear * - ;omega
 ·clear * - ex;omega
 ·clear * - nb;omega
 ·clear * - r45;omega
 ·clear * - eu ex nb r18 r30;omega
 ·clear * - nb r45;omega
 ·clear * - ;omega
 ·clear * - ex r18 r30;omega
 ·clear * - na nb;omega
 ·clear * - nb;omega
 ·clear * - ;omega
 ·clear * - ex nb;omega
 ·clear * - ex;omega
 ·clear * - eu ex na nb;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - na r45;omega
 ·clear * - nb;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - eu ex na nb;omega
 ·clear * - ;omega
 ·clear * - eu ex na nb;omega
 ·clear * - nb r32;omega
 ·clear * - eu ex na nb;omega
 ·clear * - nb r32;omega
 ·clear * - eu ex nb;omega
 ·clear * - ;omega
 ·clear * - eu ex nb;omega
 ·clear * - ex;omega
 ·clear * - ;omega
 ·clear * - r32;omega
 ·clear * - ;omega
 ·clear * - r32;omega
 ·clear * - r32;omega
