import ProximityPrize.SubmissionBinaryLower.BonusArithmeticG61
import ProximityPrize.SubmissionBinaryLower.CpTotal60
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
section
set_option maxRecDepth 9200
set_option maxHeartbeats 1800000
def ue7 (c:Tag) (k l s a d o z i b yy P R H T v w:ℤ):ℤ:=match c with
 | .eb => 253*k-254*s+260*a-180*d+234*o+180*z+660*i-240*b+50*yy-100*H+100*v
 | .ha => 46*k-28*l-20*s+20*a+40*d-20*o-8*z+148*i+74*yy-8*R+16*H+37*v+16*w
 | .nr => 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy)
 | _ => grade c k l s a d o z i b yy P R H T v w
end
section
set_option maxRecDepth 9200
set_option maxHeartbeats 1800000
open ucs
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w:ℤ}
theorem kMd (r:Cell .eb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)
    (pr:klv .eb k l s a d o i b yy P R H T v):
    0<=ue7 .eb k l s a d o (a%2) i b yy P R H T v w:=by
  have r0:=r.data.site;have r3:=r.bs;have r5:=r.data.leading;have r6:=r.data.middle
  have r7:=r.data.factor;have r8:=r.data.wronskian;have r9:=r.data.plane;have r10:=r.data.plane_upper
  have r11:=r.data.determinant;have r12:=r.data.companion;have r13:=r.data.source;have a9:=r.data.second_source
  have aj:=r.data.denominator;have r18:=r.data.second_factor;have ab:=r.data.second_wronskian;have r20:=r.data.polar
  have r21:=r.data.polar_lower;have r23:=r.data.quartic;have r24:=r.data.fourth;have r25:=r.data.second_companion
  have r27:=r.g0;have r29:=r.node;have r31:=r.s0;have r32:=r.ke
  have r33:=r.boost;have al:=r.h0;have r35:=r.hc;have am:=r.tp
  have r39:=r.ro;have r40:=r.one;have r41:=r.sharp;have ai:=r.sharper
  have red:=r.red;have yr0:=r.yr;have hh:=r.hh;have la:=r.large
  obtain ⟨r43,r44,ak,r46,r47,dy⟩:=r.ze rfl
  obtain ⟨J,W,je,we,op⟩:=loc_old r.raw rfl
  simp only[Tag.route,Route.point] at op
  obtain ⟨previous,Ext,old₁,old₂⟩:=pr.2 rfl
  obtain ⟨pa,pc⟩:=old₁ true
  obtain ⟨pb,pd⟩:=old₁ false
  simp only[Tag.route,score,ufZ,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
  have pe:=old₂ (by simp[Tag.route])
  simp only[Tag.route,uey] at pe
  obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
  have he:=spec.new
  simp only[Tag.extra] at he
  obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,ng,nh,ni⟩:=he
  subst zd
  change 0<=253*k-254*s+260*a-180*d+234*o+180*(a%2)+660*i-240*b+50*yy-100*H+100*v
  refine K8B (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear * - r0;omega
  ·clear * - r0;omega
  ·clear * - al;omega
  ·clear * - r35;omega
  ·clear * - hh;omega
  ·clear * - r5;omega
  ·clear * - r5;omega
  ·clear * - r9;omega
  ·clear * - r10 r8;omega
  ·clear * - r11;omega
  ·clear * - a9 r18;omega
  ·clear * - a9 r18;omega
  ·clear * - r18 r44 r6 r7;omega
  ·clear * - r27;omega
  ·clear * - r31;omega
  ·clear * - aj;omega
  ·clear * - red;omega
  ·clear * - ak;omega
  ·clear * - r47;omega
  ·clear * - r0 r13 a9 r18 r44 r5 r6 r7;omega
  ·clear * - r0 r13 a9 r18 r44 r5 r6 r7;omega
  ·clear * - am;omega
  ·clear * - r24;omega
  ·clear * - r18 r23 r44 r7;omega
  ·clear * - r12 r8;omega
  ·clear * - r10 r12 r8 r9;omega
  ·clear * - r10 r21 r8 r9;omega
  ·clear * - r20 r8;omega
  ·clear * - r0 r18 r27 r29 r43 r44 r7;omega
  ·clear * - r18 r25 r43;omega
  ·clear * - r18 ab r41 r43 r8;omega
  ·clear * - r18 ab ai r43;omega
  ·clear * - ex;omega
  ·clear * - ex;omega
  ·clear * - ey;omega
  ·clear * - eu;omega
  ·clear * - ez;omega
  ·clear * - tz;omega
  ·clear * - tv;omega
  ·clear * - ex ey je op we;omega
  ·clear * - previous;omega
  ·clear * - pc;omega
  ·clear * - pd;omega
  ·clear * - pe;omega
  ·clear * - na nb nc nd ne nf;omega
  ·clear * - ex ey je op we;omega
  ·clear * -;omega
  ·clear * - ex ey je na nb nc nd ne nf ng nh op we;omega
  ·clear * - ex ey je na nb nc nd ne nf ng nh op we;omega
  ·clear * - ex ey je na nb nc nd ne nf ng nh op we;omega
  ·clear * - ex ey je na nb nc nd ne nf ng nh op we;omega
  ·clear * - ex ey je na nb nc nd ne nf ng nh op we;omega
  ·clear * - ex ey je na nb nc nd ne nf ng nh op we;omega
  ·clear * -;omega
  ·clear * - na nb nc nd ne nf;omega
  ·clear * - ex ey je na nb nc nd ne nf ng nh op we;omega
  ·clear * - ex ey je na nb nc nd ne nf ng nh op we;omega
  ·clear * - ex ey je na nb nc nd ne nf ng nh op we;omega
  ·clear * - ex ey je na nb nc nd ne nf ng nh op we;omega
  ·clear * -;omega
  ·clear * - r3;omega
  ·clear * - r0;omega
  ·clear * -;omega
  ·clear * - r0 r3 r33 r5;omega
  ·clear * - la;obtain h|h:=le_total (yy+R) (g+T);{ left;rw[min_eq_left h] at la;omega };{ right;rw[min_eq_right h] at la;omega }
  ·clear * - la;obtain h|h:=le_total (yy+R) (g+T);{ left;omega };{ rw[min_eq_right h] at la;rcases la.2 with h'|h';{ left;omega };{ right;omega } }
  ·clear * -;omega
  ·clear * -;omega
  ·clear * -;omega
  ·clear * -;omega
  ·clear * -;omega
  ·clear * -;omega
  ·clear * -;omega
  ·clear * -;omega
  ·clear * -;omega
  ·clear * -;omega
  ·clear * -;omega
  ·clear * -;omega
  ·clear * -;omega
  ·clear * -;omega
theorem u2t (r:Cell .nr o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)
    (pr:klv .nr k l s a d o i b yy P R H T v):
    0<=ue7 .nr k l s a d o (a%2) i b yy P R H T v w:=by
  by_cases hb0:b=0
  · have h:=row_r r pr
    simp only [grade,ue7] at h ⊢
    omega
  have r0:=r.data.site;have r3:=r.bs;have al:=r.h0;have r35:=r.hc
  have aj:b=1:=by clear * - r0 r3 hb0;omega
  have a9:i=1:=by clear * - r0 r3 aj;omega
  have av:e=1:=by clear * - r0 a9;omega
  have aA:H=0:=by clear * - al r35 a9;omega
  have r5:=r.data.leading;have r6:=r.data.middle;have r7:=r.data.factor;have r8:=r.data.wronskian
  have r9:=r.data.plane;have r10:=r.data.plane_upper;have r11:=r.data.determinant;have r12:=r.data.companion
  have r13:=r.data.source;have ai:=r.data.second_source;have ap:=r.data.denominator;have r18:=r.data.second_factor
  have ak:=r.data.second_wronskian;have r20:=r.data.polar;have r21:=r.data.polar_lower;have r23:=r.data.quartic
  have r24:=r.data.fourth;have r25:=r.data.second_companion;have r26:=r.data.parity37;have r27:=r.g0
  have r28:=r.g1;have r29:=r.node;have r30:=r.par;have r31:=r.s0
  have ab:=r.ke;have r33:=r.boost;have aB:=r.tp;have aq:=r.ro
  have r40:=r.one;have r41:=r.sharp;have ao:=r.sharper;have tr:=r.tr
  have red:=r.red;have aw:=r.yr;have hh:=r.hh
  obtain ⟨r43,r44,r45,am⟩:=r.nz rfl
  have nonzero:=pr.1 rfl
  obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
  have ext₀:=spec.quo rfl;have he:=spec.new
  simp only[Tag.extra] at he
  obtain ⟨na,nb,⟨nc,nd⟩⟩:=he
  change 0<=4*k-l-5*s+a+d+2*o-(a%2)+16*i-4*b+P-R+2*(v+2*yy)
  refine K8C (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (zz:=zz) (y:=y) (g₁:=g₁) (zd:=zd) (P:=P) (rA:=((-yy+g)%2)) (rB:=((xr)%2)) (rC:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear * - r0;omega
  ·clear * - al;omega
  ·clear * - r5;omega
  ·clear * - r5;omega
  ·clear * -;omega
  ·clear * -;omega
  ·clear * - r9;omega
  ·clear * - r10 r8;omega
  ·clear * - r11;omega
  ·clear * - r11 r9;omega
  ·clear * - ai r18;omega
  ·clear * - ai r18;omega
  ·clear * - r13;omega
  ·clear * - r13;omega
  ·clear * - r28;omega
  ·clear * - r6 r7;omega
  ·clear * - r27;omega
  ·clear * - ap;omega
  ·clear * - aw;omega
  ·clear * - r43;omega
  ·clear * - r44;omega
  ·clear * - am r7 r8;omega
  ·clear * - aB;omega
  ·clear * - aq;omega
  ·clear * - r24;omega
  ·clear * - r23 r6 r7 r9;omega
  ·clear * - r10 r12 r8 r9;omega
  ·clear * - r10 r21 r8 r9;omega
  ·clear * - r0 r18 r27 r29;omega
  ·clear * - r0 r18 r28 r29;omega
  ·clear * - r0 r3 r33 r5;omega
  ·clear * - r0 r3 r33;omega
  ·clear * - r0 r11 r3 r40 r9;omega
  ·clear * - r18 r25;omega
  ·clear * - r18 ak r41 r8;omega
  ·clear * - r18 ak ao;omega
  ·clear * - ex;omega
  ·clear * - ex;omega
  ·clear * - ey;omega
  ·clear * - ey;omega
  ·clear * - ez;omega
  ·clear * - ty;omega
  ·clear * - ext₀;omega
  ·clear * - nc;omega
  ·clear * - nd;omega
  ·clear * - nonzero;omega
  ·clear * -;omega
  ·clear * - ext₀;omega
  ·clear * -;omega
  ·clear * - nc;omega
  ·clear * -;omega
  ·clear * - nd;omega
  ·clear * -;omega
  ·clear * -;omega
  ·clear * - eu ex na nb;omega
  ·clear * -;omega
  ·clear * - ab;omega
  ·clear * - ab;omega
  ·clear * -;omega
  ·clear * -;omega
  ·clear * - na;omega
  ·clear * -;omega
  ·clear * - ab;omega
  ·exact aj
  ·exact a9
  ·exact av
  ·exact aA
theorem kMa (r:Cell .ha o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)
    (pr:klv .ha k l s a d o i b yy P R H T v):
    0<=ue7 .ha k l s a d o (a%2) i b yy P R H T v w:=by
  have r0:=r.data.site;have r3:=r.bs;have r5:=r.data.leading;have r6:=r.data.middle
  have r7:=r.data.factor;have r8:=r.data.wronskian;have r9:=r.data.plane;have r10:=r.data.plane_upper
  have r11:=r.data.determinant;have r12:=r.data.companion;have r13:=r.data.source;have a9:=r.data.second_source
  have ak:=r.data.denominator;have r18:=r.data.second_factor;have ab:=r.data.second_wronskian;have r20:=r.data.polar
  have r21:=r.data.polar_lower;have r23:=r.data.quartic;have r24:=r.data.fourth;have r25:=r.data.second_companion
  have r26:=r.data.parity37;have r27:=r.g0;have r29:=r.node;have r30:=r.par
  have r31:=r.s0;have ai:=r.ke;have am:=r.h0;have r35:=r.hc
  have ao:=r.tp;have r39:=r.ro;have r41:=r.sharp;have aj:=r.sharper
  have tr:=r.tr;have red:=r.red;have yr0:=r.yr;have hh:=r.hh
  have la:=r.large
  obtain ⟨r43,r44,al,r46,r47,dy⟩:=r.ze rfl
  obtain ⟨J,W,je,we,op⟩:=loc_old r.raw rfl
  simp only[Tag.route,Route.point] at op
  obtain ⟨previous,Ext,old₁,old₂⟩:=pr.2 rfl
  obtain ⟨pa,pc⟩:=old₁ true
  obtain ⟨pb,pd⟩:=old₁ false
  simp only[Tag.route,score,ufZ,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
  have pe:=old₂ (by simp[Tag.route])
  simp only[Tag.route,uey] at pe
  obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
  have he:=spec.new
  simp only[Tag.extra] at he
  obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,⟨ng,nh,ni,nj,nk⟩,nl⟩:=he
  subst zd
  change 0<=46*k-28*l-20*s+20*a+40*d-20*o-8*(a%2)+148*i+74*yy-8*R+16*H+37*v+16*w
  refine K8D (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%4)) (rB:=((xr+uu)%4)) (rE:=((xr)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear * - r0;omega
  ·clear * - r3;omega
  ·clear * - r0;omega
  ·clear * - r0;omega
  ·clear * - am;omega
  ·clear * - r35;omega
  ·clear * - hh;omega
  ·clear * - r5;omega
  ·clear * - r5;omega
  ·clear * -;omega
  ·clear * -;omega
  ·clear * - r9;omega
  ·clear * - r10 r8;omega
  ·clear * - r11;omega
  ·clear * - a9 r18;omega
  ·clear * - a9 r18;omega
  ·clear * - r18 r44 r6 r7;omega
  ·clear * - r27;omega
  ·clear * - r31;omega
  ·clear * - ak;omega
  ·clear * - red;omega
  ·clear * - al;omega
  ·clear * - r47;omega
  ·clear * - r0 r13 a9 r18 r44 r5 r6 r7;omega
  ·clear * - r0 r13 a9 r18 r44 r5 r6 r7;omega
  ·clear * - ao;omega
  ·clear * - r12 r8;omega
  ·clear * - r10 r12 r8 r9;omega
  ·clear * - r10 r21 r8 r9;omega
  ·clear * - r0 r18 r27 r29 r43 r44 r7;omega
  ·clear * - r18 ab r41 r43 r8;omega
  ·clear * - r18 ab aj r43;omega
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
  ·clear * - tw;omega
  ·clear * - ex ey je op we;omega
  ·clear * - na nb nc nd ne nf nl;omega
  ·clear * - previous;omega
  ·clear * - pa;omega
  ·clear * - pc;omega
  ·clear * - pd;omega
  ·clear * - pe;omega
  ·clear * - na nb nc nd ne nf;omega
  ·clear * - na nb nc nd ne nf;omega
  ·clear * - ex ey je op we;omega
  ·clear * - na nb nc nd ne nf;omega
  ·clear * - na nb nc nd ne nf;omega
  ·clear * - na nb nc nd ne nf nl;omega
  ·clear * - na nb nc nd ne nf;omega
  ·clear * - na nb nc nd ne nf;omega
  ·clear * - na nb nc nd ne nf nh;omega
  ·clear * - nd;omega
  ·clear * - ex ey je na nb nc nd ne nf op we;omega
  ·clear * - ai;omega
  ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
  ·clear * -;omega
  ·clear * -;omega
  ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
  ·clear * -;omega
  ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
  ·clear * -;omega
  ·clear * - ex ey je op we;omega
  ·clear * -;omega
  ·clear * -;omega
  ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
  ·clear * - na nb nc nd ne nf;omega
  ·clear * - ex ey je op we;omega
  ·clear * -;omega
  ·clear * - na nb nc nd ne nf;omega
  ·clear * - ai;omega
  ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
  ·clear * - na nb nc nd ne nf;omega
  ·clear * -;omega
  ·clear * -;omega
  ·clear * - na nb nc nd ne nf;omega
  ·clear * -;omega
  ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
  ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
  ·clear * - na nb nc nd ne nf;omega
  ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
  ·clear * - nd;omega
  ·clear * -;omega
  ·clear * - ex ey je na nb nc nd ne nf op we;omega
  ·clear * - ex ey je na nb nc nd ne nf op we;omega
  ·clear * - na nb nc nd ne nf;omega
  ·clear * - ex ey je na nb nc nd ne nf op we;omega
  ·clear * -;omega
  ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
  ·clear * - ex ey je na nb nc nd ne nf op we;omega
  ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
  ·clear * - na nb nc nd ne nf;omega
  ·clear * - ex ey je na nb nc nd ne nf op we;omega
  ·clear * - ex ey je na nb nc nd ne nf op we;omega
  ·clear * - ex ey je na nb nc nd ne nf op we;omega
  ·clear * - ex ey je na nb nc nd ne nf op we;omega
  ·clear * - ex ey je na nb nc nd ne nf op we;omega
  ·clear * - ex ey je na nb nc nd ne nf op we;omega
  ·clear * - ex ey je na nb nc nd ne nf op we;omega
  ·clear * - ex ey je na nb nc nd ne nf op we;omega
  ·clear * - ex ey je na nb nc nd ne nf op we;omega
  ·clear * - ex ey je na nb nc nd ne nf op we;omega
theorem kMb {c:Tag} (r:Cell c o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)
    (p:klv c k l s a d o i b yy P R H T v):
    0<=ue7 c k l s a d o (a%2) i b yy P R H T v w:=by
  cases c with
  | eb => exact kMd r p
  | ha => exact kMa r p
  | nr => exact u2t r p
  | _ => exact charge r p
end
section
open scoped Classical BigOperators
open Polynomial ubl ubY ucB ucP ucs
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 1800000
set_option maxRecDepth 6400
theorem z3F {F:Type} (c:Tag) (set:Finset F) (k l s a d o z i b yy P R H T v w:F->ℤ):
  (∑ x∈set,ue7 c (k x) (l x) (s x) (a x) (d x) (o x) (z x) (i x) (b x) (yy x) (P x) (R x) (H x) (T x) (v x) (w x))=
  ue7 c (∑ x∈set,k x) (∑ x∈set,l x) (∑ x∈set,s x) (∑ x∈set,a x) (∑ x∈set,d x) (∑ x∈set,o x) (∑ x∈set,z x)
   (∑ x∈set,i x) (∑ x∈set,b x) (∑ x∈set,yy x) (∑ x∈set,P x) (∑ x∈set,R x) (∑ x∈set,H x) (∑ x∈set,T x)
   (∑ x∈set,v x) (∑ x∈set,w x):=by
 cases c<;>simp only[ue7,grade,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]
theorem z3G (c:Tag) (k l s a d o z i b yy P R H T v w j V₀ W₀:ℤ)
  (r:0<=ue7 c k l s a d o z i b yy P R H T v w) (ij:i<=j) (vv:v<=V₀) (ww:w<=W₀):
  0<=ue7 c k l s a d o z j b yy P R H T V₀ W₀:=by
 cases c<;>simp only[ue7,grade] at *<;>omega
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
attribute [local irreducible] Ndom
private theorem a8 (p:K[X]) (pn:p≠0):planeMap p≠0:=
 fun z=> pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
private noncomputable def uoa (u:G):Finset L:=
 (ratModel u).num.roots.toFinset∪(ratModel u).denom.roots.toFinset
private theorem a7 (u:E) (un:u≠0) (s:Finset L) (h:uoa (ext u)⊆s):
  (∑ x∈s,ord x (ext u))=xdc u:=by
 rw[ujp _ _ (Finset.subset_union_left.trans h) (Finset.subset_union_right.trans h)]
 exact uec jK u un
theorem kMe {D:ubN} {s:ubh D}
    {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
    (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0) (r:K[X])
    (p2:p^2=(D.gj 2*D.gj 0).derivative)
    (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
    (Rn:R≠0) (Tn:T≠0) (Φn:A.secondPhi B≠0)
    (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
     (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<525067)
    (cap: ∀ i,D.k i<=3)
    (primitive: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0\/
     D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    {c:Tag} {v w:G} (j:Pass A r c v w):
    let k:=xdc (udG p q r)-4*(D.n3:ℤ)
    let l:= -xdc (ud5 s q r)
    let pole:ℤ:=A.secondPhiPoleDegree B
    let i:ℤ:=(D.n0+D.n1:ℕ)
    let a:ℤ:=(D.gj 2).natDegree
    let d:=xdc B.next
    let o:=xdc A.layer.next
    let b:ℤ:=D.n1
    let z:ℤ:=(uby.denominator (D.gj 2)).natDegree
    let y:ℤ:=A.layer.den.natDegree
    0<=ue7 c k l pole a d o z i b y (xdc A.P) (xdc R) D.n3 (xdc T)
     (c.route.cap ((NativeAlphaData.kqq D s-2097152)/2+2*xdc T) (height A) (xdc R))
     (c.limit (NativeAlphaData.kqq D s) (distance A) (height A)):=by
  let k:=udG p q r
  let u:=ud5 s q r
  let a:=planeMap (D.gj 2)
  let Φ:=ext (A.secondPhi B)
  let pΦ:=(ratModel Φ).denom.roots.toFinset
  let S₁:=uoa (ext k)∪uoa (ext u)
  let S₂:=uoa (ext B.next)∪(uoa (ext A.P)∪uoa (ext a))
  let lead:=((D.gj 2).map jK).roots.toFinset
  let S₃:=(pΦ∪uil D)∪((ui8 D∪lead)∪uoa (ext A.layer.next))
  let den:=planeMap A.layer.den
  let S₄:=uoa (ext den)∪(uoa v∪((uoa (ext R)∪uoa (ext T))∪uoa w))
  let set:=(S₁∪S₂)∪(S₃∪S₄)
  have ck:uoa (ext k)⊆set:=
   Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  have cu:uoa (ext u)⊆set:=
   Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  have cf:uoa (ext B.next)⊆set:=
   Finset.subset_union_left.trans (Finset.subset_union_right.trans Finset.subset_union_left)
  have cp:uoa (ext A.P)⊆set:=Finset.subset_union_left.trans
   (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_left))
  have ca:uoa (ext a)⊆set:=Finset.subset_union_right.trans
   (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_left))
  have c₃:S₃⊆set:=Finset.subset_union_left.trans Finset.subset_union_right;have c₄:S₄⊆set:=Finset.subset_union_right.trans Finset.subset_union_right;have cd:uoa (ext den)⊆set:=Finset.subset_union_left.trans c₄;have cv:uoa v⊆set:=Finset.subset_union_left.trans (Finset.subset_union_right.trans c₄)
  have crt:uoa (ext R)∪uoa (ext T)⊆set:=
   Finset.subset_union_left.trans (Finset.subset_union_right.trans (Finset.subset_union_right.trans c₄))
  have cw:uoa w⊆set:=
   Finset.subset_union_right.trans (Finset.subset_union_right.trans (Finset.subset_union_right.trans c₄))
  have cr:uoa (ext R)⊆set:=Finset.subset_union_left.trans crt;have tsT:=a7 T Tn set (Finset.subset_union_right.trans crt);have rs:=a7 R Rn set cr;have ct:pΦ⊆set:=Finset.subset_union_left.trans (Finset.subset_union_left.trans c₃)
  have cc:uil D⊆set:=Finset.subset_union_right.trans (Finset.subset_union_left.trans c₃);have co:ui8 D∪lead⊆set:=Finset.subset_union_left.trans (Finset.subset_union_right.trans c₃);have cl:uoa (ext A.layer.next)⊆set:=Finset.subset_union_right.trans (Finset.subset_union_right.trans c₃);have ks:=a7 k (ukF s p q r p2 q2 r2) set ck
  have us:=a7 u (ukT s p0 q r q2 r2) set cu;have fs:=a7 B.next B.next_ne set cf;have ts:=uxK Φ set ct;have three:=uo9 D cap set cc
  have slots:=umP D set;have asum:=a7 a (a8 _ D.ucc) set ca
  have asum':(∑ x∈set,ord x (ext a))=((D.gj 2).natDegree:ℤ):=by
   dsimp only[a] at asum
   rw[spatialDegree_algebraMap] at asum
   exact asum
  let z:ℤ:=(uby.denominator (D.gj 2)).natDegree
  let odd (x:L):=ord x (ext a)%2
  have osum:(∑ x∈set,odd x)=z:=by
   have h:=unq jK (D.gj 2) D.ucc set
    (Finset.subset_union_right.trans co)
   unfold z
   rw[h,Nat.cast_sum]
   apply Finset.sum_congr rfl
   intro x _
   dsimp only[odd,a]
   rw[ucj];omega
  let b:=uem D
  have bs:(∑ x∈set,b x)=(D.n1:ℤ):=urE D set (Finset.subset_union_left.trans co);have ls:=a7 A.layer.next A.layer.next_ne _ cl
  let pole (x:L):=((-ord x Φ).toNat:ℤ)
  have zs:(∑ x∈set,pole x)=((A.secondPhiPoleDegree B):ℤ):=by
   dsimp only[pole]
   rw[← Nat.cast_sum,ts]
   rfl
  have pn (x:L):pole x=max 0 (-ord x Φ):=by dsimp only[pole];omega
  let val (x:L):=ord x (ext k)-4*udQ D x
  have vs:(∑ x∈set,val x)=xdc k-4*(D.n3:ℤ):=by
   dsimp only[val]
   rw[Finset.sum_sub_distrib,← Finset.mul_sum,ks,three]
  have ds:(∑ x∈set,ord x (ext den))=(A.layer.den.natDegree:ℤ):=by
   have h:=a7 den (a8 _ A.layer.den_ne) set cd
   dsimp only[den] at h
   rwa [spatialDegree_algebraMap] at h
  have dv:(∑ x∈set,ord x v)=xdc v:=
   ujp v set (Finset.subset_union_left.trans cv) (Finset.subset_union_right.trans cv)
  have dw:(∑ x∈set,ord x w)=xdc w:=
   ujp w set (Finset.subset_union_left.trans cw) (Finset.subset_union_right.trans cw)
  have ps:(∑ x∈set,ord x (ext A.P))=xdc A.P:=by
   by_cases h:A.P=0
   ·rw[ujp _ _ (Finset.subset_union_left.trans cp) (Finset.subset_union_right.trans cp),
      h,map_zero]
    simp[xdc]
   exact a7 A.P h set cp
  have row (x:L) (_:x∈set):
    0<=ue7 c (val x) (-ord x (ext u)) (pole x) (ord x (ext a)) (ord x (ext B.next))
     (ord x (ext A.layer.next)) (odd x) (ucY D x) (b x) (ord x (ext den))
     (ord x (ext A.P)) (ord x (ext R)) (udQ D x) (ord x (ext T)) (ord x v) (ord x w):=by
   obtain ⟨e,m,π₀,rw₀⟩:=site A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive x j
   rw[pn]
   exact kMb rw₀ (prior A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive x j)
  have cost:=Finset.sum_nonneg row;have form:=z3F c set val (fun x=> -ord x (ext u)) pole (fun x=> ord x (ext a))
     (fun x=>ord x (ext B.next)) (fun x=>ord x (ext A.layer.next)) odd (ucY D) b
     (fun x=>ord x (ext den)) (fun x=>ord x (ext A.P)) (fun x=>ord x (ext R)) (udQ D)
     (fun x=>ord x (ext T)) (fun x=>ord x v) (fun x=>ord x w)
  rw[form,vs,Finset.sum_neg_distrib,us,zs,asum',fs,ls,osum,bs,ds,ps,rs,three,tsT,dv,dw] at cost
  exact z3G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cost slots j.vc j.lc
end
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
