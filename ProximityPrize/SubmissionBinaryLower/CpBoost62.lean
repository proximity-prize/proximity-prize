import ProximityPrize.SubmissionBinaryLower.BonusArithmeticG61
import ProximityPrize.SubmissionBinaryLower.CpTotal60
import ProximityPrize.SubmissionBinaryLower.BoostArithmeticR62
import ProximityPrize.SubmissionBinaryLower.BoostArithmeticK62
set_option linter.all false
set_option Elab.async false
section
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

theorem uAlU (r:Cell .eb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)
    (pr:Prior .eb k l s a d o i b yy P R H T v):
    0 ≤ ue7 .eb k l s a d o (a%2) i b yy P R H T v w := by
  have r0:=r.data.site; have r3:=r.bs; have r5:=r.data.leading; have r6:=r.data.middle
  have r7:=r.data.factor; have r8:=r.data.wronskian; have r9:=r.data.plane; have r10:=r.data.plane_upper
  have r11:=r.data.determinant; have r12:=r.data.companion; have r13:=r.data.source; have r15:=r.data.second_source
  have r17:=r.data.denominator; have r18:=r.data.second_factor; have r19:=r.data.second_wronskian; have r20:=r.data.polar
  have r21:=r.data.polar_lower; have r23:=r.data.quartic; have r24:=r.data.fourth; have r25:=r.data.second_companion
  have r27:=r.g0; have r29:=r.node; have r31:=r.s0; have r32:=r.ke
  have r33:=r.boost; have r34:=r.h0; have r35:=r.hc; have r38:=r.tp
  have r39:=r.ro; have r40:=r.one; have r41:=r.sharp; have r42:=r.sharper
  have red:=r.red; have yr0:=r.yr; have hh:=r.hh; have la:=r.large
  obtain ⟨r43,r44,r45,r46,r47,dy⟩:=r.ze rfl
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
  change 0 ≤ 253*k-254*s+260*a-180*d+234*o+180*(a%2)+660*i-240*b+50*yy-100*H+100*v
  refine uDye (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear * - r0;omega
  ·clear * - r0;omega
  ·clear * - r34;omega
  ·clear * - r35;omega
  ·clear * - hh;omega
  ·clear * - r5;omega
  ·clear * - r5;omega
  ·clear * - r9;omega
  ·clear * - r10 r8;omega
  ·clear * - r11;omega
  ·clear * - r15 r18;omega
  ·clear * - r15 r18;omega
  ·clear * - r18 r44 r6 r7;omega
  ·clear * - r27;omega
  ·clear * - r31;omega
  ·clear * - r17;omega
  ·clear * - red;omega
  ·clear * - r45;omega
  ·clear * - r47;omega
  ·clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
  ·clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
  ·clear * - r38;omega
  ·clear * - r24;omega
  ·clear * - r18 r23 r44 r7;omega
  ·clear * - r12 r8;omega
  ·clear * - r10 r12 r8 r9;omega
  ·clear * - r10 r21 r8 r9;omega
  ·clear * - r20 r8;omega
  ·clear * - r0 r18 r27 r29 r43 r44 r7;omega
  ·clear * - r18 r25 r43;omega
  ·clear * - r18 r19 r41 r43 r8;omega
  ·clear * - r18 r19 r42 r43;omega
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
  ·clear * - ;omega
  ·clear * - ex ey je na nb nc nd ne nf ng nh op we;omega
  ·clear * - ex ey je na nb nc nd ne nf ng nh op we;omega
  ·clear * - ex ey je na nb nc nd ne nf ng nh op we;omega
  ·clear * - ex ey je na nb nc nd ne nf ng nh op we;omega
  ·clear * - ex ey je na nb nc nd ne nf ng nh op we;omega
  ·clear * - ex ey je na nb nc nd ne nf ng nh op we;omega
  ·clear * - ;omega
  ·clear * - na nb nc nd ne nf;omega
  ·clear * - ex ey je na nb nc nd ne nf ng nh op we;omega
  ·clear * - ex ey je na nb nc nd ne nf ng nh op we;omega
  ·clear * - ex ey je na nb nc nd ne nf ng nh op we;omega
  ·clear * - ex ey je na nb nc nd ne nf ng nh op we;omega
  ·clear * - ;omega
  ·clear * - r3;omega
  ·clear * - r0;omega
  ·clear * - ;omega
  ·clear * - r0 r3 r33 r5;omega
  ·clear * - la;obtain h|h:=le_total (yy+R) (g+T);{ left;rw[min_eq_left h] at la;omega };{ right;rw[min_eq_right h] at la;omega }
  ·clear * - la;obtain h|h:=le_total (yy+R) (g+T);{ left;omega };{ rw[min_eq_right h] at la;rcases la.2 with h'|h';{ left;omega };{ right;omega } }
  ·clear * - ;omega
  ·clear * - ;omega
  ·clear * - ;omega
  ·clear * - ;omega
  ·clear * - ;omega
  ·clear * - ;omega
  ·clear * - ;omega
  ·clear * - ;omega
  ·clear * - ;omega
  ·clear * - ;omega
  ·clear * - ;omega
  ·clear * - ;omega
  ·clear * - ;omega
  ·clear * - ;omega

theorem u2t (r:Cell .nr o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)
    (pr:Prior .nr k l s a d o i b yy P R H T v):
    0 ≤ ue7 .nr k l s a d o (a%2) i b yy P R H T v w := by
  by_cases hb0 : b = 0
  · have h := row_r r pr
    simp only [grade, ue7] at h ⊢
    omega
  have r0:=r.data.site; have r3:=r.bs; have r34:=r.h0; have r35:=r.hc
  have hb1 : b = 1 := by clear * - r0 r3 hb0; omega
  have hi1 : i = 1 := by clear * - r0 r3 hb1; omega
  have he1 : e = 1 := by clear * - r0 hi1; omega
  have hH0 : H = 0 := by clear * - r34 r35 hi1; omega
  have r5:=r.data.leading; have r6:=r.data.middle; have r7:=r.data.factor; have r8:=r.data.wronskian
  have r9:=r.data.plane; have r10:=r.data.plane_upper; have r11:=r.data.determinant; have r12:=r.data.companion
  have r13:=r.data.source; have r15:=r.data.second_source; have r17:=r.data.denominator; have r18:=r.data.second_factor
  have r19:=r.data.second_wronskian; have r20:=r.data.polar; have r21:=r.data.polar_lower; have r23:=r.data.quartic
  have r24:=r.data.fourth; have r25:=r.data.second_companion; have r26:=r.data.parity37; have r27:=r.g0
  have r28:=r.g1; have r29:=r.node; have r30:=r.par; have r31:=r.s0
  have r32:=r.ke; have r33:=r.boost; have r38:=r.tp; have r39:=r.ro
  have r40:=r.one; have r41:=r.sharp; have r42:=r.sharper; have tr:=r.tr
  have red:=r.red; have yr0:=r.yr; have hh:=r.hh
  obtain ⟨r43,r44,r45,r46⟩:=r.nz rfl
  have nonzero:=pr.1 rfl
  obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
  have ext₀:=spec.quo rfl; have he:=spec.new
  simp only[Tag.extra] at he
  obtain ⟨na,nb,⟨nc,nd⟩⟩:=he
  change 0 ≤ 4*k-l-5*s+a+d+2*o-(a%2)+16*i-4*b+P-R+2*(v+2*yy)
  refine uDyg (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (zz:=zz) (y:=y) (g₁:=g₁) (zd:=zd) (P:=P) (rA:=((-yy+g)%2)) (rB:=((xr)%2)) (rC:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear * - r0;omega
  ·clear * - r34;omega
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
  ·clear * - r17;omega
  ·clear * - yr0;omega
  ·clear * - r43;omega
  ·clear * - r44;omega
  ·clear * - r46 r7 r8;omega
  ·clear * - r38;omega
  ·clear * - r39;omega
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
  ·clear * - r18 r19 r41 r8;omega
  ·clear * - r18 r19 r42;omega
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
  ·clear * - ;omega
  ·clear * - ext₀;omega
  ·clear * - ;omega
  ·clear * - nc;omega
  ·clear * - ;omega
  ·clear * - nd;omega
  ·clear * - ;omega
  ·clear * - ;omega
  ·clear * - eu ex na nb;omega
  ·clear * - ;omega
  ·clear * - r32;omega
  ·clear * - r32;omega
  ·clear * - ;omega
  ·clear * - ;omega
  ·clear * - na;omega
  ·clear * - ;omega
  ·clear * - r32;omega
  ·exact hb1
  ·exact hi1
  ·exact he1
  ·exact hH0

theorem uAHr (r:Cell .ha o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)
    (pr:Prior .ha k l s a d o i b yy P R H T v):
    0 ≤ ue7 .ha k l s a d o (a%2) i b yy P R H T v w := by
  have r0:=r.data.site; have r3:=r.bs; have r5:=r.data.leading; have r6:=r.data.middle
  have r7:=r.data.factor; have r8:=r.data.wronskian; have r9:=r.data.plane; have r10:=r.data.plane_upper
  have r11:=r.data.determinant; have r12:=r.data.companion; have r13:=r.data.source; have r15:=r.data.second_source
  have r17:=r.data.denominator; have r18:=r.data.second_factor; have r19:=r.data.second_wronskian; have r20:=r.data.polar
  have r21:=r.data.polar_lower; have r23:=r.data.quartic; have r24:=r.data.fourth; have r25:=r.data.second_companion
  have r26:=r.data.parity37; have r27:=r.g0; have r29:=r.node; have r30:=r.par
  have r31:=r.s0; have r32:=r.ke; have r34:=r.h0; have r35:=r.hc
  have r38:=r.tp; have r39:=r.ro; have r41:=r.sharp; have r42:=r.sharper
  have tr:=r.tr; have red:=r.red; have yr0:=r.yr; have hh:=r.hh
  have la:=r.large
  obtain ⟨r43,r44,r45,r46,r47,dy⟩:=r.ze rfl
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
  change 0 ≤ 46*k-28*l-20*s+20*a+40*d-20*o-8*(a%2)+148*i+74*yy-8*R+16*H+37*v+16*w
  refine uDyf (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%4)) (rB:=((xr+uu)%4)) (rE:=((xr)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear * - r0;omega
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
  ·clear * - r15 r18;omega
  ·clear * - r15 r18;omega
  ·clear * - r18 r44 r6 r7;omega
  ·clear * - r27;omega
  ·clear * - r31;omega
  ·clear * - r17;omega
  ·clear * - red;omega
  ·clear * - r45;omega
  ·clear * - r47;omega
  ·clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
  ·clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
  ·clear * - r38;omega
  ·clear * - r12 r8;omega
  ·clear * - r10 r12 r8 r9;omega
  ·clear * - r10 r21 r8 r9;omega
  ·clear * - r0 r18 r27 r29 r43 r44 r7;omega
  ·clear * - r18 r19 r41 r43 r8;omega
  ·clear * - r18 r19 r42 r43;omega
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
  ·clear * - r32;omega
  ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
  ·clear * - ;omega
  ·clear * - ;omega
  ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
  ·clear * - ;omega
  ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
  ·clear * - ;omega
  ·clear * - ex ey je op we;omega
  ·clear * - ;omega
  ·clear * - ;omega
  ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
  ·clear * - na nb nc nd ne nf;omega
  ·clear * - ex ey je op we;omega
  ·clear * - ;omega
  ·clear * - na nb nc nd ne nf;omega
  ·clear * - r32;omega
  ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
  ·clear * - na nb nc nd ne nf;omega
  ·clear * - ;omega
  ·clear * - ;omega
  ·clear * - na nb nc nd ne nf;omega
  ·clear * - ;omega
  ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
  ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
  ·clear * - na nb nc nd ne nf;omega
  ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
  ·clear * - nd;omega
  ·clear * - ;omega
  ·clear * - ex ey je na nb nc nd ne nf op we;omega
  ·clear * - ex ey je na nb nc nd ne nf op we;omega
  ·clear * - na nb nc nd ne nf;omega
  ·clear * - ex ey je na nb nc nd ne nf op we;omega
  ·clear * - ;omega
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

theorem uAD4 {c:Tag} (r:Cell c o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)
    (p:Prior c k l s a d o i b yy P R H T v):
    0 ≤ ue7 c k l s a d o (a%2) i b yy P R H T v w := by
  cases c with
  | eb => exact uAlU r p
  | ha => exact uAHr r p
  | nr => exact u2t r p
  | _ => exact charge r p

end

section
open scoped Classical BigOperators
open Polynomial ubl ubY ucB ucP ucs
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 1800000
set_option maxRecDepth 6400

theorem uCMM {F:Type} (c:Tag) (set:Finset F) (k l s a d o z i b yy P R H T v w:F→ℤ):
    (∑ x∈set,ue7 c (k x) (l x) (s x) (a x) (d x) (o x) (z x) (i x) (b x) (yy x) (P x) (R x) (H x) (T x) (v x) (w x))=
    ue7 c (∑ x∈set,k x) (∑ x∈set,l x) (∑ x∈set,s x) (∑ x∈set,a x) (∑ x∈set,d x) (∑ x∈set,o x) (∑ x∈set,z x)
     (∑ x∈set,i x) (∑ x∈set,b x) (∑ x∈set,yy x) (∑ x∈set,P x) (∑ x∈set,R x) (∑ x∈set,H x) (∑ x∈set,T x)
     (∑ x∈set,v x) (∑ x∈set,w x):=by
  cases c<;>simp only[ue7,grade,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]

theorem uCML (c:Tag) (k l s a d o z i b yy P R H T v w j V₀ W₀:ℤ)
    (r:0≤ue7 c k l s a d o z i b yy P R H T v w) (ij:i≤j) (vv:v≤V₀) (ww:w≤W₀):
    0≤ue7 c k l s a d o z j b yy P R H T V₀ W₀:=by
  cases c<;>simp only[ue7,grade] at *<;>omega




local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
attribute [local irreducible] Ndom

private theorem nz61 (p:K[X]) (pn:p≠0):planeMap p≠0:=
  fun z=> pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
private noncomputable def uoa (u:G):Finset L:=
  (ratModel u).num.roots.toFinset∪(ratModel u).denom.roots.toFinset
private theorem u3F (u:E) (un:u≠0) (s:Finset L) (h:uoa (ext u)⊆s):
    (∑ x∈s,ord x (ext u))=spatialDegree u:=by
  rw[ujp _ _ (Finset.subset_union_left.trans h) (Finset.subset_union_right.trans h)]
  exact uec jK u un

theorem uBgK {D:ubN} {s:ubh D}
    {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
    (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0) (r:K[X])
    (p2:p^2=(D.gj 2*D.gj 0).derivative)
    (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
    (Rn:R≠0) (Tn:T≠0) (Φn:A.secondPhi B≠0)
    (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
     (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<522963)
    (cap: ∀ i,D.k i≤3)
    (primitive: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
     D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    {c:Tag} {v w:G} (j:Pass A r c v w):
    let k:=spatialDegree (udG p q r)-4*(D.n3:ℤ)
    let l:= -spatialDegree (ud5 s q r)
    let pole:ℤ:=A.secondPhiPoleDegree B
    let i:ℤ:=(D.n0+D.n1:ℕ)
    let a:ℤ:=(D.gj 2).natDegree
    let d:=spatialDegree B.next
    let o:=spatialDegree A.layer.next
    let b:ℤ:=D.n1
    let z:ℤ:=(uby.denominator (D.gj 2)).natDegree
    let y:ℤ:=A.layer.den.natDegree
    0≤ue7 c k l pole a d o z i b y (spatialDegree A.P) (spatialDegree R) D.n3 (spatialDegree T)
     (c.route.cap ((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T) (height A) (spatialDegree R))
     (c.limit (NativeAlphaData.bound4 D s) (distance A) (height A)):=by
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
  have c₃:S₃⊆set:=Finset.subset_union_left.trans Finset.subset_union_right; have c₄:S₄⊆set:=Finset.subset_union_right.trans Finset.subset_union_right; have cd:uoa (ext den)⊆set:=Finset.subset_union_left.trans c₄; have cv:uoa v⊆set:=Finset.subset_union_left.trans (Finset.subset_union_right.trans c₄)
  have crt:uoa (ext R)∪uoa (ext T)⊆set:=
   Finset.subset_union_left.trans (Finset.subset_union_right.trans (Finset.subset_union_right.trans c₄))
  have cw:uoa w⊆set:=
   Finset.subset_union_right.trans (Finset.subset_union_right.trans (Finset.subset_union_right.trans c₄))
  have cr:uoa (ext R)⊆set:=Finset.subset_union_left.trans crt; have tsT:=u3F T Tn set (Finset.subset_union_right.trans crt); have rs:=u3F R Rn set cr; have ct:pΦ⊆set:=Finset.subset_union_left.trans (Finset.subset_union_left.trans c₃)
  have cc:uil D⊆set:=Finset.subset_union_right.trans (Finset.subset_union_left.trans c₃); have co:ui8 D∪lead⊆set:=Finset.subset_union_left.trans (Finset.subset_union_right.trans c₃); have cl:uoa (ext A.layer.next)⊆set:=Finset.subset_union_right.trans (Finset.subset_union_right.trans c₃); have ks:=u3F k (ukF s p q r p2 q2 r2) set ck
  have us:=u3F u (ukT s p0 q r q2 r2) set cu; have fs:=u3F B.next B.next_ne set cf; have ts:=uxK Φ set ct; have three:=uo9 D cap set cc
  have slots:=umP D set; have asum:=u3F a (nz61 _ D.ucc) set ca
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
  have bs:(∑ x∈set,b x)=(D.n1:ℤ):=urE D set (Finset.subset_union_left.trans co); have ls:=u3F A.layer.next A.layer.next_ne _ cl
  let pole (x:L):=((-ord x Φ).toNat:ℤ)
  have zs:(∑ x∈set,pole x)=((A.secondPhiPoleDegree B):ℤ):=by
   dsimp only[pole]
   rw[← Nat.cast_sum,ts]
   rfl
  have pn (x:L):pole x=max 0 (-ord x Φ):=by dsimp only[pole];omega
  let val (x:L):=ord x (ext k)-4*udQ D x
  have vs:(∑ x∈set,val x)=spatialDegree k-4*(D.n3:ℤ):=by
   dsimp only[val]
   rw[Finset.sum_sub_distrib,← Finset.mul_sum,ks,three]
  have ds:(∑ x∈set,ord x (ext den))=(A.layer.den.natDegree:ℤ):=by
   have h:=u3F den (nz61 _ A.layer.den_ne) set cd
   dsimp only[den] at h
   rwa [spatialDegree_algebraMap] at h
  have dv:(∑ x∈set,ord x v)=spatialDegree v:=
   ujp v set (Finset.subset_union_left.trans cv) (Finset.subset_union_right.trans cv)
  have dw:(∑ x∈set,ord x w)=spatialDegree w:=
   ujp w set (Finset.subset_union_left.trans cw) (Finset.subset_union_right.trans cw)
  have ps:(∑ x∈set,ord x (ext A.P))=spatialDegree A.P:=by
   by_cases h:A.P=0
   ·rw[ujp _ _ (Finset.subset_union_left.trans cp) (Finset.subset_union_right.trans cp),
      h,map_zero]
    simp[spatialDegree]
   exact u3F A.P h set cp
  have row (x:L) (_:x∈set):
    0≤ue7 c (val x) (-ord x (ext u)) (pole x) (ord x (ext a)) (ord x (ext B.next))
     (ord x (ext A.layer.next)) (odd x) (ucY D x) (b x) (ord x (ext den))
     (ord x (ext A.P)) (ord x (ext R)) (udQ D x) (ord x (ext T)) (ord x v) (ord x w):=by
   obtain ⟨e,m,π₀,rw₀⟩:=site A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive x j
   rw[pn]
   exact uAD4 rw₀ (prior A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive x j)
  have cost:=Finset.sum_nonneg row; have form:=uCMM c set val (fun x=> -ord x (ext u)) pole (fun x=> ord x (ext a))
     (fun x=>ord x (ext B.next)) (fun x=>ord x (ext A.layer.next)) odd (ucY D) b
     (fun x=>ord x (ext den)) (fun x=>ord x (ext A.P)) (fun x=>ord x (ext R)) (udQ D)
     (fun x=>ord x (ext T)) (fun x=>ord x v) (fun x=>ord x w)
  rw[form,vs,Finset.sum_neg_distrib,us,zs,asum',fs,ls,osum,bs,ds,ps,rs,three,tsT,dv,dw] at cost
  exact uCML _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cost slots j.vc j.lc

end

end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end
section
open ProximityPrize.SubmissionBinaryLower.IntSum67.Hdr74
open ProximityPrize.SubmissionBinaryLower.IntSum67.ubO

open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 12500
set_option maxHeartbeats 145000000

private theorem uDjl {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz rA rB rC:ℤ}
 (A:0≤ -g∨0≤ -yy) (B:0≤ -a-2*d+3*o+i) (C:0≤ -1-d∨0≤ d)
 (D:0≤ yr-uu∨0≤ yr-zz) (J:0≤ -d+o-z+i) (K:0≤ a-o+2*R-T-2*g+uu)
 (L:0≤ yy) (M:0≤ a) (N:0≤ 2*o+4*g-m)
 (Q:0≤ 2+2*w) (V:0≤ -4-yy+g∨0≤ yy-g) (hx62:0≤ l+2*a-o+4*R-2*g+2*yr)
 (a1:0≤ 1-z) (a2:0≤ -2*d+o) (a6:0≤ 1+2*d-o)
 (a7:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m) (b0:0≤ g) (b2:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g)
 (b3:0≤ -xr∨0≤ -yr) (b5:0≤ a-o-yy+R-g+zz) (b6:0≤ 2*w+rA)
 (c0:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m) (c2:0≤ -z∨0≤ -1+z) (c4:0≤ k+2*i-m)
 (c5:0≤ -a+o+yy-R+g-zz) (d0:0≤ 2*a+2*i+4*R+m) (d2:0≤ -d∨0≤ -1+d)
 (d3:0≤ 1-i-H) (d6:0≤ -i∨0≤ -1+i) (d7:0≤ -H∨0≤ -1+H)
 (e1:0≤ -4-yy+g-yr+rA∨0≤ yy-g+yr-rA) (e3:0≤ -k+l-o-2*g∨0≤ -4+k-l+o+2*g) (e5:0≤ -4-k+2*a+2*zz∨0≤ k-2*a-2*zz)
 (f5:0≤ 2-rA) (f6:0≤ b) (f8:0≤ m)
 (gradezero:0≤ 2*k-2*l+a-z+10*i-b+2*w) (h:0≤ -l+2*s-o) (j:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (n:0≤ -k+2*a+4*R-4*H+2*xr) (p:0≤ H) (q:0≤ a-z)
 (t:0≤ -1-R∨0≤ R) (u:0≤ 2+2*w-xr+yr) (v:0≤ i)
 (x:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b) (y:0≤ k+3*i+T):0≤ k-l+2*a+2*d-4*z+7*i+w:=by
 by_contra! bad
 have targetBad:k-l+2*a+2*d-4*z+7*i+w≤ -1:=by clear * - bad;omega
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (bR 12 (bR 6 (bR 3 (bR 1 (lR k) (bR 2 (lR l) (lR s))) (bR 4 (lR a) (bR 5 (lR d) (lR o)))) (bR 9 (bR 7 (lR z) (bR 8 (lR i) (lR b))) (bR 10 (lR yy) (bR 11 (lR R) (lR H))))) (bR 18 (bR 15 (bR 13 (lR T) (bR 14 (lR w) (lR g))) (bR 16 (lR e) (bR 17 (lR m) (lR π₀)))) (bR 21 (bR 19 (lR xr) (bR 20 (lR yr) (lR uu))) (bR 23 (bR 22 (lR zz) (lR rA)) (bR 24 (lR rB) (lR rC))))))
   jFGh
  (jP 2 (jD 529799 0x8ad20127761cff7ee2) (jP 22 (wT4 0xbd50220bf813fa) (jP 28 (jP 31 (jP 15 (wP2 0x163561e4f0a546302) (jD 935052 0x14223219381058067c9cfc793cecbdf259e2)) (jP 0 (wP8 0x87b16d20e103d3f5ec0) (jP 10 (jP 15 (jP 3 (wUA 0x8c653a00cf5428403e9c9684a) (jP 18 (jP 42 (wRO 0x78f0d704160e440c56e787f7dcb7be2) (jP 17 (jP 29 (wMx 0x23b93ca025e7908e31d9fbe3da4b4e0b2) (jP 30 (wSn 0x11aeb21ea7baf214e299d9f1ecf792d5c1b2) (wNu 0x399c922403932d84305a45ce353cbe309d2796012))) (wJ3 0x8ee5b5fc8816147cbd0e4ceb2))) (wMx 0x46758ab8ded1057159f1f3b9d9e132))) (jP 21 (wSs 0x28e325c08fd4902e484c7c3c96919df2) (jP 32 (wJ3 0x5aa520c97868c3f3d7fab012fc2f0) (wUO 0x31eb0a1b21c1010097e9d40d3192f1fe4cd00964cb24)))) (wGm 0x87b16d20e103d3f54c9c0)))) (wCM 0x4d10095cf7ffce2))))
  ⟨⟨⟨⟨⟨A,⟨B,C⟩⟩,⟨D,⟨J,K⟩⟩⟩,⟨⟨L,⟨M,N⟩⟩,⟨Q,⟨V,hx62⟩⟩⟩⟩,⟨⟨⟨a1,⟨a2,a6⟩⟩,⟨a7,⟨b0,b2⟩⟩⟩,⟨⟨b3,⟨b5,b6⟩⟩,⟨c0,⟨c2,c4⟩⟩⟩⟩⟩,⟨⟨⟨⟨c5,⟨d0,d2⟩⟩,⟨d3,⟨d6,d7⟩⟩⟩,⟨⟨e1,⟨e3,e5⟩⟩,⟨f5,⟨f6,f8⟩⟩⟩⟩,⟨⟨⟨gradezero,⟨h,j⟩⟩,⟨n,⟨p,q⟩⟩⟩,⟨⟨t,⟨u,v⟩⟩,⟨⟨x,y⟩,⟨bad,targetBad⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
section
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w:ℤ}
theorem row62h (r:Cell .tilt o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .tilt k l s a d o i b yy P R H T v):
 0≤ k-l+2*a+2*d-4*(a%2)+7*i+w:=by
 have oldgrade:=row_h r pr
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
 obtain ⟨r43,r44,r45,r46,r47,dy⟩:=r.ze rfl
 obtain ⟨J,W,je,we,op⟩:=loc_old r.raw rfl
 simp only[Tag.route,Route.point] at op
 obtain ⟨previous,Ext,old₁,old₂⟩:=pr.2 rfl
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,ng,nh,ni,nj,nk⟩:=he
 subst zd
 refine uDjl (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((yr)%4)) (rB:=((xr)%4)) (rC:=((uu)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - red;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - ;omega
 ·clear * - tw;omega
 ·clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
 ·clear * - eu;omega
 ·clear * - r17;omega
 ·clear * - r5;omega
 ·clear * - r10 r8;omega
 ·clear * - na nb nc nd ne nf ni;omega
 ·clear * - na nb nc nd ne nf ng;omega
 ·clear * - ey;omega
 ·clear * - ;omega
 ·clear * - r15 r18;omega
 ·clear * - r15 r18;omega
 ·clear * - r12 r8;omega
 ·clear * - r27;omega
 ·clear * - r8 tr;omega
 ·clear * - tz;omega
 ·clear * - ez;omega
 ·clear * - na nb nc nd ne nf ni;omega
 ·clear * - r20 r8;omega
 ·clear * - ;omega
 ·clear * - r11;omega
 ·clear * - ez;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - ;omega
 ·clear * - r35;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - na nb nc nd ne nf ng;omega
 ·clear * - ex ey nc nd;omega
 ·clear * - ex nc nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - r3;omega
 ·clear * - r9;omega
 ·simp only[grade] at oldgrade;linarith only[oldgrade]
 ·clear * - r45;omega
 ·clear * - ey;omega
 ·clear * - ex;omega
 ·clear * - r34;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - na nb nc nd ne nf nj;omega
 ·clear * - r0;omega
 ·clear * - previous;omega
 ·clear * - r38;omega
end

private theorem uDjk {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (G:0≤ 2*a+2*i+4*R+m) (J:0≤ H) (K:0≤ -s∨0≤ l-2*s+o)
 (N:0≤ i) (P:0≤ b) (Q:0≤ 2-rA)
 (V:0≤ 2*o+4*g-m) (hx62:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m) (a0:0≤ 1-z)
 (a1:0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ -1+g∧0≤ -1-2*d+o) (a3:0≤ -4-3*yy-R+T+3*g+rA∨0≤ 3*yy+R-T-3*g-rA) (a5:0≤ -g∨0≤ -yy)
 (a7:0≤ -i+e) (b1:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b) (b2:0≤ 6*k-3*s+2*a+d+22*i-4*b+5*v)
 (b4:0≤ uu-zz∨0≤ -yr+uu) (c2:0≤ l+2*a-o+4*R-2*g+2*yr) (d1:0≤ 27*k-l-6*s+9*a+6*d-3*o-5*z+86*i+28*v)
 (d2:0≤ -a+o-2*R+T+2*g-uu) (d3:0≤ m) (d5:0≤ -2*l+4*i+3*m)
 (d7:0≤ 1-e) (d8:0≤ a) (e0:0≤ -2*d+o)
 (e2:0≤ a-o-yy+R-g+zz) (extra5:0≤ z) (gradeone:0≤ 253*k-254*s+260*a-180*d+234*o+180*z+660*i-240*b+50*yy-100*H+100*v)
 (gradezero:0≤ 2*k-s+a+d-z+7*i+yy+2*v) (h:0≤ 2-R-T+2*v) (p:0≤ yy)
 (r:0≤ k+3*i+T) (t:0≤ -R-T+2*v+rA) (w:0≤ k+2*i-m)
 (y:0≤ -a-2*d+3*o+i):0≤ 2*k-s+a-d+o+6*i+2*v:=by
 by_contra! bad
 have targetBad:2*k-s+a-d+o+6*i+2*v≤ -1:=by clear * - bad;omega
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (bR 11 (bR 5 (bR 2 (bR 1 (lR k) (lR l)) (bR 3 (lR s) (bR 4 (lR a) (lR d)))) (bR 8 (bR 6 (lR o) (bR 7 (lR z) (lR i))) (bR 9 (lR b) (bR 10 (lR yy) (lR R))))) (bR 17 (bR 14 (bR 12 (lR H) (bR 13 (lR T) (lR v))) (bR 15 (lR g) (bR 16 (lR e) (lR m)))) (bR 20 (bR 18 (lR π₀) (bR 19 (lR xr) (lR yr))) (bR 21 (lR uu) (bR 22 (lR zz) (lR rA))))))
   jFGi
  (jP 2 (jP 9 (wZU 0x16e3001c3f0fc8a20b2f70f8bdf99c7dbfc5a62) (jP 9 (jP 10 (wUG 0xc9eae344da033818e48fafc3fb2) (jP 15 (jD 918417 0x76a382689b7610806a0076c3807e309f64cf87770986791a) (wNw 0xfd26f24cd61708be3041354da0f87d7fd3a))) (jP 11 (wA 0x812816) jGAj9))) (jP 11 (jP 7 (wZt 0x85e5635914e5af04384fc1c4798609fdb0471f8edfbad2d2) (jP 15 (jD 2012052 0x4041d0d613a440b036a09d20a2d605c014c9850a33a41f5219b3da382563e847dcf8f9d26b416d3a208f6a) (jD 1475474 0xca7db6485e697c1f587cf09e3b60c60da44611576e051c7d3ed9d77b364952))) (jP 9 (jD 1159 0x388d200f19) (jP 9 (jP 7 (wZt 0x85e5635914e5af04384fc1c4798609fdb0471faedf9ad2d2) (jD 1876882 0x7fff46e89ce72739c8365369c9e27160964a8b26dfe23e50b47f4577cfaf15de6c139e7108a9a)) jGAj9))))
  ⟨⟨⟨⟨⟨G,J⟩,⟨K,N⟩⟩,⟨⟨P,Q⟩,⟨V,⟨hx62,a0⟩⟩⟩⟩,⟨⟨⟨a1,a3⟩,⟨a5,a7⟩⟩,⟨⟨b1,b2⟩,⟨b4,⟨c2,d1⟩⟩⟩⟩⟩,⟨⟨⟨⟨d2,d3⟩,⟨d5,d7⟩⟩,⟨⟨d8,e0⟩,⟨e2,⟨extra5,gradeone⟩⟩⟩⟩,⟨⟨⟨gradezero,h⟩,⟨p,r⟩⟩,⟨⟨t,w⟩,⟨y,⟨bad,targetBad⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
section
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w:ℤ}
theorem row62g (r:Cell .eb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .eb k l s a d o i b yy P R H T v):
 0≤ 2*k-s+a-d+o+6*i+2*v:=by
 have oldgrade:=row_g r pr
 have newgrade:=uAD4 r pr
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
 obtain ⟨r43,r44,r45,r46,r47,dy⟩:=r.ze rfl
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
 refine uDjk (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r34;omega
 ·clear * - r47;omega
 ·clear * - r0;omega
 ·clear * - r3;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - r10 r8;omega
 ·clear * - r18 r19 r41 r43 r8;omega
 ·clear * - ;omega
 ·clear * - r0 r18 r27 r29 r43 r44 r7;omega
 ·clear * - ex ey je na nb nc nd ne nf ng nh op we;omega
 ·clear * - red;omega
 ·clear * - r0;omega
 ·clear * - previous;omega
 ·clear * - pd;omega
 ·clear * - tu;omega
 ·clear * - ey;omega
 ·clear * - pe;omega
 ·clear * - eu;omega
 ·clear * - r9;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r0;omega
 ·clear * - r5;omega
 ·clear * - r15 r18;omega
 ·clear * - ez;omega
 ·clear * - ;omega
 ·simp only[ue7] at newgrade;linarith only[newgrade]
 ·simp only[grade] at oldgrade;linarith only[oldgrade]
 ·clear * - ex ey je op we;omega
 ·clear * - r17;omega
 ·clear * - r38;omega
 ·clear * - ex ey je op we;omega
 ·clear * - r11;omega
 ·clear * - r18 r44 r6 r7;omega
end

section
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w:ℤ}
theorem row62k (r:Cell .four o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .four k l s a d o i b yy P R H T v):
 0≤ 3*k-2*s+a+d+(a%2)+8*i+v:=by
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
 obtain ⟨r43,r44,r45,r46,r47,dy⟩:=r.ze rfl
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
 have na:=he
 subst zd
 refine uDjo (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%8)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - ey;omega
 ·clear * - r11;omega
 ·clear * - r0;omega
 ·clear * - r18 r23 r44 r7;omega
 ·clear * - ex;omega
 ·clear * - r45;omega
 ·clear * - ex ey je op we;omega
 ·clear * - eu;omega
 ·clear * - ey;omega
 ·clear * - tz;omega
 ·clear * - r18 r23 r44 r6 r7 r9;omega
 ·clear * - r18 r19 r41 r43 r8;omega
 ·clear * - ex;omega
 ·clear * - r12 r8;omega
 ·clear * - ex ey je op we;omega
 ·clear * - r32;omega
 ·clear * - ;omega
 ·clear * - pa;omega
 ·clear * - ex ey je op we;omega
 ·clear * - r20 r8;omega
 ·clear * - ex ey je op we;omega
 ·clear * - r24;omega
 ·clear * - la;omega
 ·clear * - hh;omega
 ·clear * - ex ey je op we;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r39;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - ;omega
 ·clear * - ex ey je op we;omega
 ·clear * - r35;omega
 ·clear * - tu;omega
 ·clear * - ex ey je op we;omega
 ·clear * - pb;omega
 ·clear * - pc;omega
 ·clear * - ex ey je op we;omega
 ·clear * - r15 r18;omega
 ·clear * - ;omega
 ·clear * - r5;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ex ey je op we;omega
 ·clear * - r17;omega
 ·clear * - r10 r8;omega
 ·clear * - pd;omega
 ·clear * - ;omega
 ·clear * - ex ey je op we;omega
 ·clear * - red;omega
 ·clear * - r0;omega
 ·clear * - pe;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - tx;omega
 ·clear * - ex ey je op we;omega
 ·clear * - r34;omega
 ·clear * - ez;omega
 ·clear * - r3;omega
 ·clear * - ex ey je op we;omega
 ·clear * - r47;omega
 ·clear * - previous;omega
 ·clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
 ·clear * - r9;omega
 ·clear * - r0 r18 r27 r29 r43 r44 r7;omega
 ·clear * - r31;omega
 ·clear * - r15 r18;omega
 ·clear * - ;omega
 ·clear * - r38;omega
 ·clear * - r0;omega
 ·clear * - r27;omega
 ·clear * - r5;omega
end

private theorem uDjp {k l s a d o z i b yy R H T g e m π₀ xr yr uu zz:ℤ}
 (A:0≤ -2*d+o) (B:0≤ 1-z) (C:0≤ -b∨0≤ -1+b)
 (D:0≤ 2*a+2*i+4*R+m) (E:0≤ k-2*a-4*R+4*H-2*xr) (G:0≤ a-z)
 (I:0≤ -R+T∨0≤ -8+R-T) (L:0≤ 1+4*R-e+π₀) (P:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g)
 (S:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g) (U:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m) (W:0≤ k+3*i+T)
 (hx62:0≤ 7*k-2*l-5*s+2*a-2*z+24*i-8*b+R) (a0:0≤ 1-e) (a1:0≤ a)
 (a2:0≤ -g∨0≤ -yy) (a3:0≤ -b∨0≤ -a∨0≤ -2+a∨0≤ 1+k∨0≤ R) (a4:0≤ -k+2*a+4*R-4*H+2*xr)
 (a5:0≤ -d∨0≤ -1+d) (a6:0≤ yy-g∨0≤ -4-yy+g) (a7:0≤ -a-2*d+3*o+i)
 (a9:0≤ yy) (b1:0≤ -2*l+4*i+3*m) (b2:0≤ 9*k-l-10*s+2*a+4*d-o-3*z+31*i+3*H)
 (b4:0≤ g) (b5:0≤ -1-d∨0≤ d) (b6:0≤ 2*o+4*g-m)
 (b8:0≤ 1+2*d-o) (c:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m) (c1:0≤ -H+e)
 (c4:0≤ l+o+2*T+2*g∨0≤ -2*yy-2*R+2*T+2*g) (c5:0≤ -4+k+2*z-xr∨0≤ -k-2*z+xr) (d0:0≤ l+2*a-o+4*R-2*g+2*yr)
 (d2:0≤ m) (d4:0≤ b) (d7:0≤ 17*k-22*s+5*a+6*d-5*z+58*i-8*b+yy+2*R+5*H)
 (extra0:0≤ i) (extra12:0≤ s) (gradezero:0≤ 7*k-l-7*s+2*a+3*d-o-z+23*i-8*b+R+H)
 (h:0≤ i-b) (j:0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ -1+g∧0≤ -1-2*d+o) (n:0≤ -i+e)
 (new23:0≤ -s∨0≤ -1+s) (new25:0≤ -z∨0≤ -1+z) (new27:0≤ -o∨0≤ -1+o)
 (new6:0≤ -xr∨0≤ -yr) (r:0≤ 1-i-H) (u:0≤ a+3*i-π₀∨0≤ 4*i-e+4*m-π₀∨0≤ 2*a+2*d-3*o+2*i+2*m-π₀)
 (v:0≤ -l+2*s-o) (w:0≤ H) (x:0≤ -4-xr∨0≤ xr)
 (y:0≤ k+2*i-m):0≤ 10*k-6*l+3*a+4*d-6*o-11*z+49*i-21*b+2*R+9*H:=by
 by_contra! bad
 have targetBad:10*k-6*l+3*a+4*d-6*o-11*z+49*i-21*b+2*R+9*H≤ -1:=by clear * - bad;omega
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (bR 10 (bR 5 (bR 2 (bR 1 (lR k) (lR l)) (bR 3 (lR s) (bR 4 (lR a) (lR d)))) (bR 7 (bR 6 (lR o) (lR z)) (bR 8 (lR i) (bR 9 (lR b) (lR yy))))) (bR 15 (bR 12 (bR 11 (lR R) (lR H)) (bR 13 (lR T) (bR 14 (lR g) (lR e)))) (bR 18 (bR 16 (lR m) (bR 17 (lR π₀) (lR xr))) (bR 19 (lR yr) (bR 20 (lR uu) (lR zz))))))
   jFGj
  (jP 43 (jD 1468042 0x24c1f409f780596449181784904ca4d81d7fd45eb) (jP 31 (jP 9 (jP 25 jGHR (jP 8 (jD 1070476 0x30cae0b9187237e1408e63fcf0fca6579e5f0488) (jP 44 (wZu 0x24783a9a974a336c8059c6763e4702bec12b8e03ffd0248) (jP 50 (wGq 0x60f8245453898c5e22a304b3868e73be316a93cf8b0288) (jD 939404 0x10ea02c8c3237c0010cc7f39df925414e7dc9))))) (jP 25 jGHR (jP 9 (jP 8 (jP 18 (jD 1074318 0xc6b705d16745fb5e5bc0789a00ff979e1fd597a2f0188) (jP 10 (jP 47 (wI8 0x30d5c03e6e0d38a7d1c53f194a78bfe747fcf53a700fc04a8) (jP 47 (wBB 0xc1f05dc1e33834e26f438a7e3e24c5cf3a3f33cee8e01f8208) (wGa 0x2c2f84e705cc7873744ff2f1d893cb379d1f3c03fcb353dd782f0548))) (wND 0x309f8bb83a31d3d27e5e3600ff8f3c3facf3f83c008))) (jP 42 (wIq 0xe2620478d75919b4e50b180842387b2e75bf84a722e33f180c88) (jP 18 (jD 787598 0x3c00587d0a6c9650408901ff91d6f6693cfe259) (jP 10 (jP 50 (jD 787343 0x1142f6c2379454aa4248a01fca39dd504fc514850047) (jD 1340814 0xc86c488862c241f0bf802451859f0dcd9cefdc4bb284fc2fc8)) (wFx 0x5098c5560b447d2293395c6800ff65804783e2cd9f00b8008))))) (jP 6 (jP 8 (jP 18 (jD 1074319 0x635b82e8b3a2fdaf15e33c4d007fcbcf0feacbd1780c0de6) (wKt 0xc6ee05f18e9e95f6629fcc79e1fd67a17c003e6)) (jP 44 (wLe 0x36102a281cb12cf624ad434f3a9f4f932bb80ff4b24b6) (jP 18 (jP 42 (wB6 0x3064113513b224c1220b6629e873a9fe827b52c579ef01c0bc6) (wY5 0xf00161f429b2294d022407fe475bd9a4f3f894a56)) (wZv 0x58d57025624749d29b982248a61cb3e787e566684ac020e66)))) (jP 2 (jP 45 (jD 930700 0x86860c40478f01fe285aa8d24e9f204de9a0a) (jP 30 (jP 15 (wRo 0x3434c412b8c258c510ba000087986c781474bdae63ae8c8d632) (jP 19 (jD 795790 0xc6cc16c790440050023e0e09e2f558c4c66) (wFx 0x286ab041b1c37d32360310820386a96b9e1f295a5aa6a9))) (wZa 0x386ad04fc6e5951e1b4a9406e70b1d2fb72904e04bc466bb2))) (jD 796042 0x41ad01b46106d2281b73f5f43462)))))) (jP 16 (jP 45 (jD 787851 0x143b07103691c9b3c03c7fcc34af177b0) (jP 28 (jP 47 jGAkA (jP 25 jGHR (jP 47 jGAkB jGAkC))) (jP 25 jGHR (jP 28 jGAkD jGAkE)))) (jP 16 (wC 0xc0a820856) (jP 28 (jP 47 jGAkA (jP 25 jGHR (jP 47 (jP 45 (jD 529035 0x7574c027021c603a9895b80bd207f) jGAkB) jGAkC))) (jP 28 (jP 25 jGHR (jP 45 (jP 16 (jP 47 (wA7 0x1320732083a9f07ad710) (jP 47 (wAu 0x26230810753f03cb428b50) (wBn 0x990a0c041d4f83d688590))) (jP 16 (jD 132484 0x6b390) (wGQ 0x223b2dc00eb7c0fad5cf0))) jGAkD)) jGAkE))))))
  ⟨⟨⟨⟨⟨A,⟨B,C⟩⟩,⟨D,⟨E,G⟩⟩⟩,⟨⟨I,⟨L,P⟩⟩,⟨⟨S,U⟩,⟨W,hx62⟩⟩⟩⟩,⟨⟨⟨a0,⟨a1,a2⟩⟩,⟨⟨a3,a4⟩,⟨a5,a6⟩⟩⟩,⟨⟨a7,⟨a9,b1⟩⟩,⟨⟨b2,b4⟩,⟨b5,b6⟩⟩⟩⟩⟩,⟨⟨⟨⟨b8,⟨c,c1⟩⟩,⟨c4,⟨c5,d0⟩⟩⟩,⟨⟨d2,⟨d4,d7⟩⟩,⟨⟨extra0,extra12⟩,⟨gradezero,h⟩⟩⟩⟩,⟨⟨⟨j,⟨n,new23⟩⟩,⟨⟨new25,new27⟩,⟨new6,r⟩⟩⟩,⟨⟨u,⟨v,w⟩⟩,⟨⟨x,y⟩,⟨bad,targetBad⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
section
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w:ℤ}
theorem row62l (r:Cell .eight o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .eight k l s a d o i b yy P R H T v):
 0≤ 10*k-6*l+3*a+4*d-6*o-11*(a%2)+49*i-21*b+2*R+9*H:=by
 have oldgrade:=row_l r pr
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
 obtain ⟨r43,r44,r45,r46,r47,dy⟩:=r.ze rfl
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
 have na:=he
 subst zd
 refine uDjp (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r15 r18;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - ex;omega
 ·clear * - r5;omega
 ·clear * - ex ey je op we;omega
 ·clear * - r39;omega
 ·clear * - r8 tr;omega
 ·clear * - r18 r25 r43;omega
 ·clear * - r12 r8;omega
 ·clear * - r38;omega
 ·clear * - pc;omega
 ·clear * - r0;omega
 ·clear * - r5;omega
 ·clear * - red;omega
 ·clear * - r0 r11 r3 r40 r9;omega
 ·clear * - ex;omega
 ·clear * - ;omega
 ·clear * - ex ey je op we;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r17;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - pa;omega
 ·clear * - r27;omega
 ·clear * - ;omega
 ·clear * - r10 r8;omega
 ·clear * - r15 r18;omega
 ·clear * - r0 r3 r33;omega
 ·clear * - hh;omega
 ·clear * - la;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ey;omega
 ·clear * - r9;omega
 ·clear * - r3;omega
 ·clear * - pd;omega
 ·clear * - r0;omega
 ·clear * - r31;omega
 ·simp only[grade] at oldgrade;linarith only[oldgrade]
 ·clear * - r3;omega
 ·clear * - r0 r18 r27 r29 r43 r44 r7;omega
 ·clear * - r0;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - tx ty tz;omega
 ·clear * - r35;omega
 ·clear * - r18 r23 r44 r7;omega
 ·clear * - r45;omega
 ·clear * - r34;omega
 ·clear * - ex ey je op we;omega
 ·clear * - r11;omega
end

section
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w:ℤ}
theorem row62i (r:Cell .ha o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .ha k l s a d o i b yy P R H T v):
 0≤ 12*k-17*s+6*a-d+7*o-11*(a%2)+49*i-2*b+22*yy-R+2*H+2*T+11*v+2*w:=by
 have oldgrade:=row_i r pr
 have newgrade:=uAD4 r pr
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
 obtain ⟨r43,r44,r45,r46,r47,dy⟩:=r.ze rfl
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
 refine uDjm (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%4)) (rB:=((xr+uu)%4)) (rD:=((R-T+xr+uu)%4)) (rE:=((xr)%4)) (rF:=((yr)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - ;omega
 ·clear * - r34;omega
 ·clear * - ;omega
 ·clear * - r11;omega
 ·clear * - ex nc;omega
 ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear * - r27;omega
 ·clear * - ez;omega
 ·clear * - r3;omega
 ·clear * - pc;omega
 ·clear * - r5;omega
 ·clear * - ex ey je op we;omega
 ·clear * - r38;omega
 ·clear * - ex;omega
 ·clear * - r35;omega
 ·clear * - ;omega
 ·clear * - eu;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je op we;omega
 ·clear * - r18 r19 r41 r43 r8;omega
 ·clear * - r18 r25 r43;omega
 ·clear * - r12 r8;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - eu;omega
 ·clear * - pe;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear * - r32;omega
 ·clear * - ;omega
 ·clear * - r0;omega
 ·clear * - red;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - la;omega
 ·clear * - na nb nc nd ne nf nl;omega
 ·clear * - ex;omega
 ·clear * - tz;omega
 ·clear * - ey;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ez;omega
 ·clear * - r47;omega
 ·clear * - na nb nc nd ne nf nl;omega
 ·clear * - tu;omega
 ·clear * - ;omega
 ·clear * - nd;omega
 ·clear * - r0;omega
 ·clear * - ty;omega
 ·clear * - r10 r8;omega
 ·clear * - ;omega
 ·clear * - hh;omega
 ·clear * - nf;omega
 ·clear * - ;omega
 ·clear * - r31;omega
 ·clear * - r9;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - ;omega
 ·clear * - r0 r18 r27 r29 r43 r44 r7;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - tx;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - ex ey je op we;omega
 ·clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
 ·clear * - pa;omega
 ·clear * - ;omega
 ·clear * - pb;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - r15 r18;omega
 ·clear * - previous;omega
 ·clear * - ;omega
 ·simp only[ue7] at newgrade;linarith only[newgrade]
 ·simp only[grade] at oldgrade;linarith only[oldgrade]
 ·clear * - ey;omega
 ·clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
 ·clear * - ;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - r3;omega
 ·clear * - pd;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear * - ;omega
 ·clear * - ex ey je op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - ;omega
 ·clear * - r15 r18;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - r45;omega
 ·clear * - na nb nc nd ne nf nh;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - r17;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear * - r0;omega
 ·clear * - tw;omega
end

private theorem uDjn {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA rB rC:ℤ}
 (F:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v) (J:0≤ 1-z) (d4:0≤ -2*d+o)
 (f9:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b) (gradezero:0≤ 2*k-l-s+a+2*d-o-z+7*i-3*b+2*yy+v) (h:0≤ i-b)
 (p:0≤ a-z) (t:0≤ -l+2*s-o):0≤ 2*k-l-s+a-2*z+8*i-2*b+2*yy+v:=by
 by_contra! bad
 have targetBad:2*k-l-s+a-2*z+8*i-2*b+2*yy+v≤ -1:=by clear * - bad;omega
 linarith only[F,J,d4,f9,gradezero,h,p,t,targetBad]
section
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w:ℤ}
theorem row62j (r:Cell .hb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .hb k l s a d o i b yy P R H T v):
 0≤ 2*k-l-s+a-2*(a%2)+8*i-2*b+2*yy+v:=by
 have oldgrade:=row_j r pr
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
 obtain ⟨r43,r44,r45,r46,r47,dy⟩:=r.ze rfl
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
 obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,ng,⟨nh,ni⟩⟩:=he
 subst zd
 refine uDjn (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%4)) (rB:=((xr)%4)) (rC:=((yr)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - pc;omega
 ·clear * - ;omega
 ·clear * - r15 r18;omega
 ·clear * - previous;omega
 ·simp only[grade] at oldgrade;linarith only[oldgrade]
 ·clear * - r3;omega
 ·clear * - r5;omega
 ·clear * - r45;omega
end

private theorem uDjj {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz rA rB rC rD:ℤ}
 (F:0≤ k+3*i+T) (I:0≤ -i+e) (S:0≤ 1+4*R-e+π₀)
 (a0:0≤ 1+2*d-o) (a5:0≤ a+3*i-π₀∨0≤ 4*i-e+4*m-π₀∨0≤ 2*a+2*d-3*o+2*i+2*m-π₀) (a9:0≤ -2*l+4*i+3*m)
 (c5:0≤ 1-i-H) (c6:0≤ z) (d6:0≤ a)
 (d7:0≤ 1+2*d+i) (e3:0≤ -i∨0≤ -1+i) (extra2:0≤ i-b)
 (extra22:0≤ π₀+4*T+1) (f0:0≤ 2*o+4*g-m) (f2:0≤ -2-k∨0≤ k)
 (g9:0≤ 1-e) (h:0≤ -a-2*d+3*o+i) (h0:0≤ m)
 (n:0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ -1+g∧0≤ -1-2*d+o) (new31:0≤ -b∨0≤ a-1∨0≤ k+2*i-1) (new32:0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (new38:0≤ a-z-2∨0≤ z-a) (p:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g) (r:0≤ k+2*i-m)
 (v:0≤ i):0≤ 2*k+d+z+7*i-2*b+2*T:=by
 by_contra! bad
 have targetBad:2*k+d+z+7*i-2*b+2*T≤ -1:=by clear * - bad;omega
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (bR 13 (bR 6 (bR 3 (bR 1 (lR k) (bR 2 (lR l) (lR s))) (bR 4 (lR a) (bR 5 (lR d) (lR o)))) (bR 9 (bR 7 (lR z) (bR 8 (lR i) (lR b))) (bR 11 (bR 10 (lR yy) (lR R)) (bR 12 (lR H) (lR T))))) (bR 19 (bR 16 (bR 14 (lR w) (bR 15 (lR g) (lR e))) (bR 17 (lR m) (bR 18 (lR π₀) (lR xr)))) (bR 22 (bR 20 (lR yr) (bR 21 (lR uu) (lR zz))) (bR 24 (bR 23 (lR rA) (lR rB)) (bR 25 (lR rC) (lR rD))))))
   jFGk
  (jP 19 (wE1 0xb40814d9ecfd3) (jP 20 (wE1 0xb80814d9ebfd4) (jP 18 (wCM 0x5b840a5819edfd2) (jP 19 (jP 21 (jP 10 (wVx 0x3909cd9a2e7b3c44a) (jP 18 (jD 394761 0x698060fc785c07bd5fc08a5) (jP 4 (jP 22 (wQE 0x34819071aa1f9207071eafe0cae5534) (jD 787342 0x4d2f8c6489dac3f03958f673c049f00fe8a4c)) (jP 4 (jP 20 (jP 22 (wQJ 0x690320e3520fc9038119eafe04213e5ca934) (wIX 0xd30641c6887e0c38247abf8202717df1524)) jGAkF) (jP 20 (jP 22 (wMO 0x34aa641c6a87e481c1c7abf830279e5534) (wMO 0x34e19071e07e0c387b3f8101f17df1524)) (jP 22 (wWJ 0xb961942e6c0792006033d5e30004e4ca94) (wWJ 0xb949902e6b0780454433d3e31789dc6a44))))))) (wHL 0x348041f3a0c073d5f6193)) (jP 14 (wJ 0xa01207283c826) (jP 4 (jD 930954 0x23c889c0479302399a9339f1f27984) (jP 4 (jP 20 (wRB 0x3a0620aa1ecfc24244) jGAkF) (jP 20 (wDo 0x3cc6079b9a939ebf824a44) (wVy 0xe4980e6cd133d7e54c84)))))))))
  ⟨⟨⟨⟨F,⟨I,S⟩⟩,⟨a0,⟨a5,a9⟩⟩⟩,⟨⟨c5,⟨c6,d6⟩⟩,⟨⟨d7,e3⟩,⟨extra2,extra22⟩⟩⟩⟩,⟨⟨⟨f0,⟨f2,g9⟩⟩,⟨⟨h,h0⟩,⟨n,new31⟩⟩⟩,⟨⟨new32,⟨new38,p⟩⟩,⟨⟨r,v⟩,⟨bad,targetBad⟩⟩⟩⟩⟩
  (by decide +kernel)
section
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w:ℤ}
theorem row62c (r:Cell .qa o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .qa k l s a d o i b yy P R H T v):
 0≤ 2*k+d+(a%2)+7*i-2*b+2*T:=by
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
 obtain ⟨r43,r44,r45,r46,r47,dy⟩:=r.ze rfl
 obtain ⟨J,W,je,we,op⟩:=loc_old r.raw rfl
 simp only[Tag.route,Route.point] at op
 obtain ⟨previous,Ext,old₁,old₂⟩:=pr.2 rfl
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨na,nb,⟨nc,nd,ne,nf,ng⟩⟩:=he
 subst zd
 refine uDjj (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%2)) (rB:=((xr+uu)%2)) (rC:=((xr)%2)) (rD:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r38;omega
 ·clear * - r0;omega
 ·clear * - r39;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r23 r44 r7;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r35;omega
 ·clear * - ;omega
 ·clear * - r5;omega
 ·clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
 ·clear * - ;omega
 ·clear * - r3;omega
 ·clear * - r24;omega
 ·clear * - r10 r8;omega
 ·clear * - r32;omega
 ·clear * - r0;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r9;omega
 ·clear * - r0 r18 r27 r29 r43 r44 r7;omega
 ·clear * - r33 r9 r3 r0 r5;omega
 ·clear * - r33 r9 r3 r0 r5;omega
 ·clear * - ;omega
 ·clear * - r8 tr;omega
 ·clear * - r11;omega
 ·clear * - r0;omega
end

section
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w:ℤ}
theorem row62q (r:Cell .nq o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .nq k l s a d o i b yy P R H T v):
 0≤ 12*k-4*l-10*s+a+4*d-(a%2)+49*i-8*b+4*P-2*R+T+2*w:=by
 have oldgrade:=row_q r pr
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
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨na,nb,⟨nc,nd,ne,nf,ng⟩⟩:=he
 refine uDjq (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (y:=y) (g₁:=g₁) (zd:=zd) (P:=P) (rA:=((xr+uu)%2)) (rB:=((xr)%2)) (rC:=((-yy+g)%2)) (rD:=((yr)%2)) (rE:=((-yy+g+xr+yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r6 r7;omega
 ·clear * - r18 r30 r45;omega
 ·clear * - r0 r18 r28 r29;omega
 ·clear * - tw;omega
 ·clear * - r18 r19 r42;omega
 ·clear * - ez;omega
 ·clear * - r3;omega
 ·clear * - r0;omega
 ·clear * - yr0;omega
 ·clear * - r13;omega
 ·clear * - r32;omega
 ·clear * - r12 r8;omega
 ·clear * - r18 r30;omega
 ·clear * - r0;omega
 ·clear * - ;omega
 ·clear * - nb;omega
 ·clear * - r18 r25;omega
 ·clear * - na r32;omega
 ·clear * - ;omega
 ·clear * - ex r45;omega
 ·clear * - r20 r8;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - nonzero;omega
 ·clear * - ;omega
 ·clear * - r17;omega
 ·clear * - r8 tr;omega
 ·clear * - r28;omega
 ·clear * - ex;omega
 ·clear * - r23 r6 r7 r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r46 r7 r8;omega
 ·clear * - ex;omega
 ·clear * - r5;omega
 ·clear * - eu;omega
 ·clear * - r24;omega
 ·clear * - ty;omega
 ·clear * - r18 r25;omega
 ·clear * - r18 r19 r41 r8;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r0;omega
 ·clear * - r35;omega
 ·clear * - nb;omega
 ·clear * - ;omega
 ·clear * - r27;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r39;omega
 ·clear * - hh;omega
 ·clear * - ;omega
 ·clear * - r5;omega
 ·clear * - r9;omega
 ·clear * - ;omega
 ·clear * - r15 r18;omega
 ·clear * - ;omega
 ·clear * - r45;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·simp only[grade] at oldgrade;linarith only[oldgrade]
 ·clear * - r11;omega
 ·clear * - ;omega
 ·clear * - r13;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r32;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - na r32;omega
 ·clear * - eu ex na;omega
 ·clear * - ey;omega
 ·clear * - r15 r18;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r43;omega
 ·clear * - ;omega
 ·clear * - r38;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - ;omega
 ·clear * - r0 r18 r27 r29;omega
 ·clear * - r45;omega
 ·clear * - nd;omega
 ·clear * - r45;omega
 ·clear * - r44;omega
end

section
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w:ℤ}
theorem row62r (r:Cell .nr o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .nr k l s a d o i b yy P R H T v):
 0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*(a%2)+299*i-48*b+48*yy+5*P-8*R+T+24*v:=by
 have oldgrade:=row_r r pr
 have newgrade:=uAD4 r pr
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
 refine uDjr (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (y:=y) (g₁:=g₁) (zd:=zd) (P:=P) (rA:=((-yy+g)%2)) (rB:=((xr)%2)) (rC:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r18 r19 r42;omega
 ·clear * - ey;omega
 ·clear * - tw;omega
 ·clear * - r0 r18 r28 r29;omega
 ·clear * - nonzero;omega
 ·clear * - r0 r3 r33;omega
 ·clear * - eu;omega
 ·clear * - nc;omega
 ·clear * - r24;omega
 ·clear * - r0;omega
 ·clear * - ;omega
 ·clear * - r11;omega
 ·clear * - r0 r18 r27 r29;omega
 ·clear * - r0;omega
 ·clear * - r12 r8;omega
 ·clear * - r35;omega
 ·clear * - r44;omega
 ·clear * - r5;omega
 ·clear * - r17;omega
 ·clear * - tu;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r34;omega
 ·clear * - r0 r11 r3 r40 r9;omega
 ·clear * - r11 r9;omega
 ·clear * - eu;omega
 ·clear * - r10 r8;omega
 ·clear * - r28;omega
 ·clear * - r6 r7;omega
 ·clear * - ey;omega
 ·clear * - r27;omega
 ·clear * - r18 r19 r41 r8;omega
 ·clear * - ex;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r13;omega
 ·clear * - r18 r25;omega
 ·clear * - nd;omega
 ·clear * - r0 r3 r33 r5;omega
 ·clear * - ;omega
 ·clear * - red;omega
 ·clear * - ty;omega
 ·clear * - r46 r7 r8;omega
 ·clear * - tz;omega
 ·clear * - ex;omega
 ·clear * - ez;omega
 ·clear * - nc;omega
 ·clear * - r0;omega
 ·clear * - ;omega
 ·clear * - ext₀;omega
 ·clear * - r9;omega
 ·clear * - r45;omega
 ·clear * - r23 r6 r7 r9;omega
 ·clear * - ;omega
 ·clear * - hh;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r15 r18;omega
 ·clear * - ;omega
 ·clear * - r32;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r13;omega
 ·clear * - nb;omega
 ·clear * - ;omega
 ·clear * - r32;omega
 ·clear * - ;omega
 ·clear * - tv;omega
 ·clear * - eu ex na nb;omega
 ·simp only[ue7] at newgrade;linarith only[newgrade]
 ·simp only[grade] at oldgrade;linarith only[oldgrade]
 ·clear * - r3;omega
 ·clear * - nd;omega
 ·clear * - ;omega
 ·clear * - eu ex na nb;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - r3;omega
 ·clear * - ;omega
 ·clear * - ex;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r8 tr;omega
 ·clear * - eu ex nb;omega
 ·clear * - ex;omega
 ·clear * - yr0;omega
 ·clear * - eu ex na nb;omega
 ·clear * - tx;omega
 ·clear * - ex;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r38;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ext₀;omega
 ·clear * - eu ex na nb;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ez;omega
 ·clear * - eu ex nb;omega
 ·clear * - na nb r45;omega
 ·clear * - r45;omega
 ·clear * - r31;omega
 ·clear * - r39;omega
 ·clear * - ;omega
 ·clear * - eu ex na nb;omega
 ·clear * - r20 r8;omega
 ·clear * - r15 r18;omega
 ·clear * - r43;omega
end
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end
