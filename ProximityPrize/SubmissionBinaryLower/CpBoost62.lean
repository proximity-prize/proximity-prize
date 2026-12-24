import ProximityPrize.SubmissionBinaryLower.CpBonus61
set_option Elab.async false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 12500
set_option maxHeartbeats 145000000

private theorem tree62h {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz rA rB rC:ℤ}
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
 rcases a7 with a7|a7;{rcases C with C|C;{linarith only[B,C,M,Q,a6,a7,c4,f8,q,targetBad]};{rcases c2 with c2|c2;{linarith only[C,c2,f6,gradezero,q,targetBad,v]};{rcases A with A|A;{rcases e3 with e3|e3;{rcases d6 with d6|d6;{linarith only[C,J,Q,a7,b0,c2,d6,e3,f6,h,targetBad,x]};{linarith only[C,J,Q,a1,a7,c2,d6,f6,h,q,targetBad,x]}};{linarith only[A,Q,a1,a6,c2,e3,q,targetBad,v]}};{rcases d6 with d6|d6;{rcases b3 with b3|b3;{rcases e3 with e3|e3;{linarith only[C,J,a7,b0,c2,c4,d6,e3,f8]};{rcases V with V|V;{rcases t with t|t;{linarith only[C,a1,b3,c4,d0,d6,f6,gradezero,n,p,t,targetBad,v]};{rcases b2 with b2|b2;{rcases D with D|D;{linarith only[C,D,J,K,L,Q,V,a1,a7,c2,j,q,targetBad,v,y]};{rcases d7 with d7|d7;{linarith only[C,D,J,L,Q,a1,b2,b5,c2,d7,j,q,t,targetBad,v]};{rcases e1 with e1|e1;{linarith only[C,D,J,L,Q,b2,b5,c2,d3,e1,f5,j,t,targetBad,v]};{linarith only[A,C,D,J,L,a1,a6,b3,b5,b6,c2,c4,d6,d7,e1,f8,j,n,q,t,targetBad,v]}}}};{linarith only[C,J,L,Q,V,a1,a7,b2,c2,d3,q,targetBad,v]}}};{linarith only[A,Q,V,a1,a6,c2,e3,q,targetBad,v]}}};{rcases V with V|V;{rcases D with D|D;{linarith only[C,D,J,K,L,Q,V,a1,a7,c2,j,q,targetBad,v,y]};{linarith only[C,D,J,L,Q,V,a1,b3,b5,c2,c4,d6,f8,j,targetBad,v]}};{rcases e3 with e3|e3;{linarith only[C,J,a7,b0,c2,c4,d6,e3,f8]};{linarith only[A,Q,V,a1,a6,c2,e3,q,targetBad,v]}}}};{linarith only[C,Q,a1,a7,c2,c4,d6,f8,q,targetBad]}}}}};{rcases C with C|C;{linarith only[B,C,M,N,a6,a7,c4,j,n,p,q,targetBad,u]};{rcases c0 with c0|c0;{rcases c2 with c2|c2;{linarith only[C,c2,f6,gradezero,q,targetBad,v]};{rcases A with A|A;{rcases d2 with d2|d2;{rcases e3 with e3|e3;{rcases d6 with d6|d6;{linarith only[C,J,a7,b0,c0,c2,c4,d2,d6,e3]};{linarith only[C,a1,d6,f6,gradezero,q,targetBad]}};{linarith only[A,Q,a1,a6,e3,q,targetBad,v]}};{linarith only[Q,a1,a2,a7,b0,c0,c4,d2,q,targetBad,v]}};{rcases V with V|V;{linarith only[C,L,Q,V,a1,a2,a7,c0,c4,q,targetBad,v]};{rcases e3 with e3|e3;{rcases d6 with d6|d6;{linarith only[C,J,a7,b0,c0,c2,c4,d6,e3]};{linarith only[C,Q,a1,a7,c0,c4,d6,f8,q,targetBad]}};{linarith only[A,Q,V,a1,a6,e3,q,targetBad,v]}}}}};{rcases d2 with d2|d2;{rcases c2 with c2|c2;{linarith only[C,c2,f6,gradezero,q,targetBad,v]};{rcases e5 with e5|e5;{rcases A with A|A;{rcases d6 with d6|d6;{rcases e3 with e3|e3;{linarith only[C,J,N,a1,a7,c2,d2,d6,e3,f6,h,j,n,p,targetBad,u,x]};{linarith only[A,Q,a1,a6,c2,e3,q,targetBad,v]}};{linarith only[C,N,hx62,a1,a7,c0,c4,d6,j,n,p,q,targetBad,u]}};{linarith only[A,C,a1,a6,a7,c0,c2,c4,c5,e5,f6,h,j,n,p,q,targetBad,u,x]}};{linarith only[C,J,L,N,a1,a7,b5,c0,c2,e5,j,n,p,q,targetBad,u,v]}}};{linarith only[J,a1,a7,c4,d2,f6,h,j,n,p,q,targetBad,u,v,x]}}}}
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
 refine tree62h (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((yr)%4)) (rB:=((xr)%4)) (rC:=((uu)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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


private theorem tree62g {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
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
 rcases K with K|K;{rcases a1 with a1|a1|a1;{linarith only[G,K,P,a1,a7,b2,d8,e0,h,r,targetBad,w,y]};{rcases b4 with b4|b4;{rcases a3 with a3|a3;{linarith only[G,K,N,Q,V,a1,a3,d3,e0,h,p,targetBad,w]};{linarith only[G,K,P,V,a1,a3,b2,b4,d2,d3,d8,e0,e2,h,t,targetBad,w]}};{linarith only[G,K,V,a1,a7,b4,c2,d1,d2,d3,d7,d8,e0,extra5,h,targetBad,w]}};{rcases a5 with a5|a5;{linarith only[a1,a5]};{linarith only[a1,a5,a7,d7,extra5,gradezero,targetBad]}}};{rcases a5 with a5|a5;{rcases hx62 with hx62|hx62;{linarith only[K,P,V,hx62,a5,a7,b1,d1,d5,d7,d8,e0,extra5,h,r,targetBad]};{rcases b4 with b4|b4;{linarith only[J,K,P,V,hx62,a5,a7,b4,d1,d2,d5,d7,d8,e0,e2,extra5,gradeone,h,p,targetBad]};{linarith only[K,P,V,hx62,a5,a7,b1,b4,c2,d1,d2,d5,d7,d8,e0,extra5,h,targetBad]}}};{rcases hx62 with hx62|hx62;{rcases a1 with a1|a1|a1;{linarith only[a1,a5,a7,e0,extra5,gradezero,targetBad]};{linarith only[K,P,V,hx62,a1,a7,b1,d1,d5,d7,d8,e0,extra5,h,r,targetBad]};{linarith only[a1,a5,a7,d7,extra5,gradezero,targetBad]}};{rcases a1 with a1|a1|a1;{linarith only[a1,a5,a7,e0,extra5,gradezero,targetBad]};{linarith only[J,K,P,V,hx62,a0,a1,a5,a7,d1,d5,d7,e0,gradeone,h,r,targetBad,w]};{linarith only[a1,a5,a7,d7,extra5,gradezero,targetBad]}}}}
section
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w:ℤ}
theorem row62g (r:Cell .eb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .eb k l s a d o i b yy P R H T v):
 0≤ 2*k-s+a-d+o+6*i+2*v:=by
 have oldgrade:=row_g r pr
 have newgrade:=charge61 r pr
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
 simp only[Tag.route,score,bonus43,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 have pe:=old₂ (by simp[Tag.route])
 simp only[Tag.route,extra53] at pe
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,ng,nh,ni⟩:=he
 subst zd
 refine tree62g (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
 ·simp only[grade61] at newgrade;linarith only[newgrade]
 ·simp only[grade] at oldgrade;linarith only[oldgrade]
 ·clear * - ex ey je op we;omega
 ·clear * - r17;omega
 ·clear * - r38;omega
 ·clear * - ex ey je op we;omega
 ·clear * - r11;omega
 ·clear * - r18 r44 r6 r7;omega
end

private theorem branch62k_0 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (A:0≤ l+2*a-o+4*R-2*g+2*yr) (C:0≤ k+2*i-m) (D:0≤ -i+e)
 (G:0≤ a+3*i-π₀∨0≤ 4*i-e+4*m-π₀∨0≤ 2*a+2*d-3*o+2*i+2*m-π₀) (I:0≤ -k+2*a+4*R-4*H+2*xr) (J:0≤ -l+2*s-o)
 (L:0≤ 4-R-T+v) (N:0≤ -a+o-2*R+T+2*g-uu) (P:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (Q:0≤ -xr∨0≤ -yr) (S:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀) (hx62:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (a0:0≤ k-2*a-4*R+4*H-2*xr) (a1:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m) (a2:0≤ -4-yr∨0≤ yr)
 (a3:0≤ -k∨0≤ -2+k) (a4:0≤ -1-d∨0≤ d) (a5:0≤ 9*k-l-10*s+2*a+4*d-o-3*z+31*i+3*H)
 (a7:0≤ -R+T+rA∨0≤ -8+R-T-rA) (a9:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m) (b0:0≤ 4-rA)
 (b1:0≤ 1+4*T+π₀) (b2:0≤ -l-o-2*yy-2*R∨0≤ -l-o-2*T-2*g) (b3:0≤ -H+e)
 (b6:0≤ -a-2*d+3*o+i) (b7:0≤ 1+4*R-e+π₀) (c1:0≤ 2*a+2*i+4*R+m)
 (c2:0≤ -a+z∨0≤ -2+a-z) (c5:0≤ -4+rA) (c6:0≤ 1-i-H)
 (c9:0≤ uu-zz∨0≤ -yr+uu) (d0:0≤ -k-2*z∨0≤ -4+k+2*z) (d2:0≤ 10*k-2*l-7*s+3*a+5*d-3*o-2*z+33*i-4*b+2*yy+R+2*H+v)
 (d3:0≤ 9*k-12*s+2*a+4*d-2*z+30*i+2*H) (d4:0≤ -4-yy+g∨0≤ yy-g) (d6:0≤ -2*d+o)
 (d9:0≤ -i∨0≤ -1+i) (e0:0≤ a) (e5:0≤ -4-xr∨0≤ xr)
 (f:0≤ yy) (f3:0≤ 2*o+4*g-m) (f4:0≤ 17*k-22*s+5*a+6*d-5*z+58*i-8*b+yy+2*R+5*H)
 (f7:0≤ z) (g0:0≤ -8-R+T+rA∨0≤ R-T-rA) (g6:0≤ -g∨0≤ -yy)
 (g9:0≤ 1-e) (h:0≤ 8*k-l-4*s+4*a+4*d-3*o-2*z+26*i-8*b+2*yy+2*R+2*v) (h6:0≤ -2*l+4*i+3*m)
 (h7:0≤ xr-yr∨0≤ xr) (h9:0≤ -k-2*z+R-T∨0≤ -4+k+2*z-R+T) (j:0≤ H)
 (k6:0≤ a-o-yy+R-g+zz) (m2:0≤ b) (m8:0≤ -4-k+2*a∨0≤ k-2*a)
 (p:0≤ -s∨0≤ l-2*s+o) (p7:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b) (p8:0≤ 1+2*d+i)
 (p9:0≤ m) (q:0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ -1+g∧0≤ -1-2*d+o) (q0:0≤ s)
 (r:0≤ 1+2*d-o) (t:0≤ 1-z) (targetBad:3*k-2*s+a+d+z+8*i+v≤ -1)
 (u:0≤ k+3*i+T) (w:0≤ i) (x:0≤ g)
 (y:0≤ a-z):False:=by
 rcases g6 with g6|g6;{rcases q with q|q|q;{rcases a4 with a4|a4;{linarith only[a4,f3,g6,p9,r]};{rcases g0 with g0|g0;{rcases G with G|G|G;{linarith only[C,D,G,L,a4,b0,b3,b7,c1,d3,f7,g0,p9,q,targetBad]};{linarith only[C,D,G,L,a4,b0,b3,b7,c1,d3,f7,g0,p9,q,targetBad]};{linarith only[C,D,G,L,a4,b0,b3,b6,b7,c1,d3,f7,g0,p9,q,targetBad]}};{rcases c9 with c9|c9;{linarith only[N,c5,c9,f,g0,g6,k6]};{rcases Q with Q|Q;{linarith only[A,D,I,J,L,N,Q,b3,c5,c9,d3,e0,f7,g0,g6,q,targetBad,u]};{linarith only[A,D,J,L,N,Q,b3,c5,c9,d3,d6,e0,f7,g0,g6,q,targetBad,u]}}}}};{rcases S with S|S;{rcases p with p|p;{rcases g0 with g0|g0;{linarith only[C,D,L,S,b0,b7,e0,f3,f7,g0,g6,p,p9,q,targetBad,w]};{linarith only[C,L,c5,e0,f3,f7,g0,g6,p,p9,q,targetBad,u]}};{rcases g0 with g0|g0;{rcases h9 with h9|h9;{linarith only[C,D,b0,f7,g0,g9,h9,p9]};{linarith only[C,D,L,S,b0,b7,c1,f7,g0,h9,m2,p7,p9,q,targetBad]}};{rcases m8 with m8|m8;{rcases c2 with c2|c2;{linarith only[C,D,L,c2,c5,c6,d3,g0,g9,h6,m8,p,p9,q,targetBad,u]};{rcases a1 with a1|a1;{linarith only[C,D,L,S,a1,b1,c2,c5,c6,d3,f7,g0,g9,p,q,targetBad,u]};{linarith only[C,D,L,S,a1,b1,c2,c5,f3,f7,g0,g9,p,q,targetBad,u,x]}}};{linarith only[C,L,S,b1,c5,c6,d3,e0,f3,f7,g0,g6,m8,q,targetBad]}}}};{rcases a9 with a9|a9;{rcases g0 with g0|g0;{rcases m8 with m8|m8;{linarith only[C,D,L,S,b0,b7,c1,c6,d3,f3,f7,g0,g6,g9,m8,q,targetBad]};{linarith only[C,L,b0,c1,c6,d3,e0,f3,f7,g0,g6,m8,q,targetBad,w]}};{rcases h7 with h7|h7;{rcases p with p|p;{linarith only[C,D,L,S,a9,b1,c5,f7,g0,g6,p,p9,q,targetBad,w,y]};{rcases a1 with a1|a1;{rcases a3 with a3|a3;{rcases m8 with m8|m8;{rcases c2 with c2|c2;{linarith only[A,C,L,a0,a1,c2,c5,c6,f3,g0,h7,m8,p,p9,q,t,targetBad,u,x]};{linarith only[A,C,L,S,a0,a1,b1,b3,b6,c2,c5,c6,f7,g0,h7,p,p9,q,targetBad,x]}};{rcases d9 with d9|d9;{linarith only[L,a3,c5,d9,e0,f7,g0,m2,p7,q,targetBad,u]};{linarith only[A,D,L,S,a0,a1,a9,b1,c5,c6,d9,e0,f7,g0,h7,m8,p,q,targetBad,x]}}};{linarith only[A,C,L,S,a0,a1,a3,a5,b1,b3,c5,c6,e0,f7,g0,h7,p,q,targetBad,x]}};{rcases Q with Q|Q;{rcases d0 with d0|d0;{rcases e5 with e5|e5;{rcases m8 with m8|m8;{rcases c2 with c2|c2;{linarith only[C,D,L,a1,a9,c2,c5,g0,g9,m8,p,p9,q,targetBad,u,x]};{linarith only[C,D,I,L,S,a1,a9,b1,c2,c5,e5,f7,g0,g9,j,p,q,targetBad,x]}};{rcases a7 with a7|a7;{rcases d9 with d9|d9;{linarith only[C,I,L,a1,a9,c5,d9,e0,e5,f7,g0,j,p,q,targetBad,u,x]};{linarith only[C,I,L,a1,a7,a9,b0,d9,e0,e5,f7,j,m8,p,q,targetBad,x]}};{linarith only[C,D,L,a1,a7,a9,c5,d0,e0,f7,g9,p,q,targetBad,u,x]}}};{linarith only[C,D,S,a0,b1,c5,c6,d0,e0,e5,f7,g0,g9]}};{linarith only[C,I,L,Q,a1,a9,d0,j,p,q,t,targetBad,u,w,x,y]}};{rcases d0 with d0|d0;{rcases e5 with e5|e5;{rcases a7 with a7|a7;{rcases m8 with m8|m8;{rcases c2 with c2|c2;{linarith only[C,D,L,a1,a9,c2,c5,g0,g9,m8,p,p9,q,targetBad,u,x]};{linarith only[C,D,I,L,S,a1,a9,b1,c2,c5,e5,f7,g0,g9,j,p,q,targetBad,x]}};{rcases d9 with d9|d9;{linarith only[C,I,L,a1,a9,c5,d9,e0,e5,f7,g0,j,p,q,targetBad,u,x]};{linarith only[C,I,L,a1,a7,a9,b0,d9,e0,e5,f7,j,m8,p,q,targetBad,x]}}};{linarith only[C,D,L,S,a1,a7,a9,b1,c1,c5,e0,f7,g9,p,q,targetBad,x]}};{linarith only[C,D,S,a0,b1,c5,c6,d0,e0,e5,f7,g0,g9]}};{linarith only[A,C,D,L,Q,S,a1,a9,b1,d0,p,q,t,targetBad,w,x,y]}}}}};{rcases a1 with a1|a1;{rcases p with p|p;{linarith only[C,D,L,S,a0,a9,b1,c5,c6,e0,f7,g0,g6,h7,p,q,targetBad,w]};{rcases Q with Q|Q;{rcases d0 with d0|d0;{linarith only[D,a0,c5,c6,d0,e0,f7,g0,g9,h7,u]};{linarith only[I,L,Q,a1,d0,d3,e0,j,p,q,t,targetBad,u,w]}};{linarith only[A,L,Q,a0,a1,c5,c6,d3,e0,f7,g0,h7,p,q,targetBad,u,x]}}};{rcases a3 with a3|a3;{linarith only[D,a0,a3,c5,c6,e0,g0,g9,h7,u]};{rcases d0 with d0|d0;{linarith only[a3,d0,f7]};{rcases Q with Q|Q;{linarith only[D,I,L,Q,S,a3,a9,b1,d0,d3,g6,j,q,targetBad,u,w,y]};{linarith only[A,D,L,Q,S,a1,a3,a9,b1,c6,d0,d3,g6,q,targetBad,u,w,y]}}}}}}};{rcases p with p|p;{rcases g0 with g0|g0;{linarith only[C,L,a9,b0,f3,f7,g0,g6,p,p9,q,targetBad,w]};{linarith only[D,L,a9,c5,e0,f7,g0,g6,g9,p,p9,q,targetBad,u]}};{rcases a2 with a2|a2;{linarith only[A,D,J,L,a2,a5,a9,b3,e0,f7,g6,g9,h6,p9,q,targetBad,u]};{rcases g0 with g0|g0;{rcases m8 with m8|m8;{linarith only[C,D,L,S,a9,b0,b7,f7,g0,g9,h6,m8,p,p9,q,targetBad,x]};{linarith only[C,L,a9,b0,c6,d3,e0,f3,f7,g0,g6,m8,q,targetBad,w]}};{rcases h7 with h7|h7;{rcases hx62 with hx62|hx62;{linarith only[C,D,L,P,S,hx62,a2,b1,c5,d6,f7,g0,g6,g9,p,targetBad]};{rcases d0 with d0|d0;{linarith only[D,a0,a2,c5,c6,d0,e0,f7,g0,g9,h7,u]};{linarith only[D,L,S,hx62,a5,a9,b1,b3,c5,d0,d6,g0,g6,p,targetBad,u,w,y]}}};{rcases d0 with d0|d0;{linarith only[C,D,S,a0,b1,c5,c6,d0,e0,f7,g0,g9,h7]};{rcases hx62 with hx62|hx62;{linarith only[C,D,L,P,S,hx62,a2,b1,c5,d6,f7,g0,g6,g9,p,targetBad]};{linarith only[D,L,S,hx62,a5,a9,b1,b3,c5,d0,d6,g0,g6,p,targetBad,u,w,y]}}}}}}}}};{linarith only[g6,q]}};{rcases p with p|p;{rcases g0 with g0|g0;{linarith only[C,L,b0,b6,c1,e0,f7,g0,p,p9,r,targetBad,w]};{rcases m8 with m8|m8;{linarith only[C,D,L,b6,c5,f7,g0,g9,m8,p,p9,r,targetBad,u]};{linarith only[L,b6,c5,e0,f7,g0,m8,p,r,targetBad,u,w]}}};{rcases a9 with a9|a9;{rcases S with S|S;{rcases c2 with c2|c2;{rcases a1 with a1|a1;{rcases g0 with g0|g0;{rcases m8 with m8|m8;{linarith only[C,D,L,S,b0,b6,b7,c2,c6,d2,g0,g6,g9,m2,m8,p,p9,r,targetBad]};{linarith only[C,L,b0,c1,c2,e0,g0,m2,m8,p7,p9,r,targetBad]}};{rcases m8 with m8|m8;{linarith only[C,D,L,S,a1,b1,c2,c5,c6,d3,g0,g9,m8,p,p9,r,targetBad]};{linarith only[C,L,S,a1,b1,c2,c5,c6,d3,e0,g0,m8,p,r,targetBad,u]}}};{rcases d9 with d9|d9;{rcases g0 with g0|g0;{linarith only[C,L,a1,a9,b0,c1,c2,d9,e0,g0,p,p9,r,targetBad,x]};{linarith only[C,L,S,b1,c2,c5,d9,e0,g0,m2,p7,r,targetBad,u]}};{rcases m8 with m8|m8;{rcases g0 with g0|g0;{linarith only[C,D,L,S,b0,b6,b7,c2,c6,d2,g0,g6,g9,m2,m8,p,p9,r,targetBad]};{linarith only[C,D,L,S,a1,a9,b1,c2,c5,c6,d3,g0,g9,m8,p,p9,r,t,targetBad]}};{rcases g0 with g0|g0;{linarith only[C,L,a1,a9,b0,c1,c2,d9,e0,g0,g6,h,m2,m8,p,p8,targetBad]};{linarith only[C,D,L,S,a1,a5,a9,b1,c5,c6,d9,e0,f7,g0,g9,m8,p,r,targetBad,y]}}}}};{rcases a1 with a1|a1;{rcases g0 with g0|g0;{rcases h9 with h9|h9;{linarith only[C,D,b0,f7,g0,g9,h9,p9]};{linarith only[C,D,L,S,a1,a5,b1,b3,b7,c2,h9,p,r,targetBad,u,w]}};{linarith only[C,D,L,S,a1,b1,c2,c5,c6,d3,e0,f7,g0,g9,p,r,targetBad,u]}};{rcases g0 with g0|g0;{rcases h9 with h9|h9;{linarith only[C,D,b0,f7,g0,g9,h9,p9]};{linarith only[C,D,L,S,a1,a9,b1,b3,b7,c2,d2,g6,h9,m2,p,r,t,targetBad,w]}};{linarith only[C,D,L,S,a1,a9,b1,c2,c5,f7,g0,g9,p,r,targetBad,u,x]}}}};{rcases q with q|q|q;{rcases a4 with a4|a4;{linarith only[D,a4,p8,q]};{rcases a1 with a1|a1;{rcases g0 with g0|g0;{linarith only[C,D,L,S,a4,a5,b0,b3,b7,c1,f7,g0,p,p9,q,targetBad]};{linarith only[C,D,L,a1,a5,b3,c1,c5,e0,f7,g0,p,q,r,targetBad,u]}};{rcases g0 with g0|g0;{linarith only[C,D,L,a1,a4,b0,c1,f7,g0,p,p9,q,targetBad,x]};{linarith only[C,D,L,a1,a9,b3,c1,c5,d2,e0,f7,g0,g6,m2,p,q,r,targetBad,u]}}}};{rcases c9 with c9|c9;{rcases g0 with g0|g0;{rcases m8 with m8|m8;{linarith only[C,D,L,S,b0,b7,c1,f7,g0,g9,m2,m8,p7,q,targetBad]};{linarith only[C,L,b0,c1,e0,f7,g0,m2,m8,p7,q,targetBad,w]}};{linarith only[N,c5,c9,f,g0,k6,q]}};{rcases m8 with m8|m8;{rcases g0 with g0|g0;{linarith only[C,D,L,S,b0,b7,c6,d2,f3,f7,g0,g6,g9,h6,m2,m8,p,q,targetBad]};{rcases a1 with a1|a1;{rcases c2 with c2|c2;{linarith only[C,D,L,c2,c5,c6,d3,f3,g0,g9,m8,p9,q,targetBad,u]};{linarith only[D,L,a1,a5,c2,c5,c6,f4,f7,g0,g6,g9,m2,p,q,targetBad,u]}};{rcases c2 with c2|c2;{linarith only[C,D,L,a1,a9,c2,c5,g0,g9,m8,p,p9,q,targetBad,u,x]};{linarith only[C,D,L,a1,a9,c2,c5,f7,g0,g9,m8,p,q,targetBad,u,x]}}}};{rcases a7 with a7|a7;{rcases g0 with g0|g0;{linarith only[C,D,L,b0,c1,d6,e0,f3,f7,g0,g6,g9,h,m2,m8,p,p7,p9,q,targetBad,w,x]};{rcases d9 with d9|d9;{linarith only[A,D,I,L,N,S,a0,a9,b1,c5,c6,c9,d3,d6,d9,e0,f7,g0,g6,g9,h,m2,p,q,targetBad,u]};{rcases e5 with e5|e5;{linarith only[D,I,L,S,a7,b0,b1,d3,d9,e0,e5,f3,f7,j,m8,q,targetBad]};{linarith only[A,D,L,N,S,a0,a9,b1,c5,c6,c9,d6,e0,e5,f7,g0,g6,g9,h,m2,p,q,targetBad]}}}};{linarith only[C,D,J,L,S,a7,a9,b1,c1,c5,c6,d3,e0,f7,g9,p,q,targetBad,u,x]}}}};{rcases a1 with a1|a1;{rcases d4 with d4|d4;{rcases b2 with b2|b2;{rcases g0 with g0|g0;{rcases h9 with h9|h9;{linarith only[C,D,b0,f7,g0,g9,h9,p9]};{linarith only[C,D,L,S,b0,b7,c1,e0,f7,g0,h9,m2,p7,r,targetBad]}};{linarith only[D,L,a1,b2,c5,e0,f,f7,g0,g9,p,r,targetBad,u]}};{linarith only[C,D,L,a1,b2,c1,d4,e0,f,f7,g9,p,q0,r,targetBad,u]}};{linarith only[d4,g6,q]}};{rcases d4 with d4|d4;{linarith only[C,D,L,S,a1,a9,b1,b6,c1,d4,e0,f,f7,g9,p,r,targetBad]};{linarith only[d4,g6,q]}}}}};{rcases S with S|S;{rcases b2 with b2|b2;{rcases g0 with g0|g0;{rcases h9 with h9|h9;{linarith only[C,D,b0,f7,g0,g9,h9,p9]};{linarith only[C,D,L,a9,b0,b3,b6,d2,f3,f7,g0,g6,g9,h9,m2,p,r,targetBad,x]}};{linarith only[C,D,L,S,b1,b2,b6,c5,e0,f,f7,g0,g9,p,q0,r,targetBad,u,w]}};{rcases g0 with g0|g0;{linarith only[C,D,L,S,b0,b2,b7,f3,f7,g0,p,p9,r,targetBad,x]};{linarith only[C,D,L,S,a9,b1,b2,c5,e0,f7,g0,g9,p,p9,r,targetBad,x]}}};{rcases h7 with h7|h7;{rcases b2 with b2|b2;{rcases g0 with g0|g0;{rcases m8 with m8|m8;{linarith only[C,D,L,S,a9,b0,b2,b6,b7,f,f3,f7,g0,g9,m8,p,r,targetBad]};{linarith only[C,L,a9,b0,b2,b6,e0,f,f3,f7,g0,m8,p,r,targetBad,w]}};{linarith only[C,D,L,S,a9,b1,b2,b6,c5,e0,f,f3,f7,g0,g9,p,r,targetBad]}};{rcases c9 with c9|c9;{rcases g0 with g0|g0;{linarith only[C,D,L,a9,b0,b2,b6,e0,f7,g0,g9,p,p9,r,targetBad,x]};{linarith only[C,D,L,N,a9,b2,b6,c5,c9,e0,f,f7,g0,g9,k6,p,p9,r,targetBad]}};{rcases d4 with d4|d4;{rcases a7 with a7|a7;{linarith only[C,D,L,a7,a9,b0,b2,b6,d4,f,f7,g9,p,p8,p9,targetBad,u]};{rcases h9 with h9|h9;{linarith only[D,L,S,a7,a9,b1,b2,c5,d4,e0,f,f7,g9,h9,p,r,targetBad,u]};{linarith only[A,C,D,L,P,S,a9,b1,b2,d4,f,f3,f7,g9,h,h6,h9,m2,p,p7,r,targetBad,u,y]}}};{rcases g0 with g0|g0;{linarith only[A,C,L,a0,a9,b0,b2,b6,c6,e0,f7,g0,h7,p,r,targetBad,w,x]};{linarith only[A,D,L,N,S,a9,b1,c5,c9,d4,d6,f7,g0,g6,g9,h,m2,p,targetBad]}}}}};{rcases c9 with c9|c9;{rcases d4 with d4|d4;{linarith only[C,D,L,N,a0,a9,b6,c6,c9,d4,e0,f,f7,g9,h6,h7,k6,p,r,targetBad]};{rcases h9 with h9|h9;{rcases g0 with g0|g0;{linarith only[C,a0,a9,b0,c6,f3,f7,g0,h7,h9]};{linarith only[N,c5,c9,d4,g0,k6]}};{rcases g0 with g0|g0;{linarith only[C,L,a9,b0,f3,g0,h6,h9,p,p9,r,targetBad,x]};{linarith only[N,c5,c9,d4,f,g0,g6,k6]}}}};{rcases b2 with b2|b2;{rcases d4 with d4|d4;{linarith only[A,C,D,L,N,a0,a9,b2,b6,c6,c9,d4,e0,f,f7,g9,h7,p,r,targetBad]};{rcases g0 with g0|g0;{rcases h9 with h9|h9;{linarith only[C,D,b0,f7,g0,g9,h9,p9]};{linarith only[C,L,a9,b0,f3,g0,h6,h9,p,p9,r,targetBad,x]}};{linarith only[A,N,b2,c5,c9,d4,f,g0,g6]}}};{rcases g0 with g0|g0;{linarith only[C,D,L,S,a9,b0,b2,b7,f3,f7,g0,g6,g9,h,m2,p,p9,r,targetBad]};{rcases d4 with d4|d4;{rcases a7 with a7|a7;{linarith only[C,D,L,a7,a9,b0,b2,b6,d4,e0,f,f7,g9,p,q0,r,targetBad,u]};{rcases h9 with h9|h9;{linarith only[C,D,L,S,a7,a9,b1,b2,c5,d4,e0,f,f7,g9,h9,p,r,targetBad]};{linarith only[C,D,L,S,a9,b1,b2,d4,f,f3,h9,m2,p,p7,r,targetBad,w,y]}}};{linarith only[A,D,L,N,S,a9,b1,c5,c9,d4,d6,f7,g0,g6,g9,h,m2,p,targetBad]}}}}}}}}}

private theorem tree62k {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (A:0≤ l+2*a-o+4*R-2*g+2*yr) (C:0≤ k+2*i-m) (D:0≤ -i+e)
 (G:0≤ a+3*i-π₀∨0≤ 4*i-e+4*m-π₀∨0≤ 2*a+2*d-3*o+2*i+2*m-π₀) (I:0≤ -k+2*a+4*R-4*H+2*xr) (J:0≤ -l+2*s-o)
 (L:0≤ 4-R-T+v) (N:0≤ -a+o-2*R+T+2*g-uu) (P:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (Q:0≤ -xr∨0≤ -yr) (S:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀) (hx62:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (a0:0≤ k-2*a-4*R+4*H-2*xr) (a1:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m) (a2:0≤ -4-yr∨0≤ yr)
 (a3:0≤ -k∨0≤ -2+k) (a4:0≤ -1-d∨0≤ d) (a5:0≤ 9*k-l-10*s+2*a+4*d-o-3*z+31*i+3*H)
 (a7:0≤ -R+T+rA∨0≤ -8+R-T-rA) (a9:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m) (b0:0≤ 4-rA)
 (b1:0≤ 1+4*T+π₀) (b2:0≤ -l-o-2*yy-2*R∨0≤ -l-o-2*T-2*g) (b3:0≤ -H+e)
 (b4:0≤ -R-T+v+rA) (b6:0≤ -a-2*d+3*o+i) (b7:0≤ 1+4*R-e+π₀)
 (c1:0≤ 2*a+2*i+4*R+m) (c2:0≤ -a+z∨0≤ -2+a-z) (c5:0≤ -rA∨0≤ -4+rA)
 (c6:0≤ 1-i-H) (c9:0≤ uu-zz∨0≤ -yr+uu) (d0:0≤ -k-2*z∨0≤ -4+k+2*z)
 (d2:0≤ 10*k-2*l-7*s+3*a+5*d-3*o-2*z+33*i-4*b+2*yy+R+2*H+v) (d3:0≤ 9*k-12*s+2*a+4*d-2*z+30*i+2*H) (d4:0≤ -4-yy+g∨0≤ yy-g)
 (d6:0≤ -2*d+o) (d9:0≤ -i∨0≤ -1+i) (e0:0≤ a)
 (e5:0≤ -4-xr∨0≤ xr) (e7:0≤ -4-k+2*z+xr∨0≤ k-2*z-xr) (f:0≤ yy)
 (f3:0≤ 2*o+4*g-m) (f4:0≤ 17*k-22*s+5*a+6*d-5*z+58*i-8*b+yy+2*R+5*H) (f7:0≤ z)
 (g0:0≤ -8-R+T+rA∨0≤ R-T-rA) (g6:0≤ -g∨0≤ -yy) (g9:0≤ 1-e)
 (h:0≤ 8*k-l-4*s+4*a+4*d-3*o-2*z+26*i-8*b+2*yy+2*R+2*v) (h6:0≤ -2*l+4*i+3*m) (h7:0≤ xr-yr∨0≤ xr)
 (h9:0≤ -k-2*z+R-T∨0≤ -4+k+2*z-R+T) (j:0≤ H) (k6:0≤ a-o-yy+R-g+zz)
 (m2:0≤ b) (m8:0≤ -4-k+2*a∨0≤ k-2*a) (p:0≤ -s∨0≤ l-2*s+o)
 (p7:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b) (p8:0≤ 1+2*d+i) (p9:0≤ m)
 (q:0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ -1+g∧0≤ -1-2*d+o) (q0:0≤ s) (r:0≤ 1+2*d-o)
 (t:0≤ 1-z) (u:0≤ k+3*i+T) (w:0≤ i)
 (x:0≤ g) (y:0≤ a-z):0≤ 3*k-2*s+a+d+z+8*i+v:=by
 by_contra! bad
 have targetBad:3*k-2*s+a+d+z+8*i+v≤ -1:=by clear * - bad;omega
 rcases c5 with c5|c5;{rcases e7 with e7|e7;{linarith only[C,D,a0,b4,b6,c1,c5,c6,d3,e7,g9,p9,r,targetBad,u,y]};{linarith only[C,D,I,b4,c5,e0,e7,f7,g9,j,m2,p7,p9,r,targetBad,u]}};{exact branch62k_0 A C D G I J L N P Q S hx62 a0 a1 a2 a3 a4 a5 a7 a9 b0 b1 b2 b3 b6 b7 c1 c2 c5 c6 c9 d0 d2 d3 d4 d6 d9 e0 e5 f f3 f4 f7 g0 g6 g9 h h6 h7 h9 j k6 m2 m8 p p7 p8 p9 q q0 r t targetBad u w x y}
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
 simp only[Tag.route,score,bonus43,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 have pe:=old₂ (by simp[Tag.route])
 simp only[Tag.route,extra53] at pe
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 have na:=he
 subst zd
 refine tree62k (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%8)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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


private theorem tree62l {k l s a d o z i b yy R H T g e m π₀ xr yr uu zz:ℤ}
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
 rcases new25 with new25|new25;{linarith only[D,b2,d2,gradezero,h,new25,targetBad,v,w,y]};{rcases b5 with b5|b5;{linarith only[G,a0,a7,b5,b8,n,new25]};{rcases c5 with c5|c5;{rcases I with I|I;{rcases U with U|U;{rcases S with S|S|S;{rcases P with P|P;{linarith only[B,P,S,a1,a4,b5,c5,d4,h,targetBad,v,w]};{rcases new27 with new27|new27;{linarith only[G,P,S,a4,a7,b4,b5,c5,h,new25,new27,r,targetBad,v]};{rcases x with x|x;{linarith only[B,G,P,S,a4,b4,b5,d2,extra0,h,new27,targetBad,v,x,y]};{linarith only[B,E,S,a1,a4,b5,c5,d4,h,targetBad,v,w,x]}}}};{rcases P with P|P;{rcases u with u|u|u;{linarith only[B,L,P,S,U,a4,a9,b8,c5,extra0,h,n,targetBad,u,v,w]};{linarith only[B,L,P,S,U,a4,a9,b8,c5,extra0,h,n,targetBad,u,v,w,y]};{linarith only[B,L,P,S,U,a4,a9,b5,c5,d4,h,n,targetBad,u,v,w,y]}};{rcases x with x|x;{linarith only[B,P,S,U,a4,a7,a9,b4,b8,d4,h,r,targetBad,v,x]};{linarith only[B,P,S,U,a4,a9,b4,b8,c5,d4,h,targetBad,v,w,x]}}};{rcases P with P|P;{linarith only[B,I,P,S,U,W,a4,b4,b8,c5,extra0,h,targetBad,v,w]};{rcases x with x|x;{linarith only[B,I,P,S,W,a4,a7,b4,b8,d4,h,r,targetBad,v,x]};{linarith only[B,I,S,U,W,a4,b4,b8,c5,d4,h,targetBad,v,w,x]}}}};{rcases a5 with a5|a5;{rcases new27 with new27|new27;{rcases S with S|S|S;{linarith only[B,G,S,a4,a7,b5,c5,d2,h,new27,targetBad,v,w,y]};{linarith only[B,G,S,a4,a7,a9,b5,c5,extra12,h,new27,targetBad,v,w]};{linarith only[B,G,I,S,a4,a7,b4,b5,c5,extra12,h,new27,targetBad,v,w]}};{rcases P with P|P;{rcases S with S|S|S;{linarith only[B,P,S,a1,a4,b5,c5,d4,h,targetBad,v,w]};{linarith only[B,G,P,S,a4,a5,a7,a9,b5,b8,c5,d4,h,targetBad,v,w]};{linarith only[B,I,P,S,a4,a5,a7,b4,b8,c5,d4,h,targetBad,v,w]}};{rcases S with S|S|S;{rcases j with j|j|j;{linarith only[B,G,P,S,a4,b4,b5,c1,c5,d4,h,j,new27,targetBad,v]};{linarith only[a5,j,new27]};{linarith only[B,G,P,S,a0,a4,b5,c1,c5,d4,h,j,new27,targetBad,v]}};{rcases new23 with new23|new23;{linarith only[B,P,S,a4,a7,a9,b4,b5,c5,d4,h,new23,r,targetBad,v]};{linarith only[B,S,a4,a5,a7,a9,b8,c5,d4,h,new23,targetBad,v,w]}};{rcases new23 with new23|new23;{linarith only[B,I,P,S,a4,b4,b5,c5,d2,d4,h,new23,new27,targetBad,v,y]};{linarith only[B,I,S,a4,a5,a7,b4,b8,c5,d4,h,new23,targetBad,v,w]}}}}};{rcases P with P|P;{rcases S with S|S|S;{linarith only[B,P,S,a1,a4,a5,c5,d4,h,targetBad,v,w]};{linarith only[B,P,S,U,a4,a5,a9,b4,c5,d4,h,targetBad,v,w,y]};{linarith only[B,I,P,S,W,a4,a5,b4,c5,d4,h,targetBad,v,w]}};{rcases S with S|S|S;{linarith only[A,B,G,P,S,a4,a5,b4,c5,d4,h,r,targetBad,v]};{linarith only[A,B,G,P,S,U,a4,a5,a9,b4,c5,d4,h,r,targetBad,v,w,y]};{linarith only[B,I,P,S,W,a4,a5,a7,b4,c5,d4,h,targetBad,v,w]}}}}};{rcases c4 with c4|c4;{rcases S with S|S|S;{linarith only[B,G,I,S,W,b5,d2,d4,h,targetBad,v,w,y]};{linarith only[B,I,S,W,a1,a4,a9,b5,c5,d4,h,targetBad,v,w]};{rcases a6 with a6|a6;{rcases a2 with a2|a2;{rcases C with C|C;{rcases new6 with new6|new6;{linarith only[B,C,G,I,W,a4,b2,d2,h,new6,targetBad,v,w,y]};{linarith only[A,B,C,G,I,a2,b1,b2,b6,c4,d0,h,new6,targetBad,v,w]}};{linarith only[B,C,G,I,W,gradezero,h,targetBad,v,w]}};{linarith only[B,G,I,a2,a6,b2,c4,d4,d7,gradezero,h,targetBad,v,w]}};{linarith only[B,S,W,a0,a1,a4,a6,a9,b5,c5,d7,h,n,targetBad,v,w]}}};{rcases C with C|C;{rcases new6 with new6|new6;{linarith only[B,C,G,I,W,a4,b2,d2,h,new6,targetBad,v,w,y]};{linarith only[A,B,C,G,I,W,a9,b2,b5,c4,d0,h,new6,targetBad,v,w]}};{linarith only[B,C,G,I,W,gradezero,h,targetBad,v,w]}}}};{rcases c with c|c|c;{rcases u with u|u|u;{linarith only[E,G,L,b2,c,c1,c5,d2,new25,r,targetBad,u,v,y]};{rcases new6 with new6|new6;{linarith only[E,G,L,a4,c5,n,new25,new6,r,u,w,y]};{linarith only[E,L,hx62,a7,b1,b4,b6,b8,c,c1,c5,d0,extra0,new25,new6,targetBad,u,v]}};{linarith only[D,E,L,hx62,b5,b8,c,c1,c5,extra0,new25,targetBad,u,v,y]}};{rcases new6 with new6|new6;{rcases a3 with a3|a3|a3|a3|a3;{linarith only[E,a3,a4,c5,d2,gradezero,new25,new6,targetBad,v,w,y]};{linarith only[G,a3,new25]};{rcases u with u|u|u;{linarith only[E,L,a3,c5,d2,n,new25,r,u,y]};{linarith only[E,L,a3,c,c5,n,new25,r,u,y]};{linarith only[E,L,a3,a7,c,c5,n,new25,r,u,y]}};{linarith only[a3,c5,new25,new6]};{linarith only[E,G,a3,c5,d2,new25,new6,r,y]}};{linarith only[E,G,a7,b1,b4,b5,c,c5,d0,d4,gradezero,new25,new6,r,targetBad,v]}};{linarith only[D,E,c,c5,new25,r]}}}}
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
 simp only[Tag.route,score,bonus43,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 have pe:=old₂ (by simp[Tag.route])
 simp only[Tag.route,extra53] at pe
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 have na:=he
 subst zd
 refine tree62l (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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

private theorem branch62i_0 {k l s a d o z i b yy R H T v w g e m xr yr uu zz rA rB rE:ℤ}
 (A2:0≤ 2-d∨0≤ -3+d) (B:0≤ H) (B9:0≤ 2-a+z∨0≤ -4+a-z)
 (C:0≤ k+2*i-m) (C6:0≤ 32-k-2*z∨0≤ -36+k+2*z) (C8:0≤ 28-k-2*z∨0≤ -32+k+2*z)
 (E:0≤ g) (F:0≤ a-o-yy+R-g+zz) (F0:0≤ i-b)
 (G:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v) (I:0≤ a-z) (J:0≤ 2+yy+v-g)
 (L:0≤ k+3*i+T) (M:0≤ k-2*a-4*R+4*H-2*xr) (N:0≤ 1-i-H)
 (P:0≤ -i∨0≤ -1+i) (Q:0≤ a-o+2*R-T-2*g+uu) (S:0≤ 2-rA)
 (V:0≤ yy+v-g+rA) (W:0≤ a+d-o+R+g) (a1:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (a2:0≤ -a-2*d+3*o+i) (a3:0≤ 2-rE) (a5:0≤ -a+o-2*R+T+2*g-uu)
 (a6:0≤ 13*k-20*s+6*a+12*d-4*z+52*i-8*b+16*yy+8*v) (a7:0≤ -4-xr+rE∨0≤ xr-rE) (a8:0≤ -k+2*a∨0≤ -4+k-2*a)
 (a9:0≤ -k∨0≤ -2+k) (b0:0≤ 1-z) (b1:0≤ 1-e)
 (b2:0≤ -g∨0≤ -yy) (b5:0≤ a) (b6:0≤ -1-d∨0≤ d)
 (b8:0≤ l+o+2*yy+2*R∨0≤ 2*yy+2*R-2*T-2*g) (b9:0≤ 2+2*w) (c0:0≤ -k+2*a+4*R-4*H+2*xr)
 (c1:0≤ -xr∨0≤ -yr) (c2:0≤ l+2*a-o+4*R-2*g+2*yr) (c3:0≤ -rA∨0≤ -2+rA)
 (c4:0≤ -a+o+yy-R+g-zz) (c5:0≤ -s∨0≤ l-2*s+o) (c6:0≤ 2*w+rB)
 (c7:0≤ uu-zz∨0≤ -yr+uu) (d0:0≤ z) (d2:0≤ -yr∨0≤ -2+yr)
 (d3:0≤ i) (d4:0≤ -xr+yr∨0≤ yr) (d5:0≤ 2*o+4*g-m)
 (d7:0≤ -d∨0≤ -1+d) (d8:0≤ -H+e) (e1:0≤ -s∨0≤ -1+s)
 (e2:0≤ s) (e4:0≤ m) (e5:0≤ -2*l+4*i+3*m)
 (e8:0≤ -H∨0≤ -1+H) (f:0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ -1+g∧0≤ -1-2*d+o) (f4:0≤ xr-yr∨0≤ xr)
 (f6:0≤ 2*a+2*i+4*R+m) (g0:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v) (g1:0≤ -a+z∨0≤ -2+a-z)
 (g3:0≤ 10*k-7*l-s+4*a+9*d-7*o-2*z+39*i-6*b+10*yy+5*v) (g5:0≤ -2*d+o) (g7:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (g9:0≤ -z∨0≤ -1+z) (gradeone:0≤ 46*k-28*l-20*s+20*a+40*d-20*o-8*z+148*i+74*yy-8*R+16*H+37*v+16*w) (gradezero:0≤ 21*k-13*l-6*s+11*a+24*d-13*o-7*z+70*i+36*yy-2*R+4*H+2*T+18*v+4*w)
 (h:0≤ -l-2*a+o-4*R+2*g-2*yr) (h1:0≤ -d+o-z+i) (h7:0≤ -yy∨0≤ -1+yy)
 (h9:0≤ 2-rB) (j:0≤ b) (j2:0≤ 11*k-16*s+4*a+8*d-2*z+40*i-4*b+8*yy+4*v)
 (j5:0≤ yy-g+rA∨0≤ -4-yy+g-rA) (j9:0≤ -1-w∨0≤ w) (m4:0≤ -2+yy-g∨0≤ -yy+g)
 (n:0≤ -4+yy-g+rA∨0≤ -yy+g-rA) (n0:0≤ -4+yy-R+T-g+2*zz+rA∨0≤ -yy+R-T+g-2*zz-rA) (n5:0≤ -v∨0≤ -1+v)
 (p:0≤ 1+2*d-o) (p0:0≤ -8+yy-R+T-g+2*zz+rA∨0≤ 4-yy+R-T+g-2*zz-rA) (q:0≤ -l+2*s-o)
 (r:0≤ 2*w+yr+rE) (r2:0≤ -4+R-T-xr-uu+rB∨0≤ -R+T+xr+uu-rB) (s2:0≤ rA)
 (t:0≤ yy) (targetBad:12*k-17*s+6*a-d+7*o-11*z+49*i-2*b+22*yy-R+2*H+2*T+11*v+2*w≤ -1) (u7:0≤ 2*yy-R+T-2*g+2*zz+2*rA∨0≤ -4-2*yy+R-T+2*g-2*zz-2*rA)
 (u9:0≤ 4+R-T-xr-uu+rB∨0≤ -8-R+T+xr+uu-rB) (v5:0≤ 4-k+2*a∨0≤ -8+k-2*a) (w8:0≤ l-2*a-o-2*g∨0≤ -4-l+2*a+o+2*g)
 (x:0≤ -i+e) (y:0≤ yr-uu∨0≤ yr-zz):False:=by
 rcases f4 with f4|f4;{rcases c5 with c5|c5;{rcases m4 with m4|m4;{rcases c7 with c7|c7;{linarith only[B,C,E,F,F0,I,J,a5,b9,c5,c7,d3,d5,e4,f6,h1,m4,p,targetBad]};{rcases w8 with w8|w8;{linarith only[C,E,F0,I,J,a2,a5,b5,c2,c5,c7,d3,d5,e4,g7,gradeone,gradezero,h1,j2,m4,q,targetBad,w8]};{linarith only[C,E,F0,I,J,M,a3,a5,b9,c2,c5,c7,d3,d5,e4,f4,h1,m4,p,r,targetBad,w8]}}};{rcases c7 with c7|c7;{rcases n with n|n;{linarith only[S,m4,n]};{rcases w8 with w8|w8;{linarith only[C,F0,I,L,V,a2,b5,c5,d3,d5,e4,g3,g7,gradeone,gradezero,n,q,t,targetBad,w8]};{rcases a7 with a7|a7;{linarith only[F,I,L,M,V,a3,a5,a7,b5,c2,c5,c7,d3,f4,g7,h1,j,j2,n,q,r,t,targetBad]};{linarith only[C,I,L,M,N,V,a7,b9,c2,c5,d3,e4,f4,h1,j,j2,n,r,t,targetBad,w8]}}}};{rcases n with n|n;{linarith only[S,m4,n]};{rcases a7 with a7|a7;{linarith only[C,I,L,M,V,a3,a5,a7,b5,c2,c5,c7,d3,e4,f4,gradezero,h1,j,j2,n,r,t,targetBad]};{rcases w8 with w8|w8;{linarith only[C,F0,I,L,M,V,a2,a7,b5,c5,d3,d5,e4,e5,f6,g7,gradeone,h,j,j2,n,q,r,t,targetBad,w8]};{linarith only[C,I,L,M,V,a6,a7,b9,c2,c5,d3,e4,f4,g5,h1,j,n,r,t,targetBad,w8]}}}}}};{rcases y with y|y;{rcases a1 with a1|a1;{rcases a7 with a7|a7;{rcases n with n|n;{linarith only[E,F0,G,I,J,L,M,Q,S,a1,a3,a7,c5,f4,gradezero,h,h1,n,r,targetBad,y]};{linarith only[E,F0,G,I,L,M,Q,V,a1,a3,a7,c5,f4,gradezero,h,h1,n,r,t,targetBad,y]}};{rcases n with n|n;{linarith only[E,F0,I,J,L,M,Q,S,W,a1,a7,b0,c5,d3,g7,h,h1,n,r,targetBad,y]};{linarith only[E,F0,I,L,M,Q,V,W,a1,a7,b0,c5,d3,g7,h,h1,n,r,t,targetBad,y]}}};{rcases a7 with a7|a7;{rcases m4 with m4|m4;{rcases d4 with d4|d4;{rcases w8 with w8|w8;{linarith only[B,C,E,F0,I,J,L,a1,c0,c5,d4,e4,g5,gradezero,h,m4,targetBad,w8]};{linarith only[B,C,E,F0,I,J,L,a1,a3,a7,b0,c0,c5,d3,d4,g5,h,m4,r,targetBad,w8]}};{linarith only[a3,a7,d4,f4]}};{rcases n with n|n;{linarith only[S,m4,n]};{rcases w8 with w8|w8;{rcases d4 with d4|d4;{linarith only[B,C,F0,I,L,V,a1,c0,c5,d4,e4,g5,gradezero,h,n,t,targetBad,w8]};{linarith only[B,C,a3,a7,b1,b5,c0,d4,e4,h,w8,x]}};{rcases d4 with d4|d4;{linarith only[B,C,E,F0,I,L,V,a1,a3,a7,b0,c0,c5,d3,d4,g5,h,n,r,t,targetBad,w8]};{linarith only[B,C,E,F0,I,L,V,a1,a3,a7,b0,c0,c5,d3,d4,g5,h,n,r,t,targetBad,w8]}}}}};{rcases c1 with c1|c1;{rcases d4 with d4|d4;{rcases n with n|n;{linarith only[B,C,E,F0,G,I,J,L,S,W,a1,a7,b0,c0,c5,d3,d4,h,h1,n,r,targetBad]};{linarith only[B,C,E,F0,G,I,L,V,W,a1,a7,b0,c0,c5,d3,d4,h,h1,n,r,t,targetBad]}};{rcases n with n|n;{linarith only[B,C,E,F0,J,L,M,S,W,a1,a7,c1,c5,d4,d5,g5,h,h1,n,r,targetBad]};{linarith only[B,C,F0,I,L,V,W,a1,a7,b0,c0,c1,c5,d3,d4,h,h1,n,p,r,t,targetBad]}}};{rcases n with n|n;{rcases g9 with g9|g9;{linarith only[B,E,G,J,L,M,S,W,a1,a3,a7,c5,d3,d5,g3,g5,g9,h,j,n,r,targetBad]};{rcases d4 with d4|d4;{linarith only[B,C,E,F0,G,I,J,L,S,W,a1,a7,b0,c0,c5,d3,d4,h,h1,n,r,targetBad]};{rcases r2 with r2|r2;{linarith only[B,C,E,F0,I,J,L,Q,S,W,a7,b0,c0,c5,d3,d4,e4,g5,h,h9,n,r,r2,targetBad]};{rcases P with P|P;{rcases B9 with B9|B9;{linarith only[B9,C,E,F0,J,M,P,S,W,a1,a5,c5,c6,d4,g5,g9,h,h1,n,r2,targetBad]};{linarith only[B,B9,C,E,F0,J,L,S,W,a1,b0,b9,c5,d3,d4,d5,g5,h,n,targetBad]}};{linarith only[C,E,F0,I,J,L,M,P,S,W,a1,a7,b0,c5,d4,d5,g5,h,n,r,targetBad]}}}}};{rcases f with f|f|f;{rcases a8 with a8|a8;{rcases d4 with d4|d4;{linarith only[B,C,E,F0,G,I,L,V,W,a1,a7,b0,c0,c5,d3,d4,h,h1,n,r,t,targetBad]};{rcases g9 with g9|g9;{linarith only[C,F0,L,V,a1,a8,c5,d3,d5,g5,g9,gradezero,n,t,targetBad]};{rcases n0 with n0|n0;{rcases b2 with b2|b2;{linarith only[B,F0,L,Q,V,W,b0,b2,b9,c1,c2,c4,c5,d3,g5,h,n,n0,q,s2,targetBad,y]};{rcases n5 with n5|n5;{rcases w8 with w8|w8;{linarith only[G,J,a1,a8,b2,d5,f,g5,g9,j,n5,q,w8,x]};{linarith only[B,C,F0,L,V,W,a1,b0,b9,c4,c5,d3,d4,g5,h,n,n0,t,targetBad,w8]}};{linarith only[B,C,F0,L,W,a1,a8,b0,b9,c4,c5,d4,d5,g5,h,n,n0,n5,t,targetBad]}}};{linarith only[B,F,F0,L,V,W,b9,c5,d4,f,g9,h,h1,n,n0,p,t,targetBad,x]}}}};{rcases v5 with v5|v5;{rcases d4 with d4|d4;{linarith only[B,C,E,F0,I,L,V,W,a1,a3,a8,b5,c0,c5,d3,d4,g5,h,n,r,t,targetBad]};{rcases b2 with b2|b2;{linarith only[B,F0,L,V,W,a2,a8,b0,b2,b5,b9,c5,d3,d4,g5,h,n,t,targetBad]};{rcases g9 with g9|g9;{linarith only[F0,L,V,a2,c5,d3,d8,f,g0,g5,g9,gradezero,n,t,targetBad,v5]};{rcases A2 with A2|A2;{rcases j5 with j5|j5;{rcases n0 with n0|n0;{rcases B9 with B9|B9;{linarith only[A2,B,B9,C,F0,J,Q,W,a1,b0,b2,b9,c1,c2,c4,c5,f,h,n,n0,q,targetBad,v5,x,y]};{linarith only[B,B9,F0,J,Q,S,W,a8,b2,b9,c4,c5,d3,d4,g5,g9,h,j5,n,n0,targetBad,y]}};{linarith only[B,F,F0,L,V,W,a2,b9,c5,d4,f,g5,gradezero,h,h1,n,n0,t,targetBad,v5,x]}};{linarith only[A2,B,C,F0,J,L,a1,b0,b9,c5,d4,d5,f,h,j5,s2,t,targetBad,v5,x]}};{linarith only[A2,B,C,F0,J,L,V,W,a1,b0,b9,c5,d3,d4,g5,h,n,t,targetBad]}}}}};{rcases d4 with d4|d4;{linarith only[B,C,E,F0,I,J,L,W,a1,a3,b5,c0,c5,d3,d4,g5,h,r,t,targetBad,v5]};{rcases j9 with j9|j9;{rcases g1 with g1|g1;{rcases g9 with g9|g9;{linarith only[F0,J,L,V,W,c5,d3,d4,d8,f,g5,g9,gradezero,h,h1,j9,n,t,targetBad]};{rcases b2 with b2|b2;{linarith only[B,F0,I,L,V,W,b2,b9,c5,d3,d4,g5,g9,h,h1,n,t,targetBad,v5]};{rcases n0 with n0|n0;{rcases j5 with j5|j5;{linarith only[B,F0,I,J,Q,S,W,b2,b9,c1,c2,c4,c5,d3,d4,g5,g9,h,j5,n0,q,targetBad,v5,y]};{rcases r2 with r2|r2;{linarith only[B,C,F0,I,J,L,Q,V,W,a1,b0,b9,c0,c5,d3,d4,g5,h,h9,j5,r2,t,targetBad]};{linarith only[G,L,M,Q,S,W,a5,b0,b2,c1,c2,c4,c5,c6,f,g1,g5,h,j,n0,r2,targetBad,x,y]}}};{linarith only[B,F,F0,L,V,W,b0,b9,c5,d3,d4,f,g9,h,h1,n,n0,p,t,targetBad,x]}}}};{rcases g9 with g9|g9;{linarith only[F0,J,L,W,a1,c5,d3,d4,d5,d8,f,g1,g5,g9,gradezero,h,j9,t,targetBad,v5]};{rcases n0 with n0|n0;{rcases A2 with A2|A2;{rcases b2 with b2|b2;{linarith only[A2,Q,W,b2,c1,c2,c4,c5,h,n,n0,q,s2,y]};{rcases j5 with j5|j5;{linarith only[B,F0,J,Q,S,W,b2,b9,c4,c5,d3,d4,g1,g5,g9,h,j5,n0,targetBad,v5,y]};{rcases C8 with C8|C8;{linarith only[A2,B,C8,F0,J,L,Q,W,b2,b9,c1,c2,c4,c5,f,g1,g9,h,j5,n0,q,targetBad,x,y]};{rcases u9 with u9|u9;{linarith only[A2,B,C8,G,L,Q,S,W,b0,b2,b9,c0,c1,c2,c4,c5,f,g5,h9,j,n0,targetBad,u9,x]};{rcases C6 with C6|C6;{linarith only[A2,C,C6,M,Q,W,a1,a5,b2,c1,c2,c4,c5,c6,d8,f,g5,g9,h,j5,j9,n0,q,u9,x,y]};{linarith only[A2,B,C,C6,G,S,W,a1,b0,b2,b9,c1,c2,c4,c5,d5,f,g5,j,n0,targetBad,x]}}}}}};{linarith only[A2,B,C,E,F0,J,L,W,a1,b0,b9,c5,d3,d4,g5,h,t,targetBad]}};{linarith only[B,F,G,J,L,V,W,b5,b9,c5,d4,f,g9,h,h1,j,n0,t,targetBad,v5,x]}}}};{rcases n0 with n0|n0;{rcases b2 with b2|b2;{linarith only[B,C,F0,G,L,V,W,a1,b2,c5,d4,g5,h,h1,j9,n,t,targetBad]};{rcases j5 with j5|j5;{linarith only[B,F0,I,Q,S,V,W,b2,b5,c4,c5,d3,d4,g5,h,j5,j9,n,n0,targetBad,v5,y]};{linarith only[B,C,G,J,L,V,W,a1,b0,c5,d3,d4,g5,h,j,j5,j9,t,targetBad]}}};{linarith only[B,F,G,L,V,W,c5,d4,f,g5,h,h1,j,j9,n,n0,t,targetBad,x]}}}}}};{rcases n0 with n0|n0;{linarith only[B,F0,L,Q,V,W,b0,b9,c1,c2,c4,c5,d3,f,g5,h,n,n0,q,s2,targetBad,y]};{rcases d4 with d4|d4;{linarith only[B,C,E,F0,I,L,V,W,a1,a7,b0,c0,c5,d3,d4,f,h,h1,n,r,t,targetBad]};{linarith only[F,F0,I,L,M,V,a1,a7,c5,d4,d5,e4,f,h,h1,n,n0,r,s2,t,targetBad]}}};{linarith only[B,F0,G,J,L,V,W,a3,b0,c5,d3,f,gradezero,h,n,r,t,targetBad]}}}}}};{rcases n with n|n;{linarith only[B,C,E,F,F0,J,L,S,a2,b0,b9,c5,d3,d5,e4,f6,h,n,p,targetBad,y]};{rcases c1 with c1|c1;{linarith only[B,E,F,F0,L,M,V,b9,c1,c5,f4,g5,g7,gradezero,h,h1,n,t,targetBad,y]};{linarith only[B,E,F,F0,L,M,V,b9,c1,c5,f4,g5,g7,gradezero,h,h1,n,t,targetBad,y]}}}}};{rcases a7 with a7|a7;{linarith only[a3,a7,f4]};{rcases c5 with c5|c5;{rcases b6 with b6|b6;{rcases n with n|n;{linarith only[B,C,I,J,L,M,S,a2,a6,b5,b6,b9,c5,d5,e4,f4,n,p,targetBad]};{linarith only[B,C,I,L,M,V,a2,a6,b5,b6,b9,c5,e4,f4,n,p,t,targetBad]}};{rcases b8 with b8|b8;{rcases n with n|n;{rcases r2 with r2|r2;{linarith only[C,E,F0,I,J,L,M,Q,S,a7,b5,b6,b8,c5,d3,e4,f4,h,h1,h9,n,r,r2,targetBad]};{linarith only[C,E,F0,I,J,M,S,a5,b5,b6,c5,c6,d3,e4,f6,h1,n,r2,targetBad]}};{rcases e8 with e8|e8;{linarith only[C,F0,I,L,M,V,b5,b8,b9,c5,d3,e4,e8,f4,g5,gradezero,h1,n,targetBad]};{linarith only[C,F0,I,J,L,M,V,a7,b5,b6,b8,b9,c5,d3,e4,e8,h,h1,n,r,t,targetBad]}}};{rcases u7 with u7|u7;{rcases h7 with h7|h7;{rcases n with n|n;{linarith only[E,S,h7,n]};{rcases r2 with r2|r2;{linarith only[E,F0,I,L,M,N,Q,V,b5,b9,c0,c4,c5,d3,f4,g5,h9,n,r2,t,targetBad,u7]};{linarith only[C,F0,I,L,M,V,a2,a5,b6,b8,c5,c6,d3,e4,f6,h1,n,r2,t,targetBad]}}};{rcases n with n|n;{rcases r2 with r2|r2;{rcases p0 with p0|p0;{linarith only[C,E,F0,I,J,L,M,Q,S,a2,b5,b6,b9,c0,c4,c5,d3,e4,f4,h9,p0,r2,targetBad]};{linarith only[E,F,F0,I,J,L,M,N,S,a2,b0,b6,b9,c5,d3,f4,n,p0,targetBad]}};{linarith only[C,E,F0,I,J,M,S,W,a5,b5,b6,c5,c6,d3,e4,h1,n,r2,targetBad]}};{linarith only[B,C,F0,I,L,M,V,b5,b6,b9,c5,d3,e4,f4,h1,h7,n,targetBad]}}};{linarith only[E,F,F0,L,M,N,V,b5,b6,b9,c5,d0,d3,f4,h1,s2,t,targetBad,u7]}}}};{rcases a9 with a9|a9;{rcases d2 with d2|d2;{rcases e1 with e1|e1;{rcases n with n|n;{linarith only[C,E,F0,I,J,L,M,S,W,a7,c5,d3,d5,e1,e4,g7,h,h1,n,r,targetBad]};{linarith only[C,F0,I,L,M,V,a7,a9,b0,d2,e1,f6,g7,h1,n,p,r,t,targetBad]}};{rcases n with n|n;{rcases P with P|P;{linarith only[C,E,I,J,L,M,N,P,S,a7,a9,b0,c5,e1,f6,g0,g5,h,j,n,r,targetBad]};{linarith only[E,G,J,L,M,N,P,S,W,a7,a9,b0,c5,d5,e5,g0,g5,h,j,n,r,targetBad]}};{rcases P with P|P;{linarith only[B,I,L,M,P,V,a9,b0,b9,e1,f4,g5,g7,j,n,t,targetBad]};{linarith only[F0,G,I,L,P,V,a2,a9,b0,c5,g5,gradezero,n,t,targetBad]}}}};{rcases n with n|n;{linarith only[B,C,E,F0,J,L,S,W,b0,b9,c5,d2,d3,e4,e5,g5,h,h1,n,targetBad]};{rcases e1 with e1|e1;{linarith only[B,C,F0,I,L,M,V,b0,b5,b9,c5,d3,e1,e4,f4,gradeone,gradezero,h1,n,t,targetBad]};{rcases P with P|P;{linarith only[B,I,L,M,P,V,a9,b0,b9,e1,f4,g5,g7,j,n,t,targetBad]};{linarith only[C,F0,I,L,P,V,a9,b0,c5,e5,g5,gradezero,n,t,targetBad]}}}}};{rcases a1 with a1|a1;{rcases n with n|n;{linarith only[E,F0,J,L,M,N,S,W,a1,a9,b0,b5,b9,c5,d3,f4,g5,n,targetBad]};{linarith only[B,F0,I,J,L,M,V,W,a1,a7,a9,b0,b9,c5,d3,f4,g0,g5,h,n,r,t,targetBad]}};{rcases d4 with d4|d4;{rcases n with n|n;{linarith only[B,C,F0,J,L,M,S,W,a1,a9,b0,b9,c0,c5,d3,d4,f4,g5,h,n,targetBad]};{linarith only[B,C,F0,I,L,M,V,W,a1,a9,b0,b9,c0,c5,d3,d4,f4,g5,h,n,t,targetBad]}};{rcases c3 with c3|c3;{rcases n0 with n0|n0;{linarith only[B,C,F0,M,V,W,a1,a2,a7,b0,b9,c3,c4,c5,d3,d4,g5,h,h1,n0,r,t,targetBad]};{linarith only[B,F,F0,L,V,W,a2,a9,b5,b9,c3,c5,d3,d4,gradezero,h,h1,n0,t,targetBad]}};{rcases n with n|n;{rcases r2 with r2|r2;{linarith only[B,F0,I,J,L,Q,S,W,a7,a9,b0,c0,c5,d3,d4,d5,e4,g5,h,h9,n,r,r2,targetBad]};{rcases B9 with B9|B9;{rcases d7 with d7|d7;{linarith only[C,E,F0,J,M,S,W,a1,a5,c5,c6,d4,d5,d7,h,h1,n,r2,targetBad]};{linarith only[B9,C,E,F0,J,M,S,W,a1,a5,c5,c6,d4,d7,g5,h,h1,n,r2,targetBad]}};{linarith only[B,B9,C,E,F0,J,L,S,W,a1,b0,b9,c5,d3,d4,d5,g5,h,n,targetBad]}}};{rcases v5 with v5|v5;{rcases P with P|P;{rcases w8 with w8|w8;{rcases n0 with n0|n0;{rcases c1 with c1|c1;{linarith only[B,C,F0,I,L,V,a1,b0,b9,c0,c1,c3,c5,d3,d4,e4,g5,h,n,t,targetBad]};{rcases b2 with b2|b2;{linarith only[b2,c3,n,t]};{rcases j5 with j5|j5;{rcases y with y|y;{rcases a8 with a8|a8;{rcases n5 with n5|n5;{linarith only[L,P,Q,S,W,a1,a2,a6,a8,b2,c1,c2,c4,c5,d5,g5,gradeone,h,j,j2,j5,n0,n5,q,targetBad,w8,y]};{linarith only[B,C,F0,J,L,P,W,a1,a8,b0,b9,c3,c5,d3,d4,d5,g5,h,n,n5,t,targetBad,w8]}};{rcases B9 with B9|B9;{linarith only[B9,C,P,Q,S,W,a1,b0,b2,c1,c2,c4,c5,d4,g5,h,n0,q,v5,w8,y]};{linarith only[B,B9,F0,L,Q,S,V,W,a8,b0,b2,b9,c1,c2,c4,c5,d3,d4,g5,h,j5,n,n0,q,targetBad,y]}}};{linarith only[F,P,a2,b5,c1,c3,d5,e4,h,n,p,t,w8,y]}};{linarith only[B,C,F0,J,L,P,W,a1,a2,b0,b9,c3,c5,d3,d4,g5,h,j5,p,t,targetBad,v5,w8]}}}};{linarith only[B,F,G,J,L,P,V,a2,b5,b9,c3,c5,d4,h,h1,j,n,n0,t,targetBad,v5]}};{linarith only[B,C,F0,L,V,W,a1,b0,b9,c3,c5,d3,d4,g5,h,n,t,targetBad,w8]}};{linarith only[F0,G,J,L,P,V,a1,b0,c5,d5,g5,gradezero,n,t,targetBad,v5]}};{rcases f with f|f|f;{rcases c1 with c1|c1;{linarith only[B,C,F0,I,L,V,W,a1,a9,b0,b9,c0,c1,c5,d3,d4,g5,h,n,t,targetBad]};{rcases j9 with j9|j9;{rcases b2 with b2|b2;{linarith only[b2,c3,n,t]};{rcases j5 with j5|j5;{rcases g9 with g9|g9;{linarith only[F0,L,S,V,W,c5,d3,d4,d8,f,g5,g9,gradezero,h,h1,j5,j9,n,t,targetBad]};{rcases g1 with g1|g1;{rcases n0 with n0|n0;{rcases r2 with r2|r2;{linarith only[B,F0,I,Q,S,V,W,b2,b9,c0,c4,c5,d3,d4,g5,g9,h,h9,j5,n,n0,r2,targetBad,v5]};{linarith only[B,G,M,S,W,a5,b0,b2,b9,c1,c2,c4,c5,c6,d3,g1,g5,j,j5,n,n0,r2,targetBad,v5]}};{linarith only[B,F,F0,L,V,W,b9,c5,d4,f,g9,h,h1,j5,n,n0,p,t,targetBad,x]}};{linarith only[B,F0,L,S,V,W,b2,b9,c5,d3,d4,g1,g5,g9,h,h1,j5,n,targetBad,v5]}}};{rcases A2 with A2|A2;{rcases n0 with n0|n0;{rcases u7 with u7|u7;{rcases g1 with g1|g1;{rcases r2 with r2|r2;{linarith only[A2,B,F0,I,J,L,Q,a9,b0,b9,c0,c3,c5,d3,d4,h,h9,j5,p,r2,t,targetBad]};{linarith only[A2,B,C,G,L,M,a1,a5,b0,b9,c1,c2,c3,c5,c6,f,g1,g5,j,j5,r2,t,targetBad,x]}};{rcases C8 with C8|C8;{rcases y with y|y;{linarith only[A2,C8,F0,L,Q,b2,c1,c2,c3,c4,c5,d8,f,g1,g5,gradezero,h,j5,j9,targetBad,u7,y]};{linarith only[C8,F,a2,c1,c3,c5,d0,e2,f,h,j5,p,t,v5,x,y]}};{rcases C6 with C6|C6;{rcases u9 with u9|u9;{linarith only[A2,B,C8,F0,G,J,Q,S,W,b0,b2,b5,b9,c0,c1,c2,c4,c5,d3,d4,g5,h,h9,j,targetBad,u7,u9]};{rcases y with y|y;{linarith only[C,C6,F0,M,Q,W,a1,a5,b2,c1,c2,c3,c4,c5,c6,d8,f,g5,gradeone,h,j5,j9,q,targetBad,u7,u9,y]};{linarith only[B,C8,F,F0,J,a2,b0,b9,c1,c3,c5,d3,d5,e4,h,j5,p,t,targetBad,u7,y]}}};{linarith only[A2,B,C,C6,G,S,a1,b0,b2,b9,c1,c2,c4,c5,d5,f,g1,j,targetBad,u7,x]}}}};{linarith only[A2,B,C,G,L,S,a1,b2,b9,c1,c2,c4,c5,f,g5,j,n0,targetBad,u7,x]}};{linarith only[B,F,G,J,L,W,b9,c3,c5,d0,d4,f,h,h1,j,j5,n0,t,targetBad,x]}};{linarith only[A2,B,C,F0,J,L,W,a1,b0,b9,c3,c5,d3,d4,g5,h,j5,t,targetBad]}}}};{rcases j5 with j5|j5;{rcases d7 with d7|d7;{linarith only[B,C,F0,G,J,L,S,V,W,a1,c3,c5,d3,d4,d7,f,g5,gradezero,h,h1,j,j5,j9,n,t,targetBad,x]};{rcases b2 with b2|b2;{linarith only[b2,c3,n,t]};{rcases n0 with n0|n0;{linarith only[B,F0,G,I,J,L,S,V,W,b2,c3,c4,c5,d3,d4,g5,gradezero,h,j,j5,j9,n,n0,t,targetBad,v5]};{linarith only[B,F,F0,I,J,L,a1,b0,c3,c5,d3,d4,d5,d7,h,h1,j9,n,n0,t,targetBad]}}}};{linarith only[B,C,G,J,L,W,a1,b0,c3,c5,d3,d4,g5,h,j,j5,j9,t,targetBad]}}}};{linarith only[c3,f,n,t]};{linarith only[B,F0,G,J,L,V,W,b0,b9,c5,d3,d4,f,gradezero,h,n,t,targetBad]}}}}}}}}}}

private theorem branch62i_1 {k l s a d o z i b yy R H T v w g e m xr yr uu zz rA rE:ℤ}
 (B:0≤ H) (C:0≤ k+2*i-m) (E:0≤ g)
 (F:0≤ a-o-yy+R-g+zz) (F0:0≤ i-b) (G:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v)
 (I:0≤ a-z) (J:0≤ 2+yy+v-g) (L:0≤ k+3*i+T)
 (M:0≤ k-2*a-4*R+4*H-2*xr) (N:0≤ 1-i-H) (P:0≤ -i∨0≤ -1+i)
 (Q:0≤ a-o+2*R-T-2*g+uu) (S:0≤ 2-rA) (V:0≤ yy+v-g+rA)
 (W:0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m) (a1:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m) (a2:0≤ -a-2*d+3*o+i)
 (a3:0≤ 2-rE) (a5:0≤ -a+o-2*R+T+2*g-uu) (a7:0≤ -4-xr+rE∨0≤ xr-rE)
 (a9:0≤ -k∨0≤ -2+k) (b0:0≤ 1-z) (b1:0≤ 1-e)
 (b2:0≤ -g∨0≤ -yy) (b5:0≤ a) (b9:0≤ 2+2*w)
 (c0:0≤ -k+2*a+4*R-4*H+2*xr) (c1:0≤ -xr∨0≤ -yr) (c2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (c3:0≤ -rA∨0≤ -2+rA) (c4:0≤ -a+o+yy-R+g-zz) (c5:0≤ l-2*s+o)
 (c7:0≤ -yr+uu) (d2:0≤ -yr∨0≤ -2+yr) (d3:0≤ i)
 (d4:0≤ -xr+yr∨0≤ yr) (d5:0≤ 2*o+4*g-m) (d7:0≤ -d∨0≤ -1+d)
 (d8:0≤ -H+e) (e2:0≤ s) (e4:0≤ m)
 (e5:0≤ -2*l+4*i+3*m) (f:0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ -1+g∧0≤ -1-2*d+o) (f4:0≤ xr-yr∨0≤ xr)
 (f6:0≤ 2*a+2*i+4*R+m) (g0:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v) (g1:0≤ -a+z∨0≤ -2+a-z)
 (g3:0≤ 10*k-7*l-s+4*a+9*d-7*o-2*z+39*i-6*b+10*yy+5*v) (g4:0≤ -4-4*R∨0≤ 4*R) (g5:0≤ -2*d+o)
 (g7:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b) (g9:0≤ -z∨0≤ -1+z) (gradeone:0≤ 46*k-28*l-20*s+20*a+40*d-20*o-8*z+148*i+74*yy-8*R+16*H+37*v+16*w)
 (gradezero:0≤ 21*k-13*l-6*s+11*a+24*d-13*o-7*z+70*i+36*yy-2*R+4*H+2*T+18*v+4*w) (h:0≤ -l-2*a+o-4*R+2*g-2*yr) (h1:0≤ -d+o-z+i)
 (j:0≤ b) (j3:0≤ rE) (j5:0≤ yy-g+rA∨0≤ -4-yy+g-rA)
 (j9:0≤ -1-w∨0≤ w) (k7:0≤ 1-d∨0≤ -2+d) (l0:0≤ 4-4*yy+4*g-xr-4*rA+rE∨0≤ -8+4*yy-4*g+xr+4*rA-rE)
 (m4:0≤ -2+yy-g∨0≤ -yy+g) (n:0≤ -4+yy-g+rA∨0≤ -yy+g-rA) (n0:0≤ -4+yy-R+T-g+2*zz+rA∨0≤ -yy+R-T+g-2*zz-rA)
 (p:0≤ 1+2*d-o) (p0:0≤ -8+yy-R+T-g+2*zz+rA∨0≤ 4-yy+R-T+g-2*zz-rA) (q:0≤ -l+2*s-o)
 (r:0≤ 2*w+yr+rE) (r3:0≤ -4+R-T-xr+rE∨0≤ -R+T+xr-rE) (s2:0≤ rA)
 (t:0≤ yy) (targetBad:12*k-17*s+6*a-d+7*o-11*z+49*i-2*b+22*yy-R+2*H+2*T+11*v+2*w≤ -1) (u8:0≤ -8-R+T+2*zz∨0≤ 4+R-T-2*zz)
 (v1:0≤ -8-4*R∨0≤ 4+4*R) (v5:0≤ 4-k+2*a∨0≤ -8+k-2*a) (w3:0≤ 8-5*R+T∨0≤ -12+5*R-T)
 (w8:0≤ l-2*a-o-2*g∨0≤ -4-l+2*a+o+2*g) (x:0≤ -i+e) (y:0≤ yr-uu∨0≤ yr-zz):False:=by
 rcases f4 with f4|f4;{rcases a1 with a1|a1;{rcases c1 with c1|c1;{rcases a9 with a9|a9;{rcases y with y|y;{rcases n with n|n;{rcases P with P|P;{linarith only[C,E,F0,I,J,L,M,P,Q,S,a3,a9,b5,b9,c5,d3,e4,f4,gradezero,h,h1,n,r,targetBad,y]};{linarith only[E,F0,I,J,L,P,Q,S,a1,b0,c5,d5,e4,g5,gradezero,h,n,targetBad,y]}};{rcases P with P|P;{linarith only[E,F0,I,L,M,P,Q,V,a3,a9,b5,b9,c5,f4,gradezero,h,h1,n,r,t,targetBad,y]};{linarith only[C,E,F0,I,L,P,Q,V,a1,b0,c5,e4,g5,gradeone,h,n,t,targetBad,y]}}};{rcases n with n|n;{linarith only[E,F,M,N,S,a2,a9,c1,c2,c5,d3,f4,h,n,p,q,y]};{linarith only[E,F,F0,G,L,M,V,b9,c0,c1,c2,c5,f4,g7,gradeone,h,h1,n,t,targetBad,y]}}};{rcases n with n|n;{linarith only[B,E,F0,I,J,L,S,a1,a3,a9,b0,c0,c1,c5,d3,g0,g5,h,n,r,targetBad]};{linarith only[E,F0,I,L,M,N,V,a1,a3,a9,b0,c1,c2,c5,d3,f4,g5,n,r,t,targetBad]}}};{rcases y with y|y;{rcases P with P|P;{rcases a9 with a9|a9;{rcases n with n|n;{linarith only[E,F0,I,J,L,M,P,Q,S,a3,a9,b9,c2,c5,f4,gradeone,gradezero,h,h1,n,r,targetBad,y]};{linarith only[E,F0,I,L,M,P,Q,V,a3,a9,b9,c2,c5,f4,gradeone,gradezero,h,h1,n,r,t,targetBad,y]}};{rcases n with n|n;{linarith only[E,F0,I,J,M,N,S,a1,a3,a5,a9,b0,b9,c2,c5,c7,d3,f4,g5,n,r,targetBad]};{linarith only[E,F0,I,L,M,Q,V,a1,a3,a9,b0,b9,c2,c5,d3,f4,g5,h,n,r,t,targetBad,y]}}};{rcases n with n|n;{linarith only[E,F0,J,L,P,Q,S,a1,b0,b5,c5,d5,e4,g5,gradezero,h,n,targetBad,y]};{linarith only[E,F0,I,L,M,P,Q,V,a1,a2,a3,b0,b9,c2,c5,d3,f4,g3,g5,gradezero,h,n,r,t,targetBad,y]}}};{rcases n with n|n;{linarith only[E,F,F0,J,M,N,S,a2,a5,b0,b9,c1,c2,c5,c7,d3,e2,f4,h,n,p,q,targetBad,y]};{linarith only[B,E,F,F0,L,M,V,b9,c1,c2,c5,f4,g5,g7,gradezero,h,h1,n,q,t,targetBad,y]}}}};{rcases g9 with g9|g9;{rcases n with n|n;{linarith only[E,F0,G,J,L,S,a5,c2,c5,c7,d3,g5,g9,gradezero,n,targetBad]};{linarith only[F0,G,J,L,V,a5,c2,c5,c7,d3,g5,g9,gradezero,n,t,targetBad]}};{rcases d7 with d7|d7;{rcases n with n|n;{linarith only[E,F0,I,J,L,S,a1,b0,c5,d3,d5,d7,g7,g9,gradezero,h1,n,targetBad]};{linarith only[F0,G,J,L,V,a5,c2,c5,c7,d7,gradezero,h1,n,t,targetBad]}};{rcases a7 with a7|a7;{rcases n with n|n;{rcases w8 with w8|w8;{rcases d4 with d4|d4;{linarith only[B,C,E,I,a1,b1,c0,d4,d7,g5,g9,h,w8,x]};{linarith only[B,C,E,I,a1,a3,a7,b1,c0,d4,d7,g5,g9,h,w8,x]}};{rcases d4 with d4|d4;{linarith only[B,C,E,F0,I,J,S,a1,a3,a5,a7,b0,c0,c2,c5,c7,d3,d4,g5,g9,n,r,targetBad,w8]};{linarith only[B,C,E,F0,I,J,S,a1,a3,a5,a7,b0,c0,c2,c5,c7,d3,d4,g5,g9,n,r,targetBad,w8]}}};{rcases w8 with w8|w8;{rcases d4 with d4|d4;{linarith only[B,C,E,I,a1,b1,c0,d4,d7,g5,g9,h,w8,x]};{linarith only[B,C,E,I,a1,a3,a7,b1,c0,d4,d7,g5,g9,h,w8,x]}};{rcases d4 with d4|d4;{linarith only[B,C,E,F0,I,V,a1,a3,a5,a7,b0,c0,c2,c5,c7,d3,d4,g5,g9,n,r,t,targetBad,w8]};{linarith only[B,C,E,F0,I,V,a1,a3,a5,a7,b0,c0,c5,c7,d3,d4,e4,g5,g9,h,n,r,t,targetBad]}}}};{rcases c1 with c1|c1;{rcases d4 with d4|d4;{rcases n with n|n;{rcases w8 with w8|w8;{linarith only[B,C,E,I,a1,b1,c0,d4,d7,g5,g9,h,w8,x]};{linarith only[B,C,E,F0,I,J,M,S,a1,a5,a7,b0,c0,c1,c2,c5,c7,d3,d4,g5,g9,n,r,targetBad,w8]}};{rcases w8 with w8|w8;{linarith only[B,C,E,I,a1,b1,c0,d4,d7,g5,g9,h,w8,x]};{linarith only[B,C,E,F0,I,M,V,a1,a5,a7,b0,c0,c1,c2,c5,c7,d3,d4,g5,g9,j3,n,r,t,targetBad,w8]}}};{rcases n with n|n;{rcases w8 with w8|w8;{linarith only[B,C,E,F0,I,J,M,S,a1,a5,a7,b0,c0,c1,c5,c7,d4,e4,g5,g9,h,n,r,targetBad,w8]};{linarith only[B,C,E,F0,I,J,M,S,a1,a5,a7,b0,c0,c1,c2,c5,c7,d3,d4,g5,g9,n,r,targetBad,w8]}};{rcases w8 with w8|w8;{linarith only[B,C,E,I,a1,b1,c0,c1,d4,d7,g5,g9,h,w8,x]};{linarith only[B,C,E,F0,I,M,V,a1,a5,a7,b0,c0,c1,c2,c5,c7,d3,d4,g5,g9,n,r,t,targetBad,w8]}}}};{rcases d4 with d4|d4;{rcases n with n|n;{rcases w8 with w8|w8;{linarith only[B,C,E,I,a1,b1,c0,d4,d7,g5,g9,h,w8,x]};{linarith only[B,C,E,F0,I,J,L,S,a1,a7,b0,c0,c1,c2,c5,d3,d4,g5,g9,h,n,r,targetBad,w8]}};{rcases w8 with w8|w8;{linarith only[B,C,E,I,a1,b1,c0,d4,d7,g5,g9,h,w8,x]};{linarith only[B,C,E,F0,I,L,V,a1,a7,b0,c0,c1,c2,c5,d3,d4,g5,g9,h,n,r,t,targetBad,w8]}}};{rcases n0 with n0|n0;{rcases m4 with m4|m4;{rcases w8 with w8|w8;{rcases b2 with b2|b2;{linarith only[I,W,a1,b1,b2,d4,d7,g5,g9,h,w8,x]};{linarith only[E,b2,m4]}};{rcases j9 with j9|j9;{linarith only[C,E,F0,I,J,L,M,W,a1,a7,b0,c1,c5,d3,d8,g5,g9,h,j9,m4,r,targetBad,w8]};{linarith only[B,C,E,F0,I,J,L,W,a1,b0,c5,d3,d4,g5,g9,h,j9,m4,targetBad,w8,x]}}};{rcases n with n|n;{linarith only[S,m4,n]};{rcases f with f|f|f;{rcases c3 with c3|c3;{rcases b2 with b2|b2;{rcases j9 with j9|j9;{linarith only[F0,I,M,V,W,a1,a7,b0,b2,c1,c3,c4,c5,d3,d8,f,g5,g9,h,j9,n0,r,t,targetBad,x]};{linarith only[B,C,E,F0,I,V,W,a1,b0,c3,c4,c5,d3,d4,g5,g9,h,j9,n0,t,targetBad,x]}};{rcases j9 with j9|j9;{rcases j5 with j5|j5;{linarith only[F0,I,M,V,W,a1,a7,b0,b2,c1,c3,c4,c5,d3,d8,f,g5,g9,h,j5,j9,n0,r,t,targetBad,x]};{linarith only[B,C,F0,I,V,W,a1,b0,b9,c3,c4,c5,d3,d4,g5,g9,h,j5,n0,t,targetBad,x]}};{linarith only[B,C,E,F0,I,V,W,a1,b0,c3,c4,c5,d3,d4,g5,g9,h,j9,n0,t,targetBad,x]}}};{rcases y with y|y;{rcases w8 with w8|w8;{rcases b2 with b2|b2;{linarith only[b2,c3,n,t]};{rcases v5 with v5|v5;{linarith only[C,Q,W,a1,b2,c1,c4,f,g5,n,n0,v5,w8,x,y]};{rcases j5 with j5|j5;{rcases k7 with k7|k7;{linarith only[B,G,I,Q,S,W,a1,b0,b2,b9,c1,c2,c4,c5,f,g0,g9,j,j5,k7,n,n0,targetBad,x,y]};{rcases g1 with g1|g1;{rcases p0 with p0|p0;{rcases l0 with l0|l0;{linarith only[B,C,I,Q,a1,a3,c0,c3,c4,d4,f,g9,h,j5,l0,p0,w8,x,y]};{rcases v1 with v1|v1;{linarith only[Q,S,W,a1,b0,b2,c1,c2,c4,f,g1,g5,j5,p0,v1,x,y]};{rcases w3 with w3|w3;{linarith only[F0,I,M,Q,V,c3,c5,d3,d4,d8,f,g5,g9,h,j3,l0,n,r,t,targetBad,v1,w3,y]};{linarith only[I,S,W,a1,a5,b2,c7,d4,f,g5,g9,h,j5,w3,w8,x]}}}};{linarith only[B,F,F0,I,S,V,a5,b9,c5,c7,d3,d4,g5,g9,h,j5,k7,n,p0,t,targetBad,v5]}};{linarith only[B,F0,S,V,W,a1,a5,b2,b9,c5,c7,d3,d4,g1,g5,g9,h,j5,n,targetBad,v5,w8,x]}}};{rcases r3 with r3|r3;{rcases l0 with l0|l0;{linarith only[B,C,F0,I,J,a1,a3,a5,b0,b9,c0,c3,c5,c7,d3,d4,g5,g9,h,j5,l0,r3,t,targetBad]};{rcases j9 with j9|j9;{linarith only[G,I,J,M,S,W,a1,a5,b0,b2,c1,c2,c5,c7,d3,d8,f,g5,j,j5,j9,l0,r,targetBad,x]};{rcases w3 with w3|w3;{linarith only[B,C,F0,J,S,W,a1,a5,b0,b2,c2,c5,c7,d3,d4,g5,j5,j9,l0,r3,targetBad,w3,x]};{linarith only[B,C,F0,I,J,W,a1,a5,b0,c3,c5,c7,d3,d4,g5,g9,h,j5,j9,t,targetBad,w3,x]}}}};{rcases l0 with l0|l0;{rcases g1 with g1|g1;{linarith only[B,C,G,M,a1,a5,b0,b9,c1,c2,c3,c5,c7,f,g1,g5,j,j5,l0,r,r3,t,targetBad,x]};{linarith only[B,C,F0,J,a1,a3,b0,b9,c0,c3,c4,c5,d3,d4,g1,g5,h,j5,l0,n0,t,targetBad]}};{rcases j9 with j9|j9;{linarith only[G,I,J,M,S,W,a1,a5,b0,b2,b9,c1,c2,c5,c7,d3,d4,d8,f,g5,g9,j,j5,j9,l0,r,targetBad,x]};{rcases g1 with g1|g1;{linarith only[B,G,L,M,a5,b0,c1,c2,c3,c5,c7,f,g0,g1,g5,j,j3,j5,j9,r3,t,targetBad,x]};{rcases p0 with p0|p0;{linarith only[B,C,F0,J,S,W,a1,b0,c4,c5,d3,d4,g1,g5,h,j5,j9,p0,t,targetBad,x]};{linarith only[B,C,F,G,J,a1,a5,b0,c2,c3,c5,c7,d3,d4,g5,j,j5,j9,p0,t,targetBad]}}}}}}}}};{rcases l0 with l0|l0;{linarith only[B,C,F0,I,V,a1,a3,a5,b0,b9,c0,c2,c3,c5,c7,d3,d4,g5,l0,n,t,targetBad,w8]};{rcases j9 with j9|j9;{linarith only[C,F0,I,M,S,V,W,a1,a5,b0,b9,c1,c2,c5,c7,d3,d4,d8,f,g5,j9,l0,n,r,targetBad,w8,x]};{linarith only[B,C,F0,I,V,W,a1,a5,b0,c2,c5,c7,d3,d4,g5,j9,n,t,targetBad,w8,x]}}}};{linarith only[C,F,F0,M,V,a1,a2,a5,b0,b9,c1,c2,c3,c5,c7,d3,d7,d8,f,f4,h,n,q,t,targetBad,y]}}};{rcases j9 with j9|j9;{linarith only[F0,I,M,V,W,a1,a7,b0,b1,b9,c1,c4,c5,d3,d4,d8,f,g5,g9,h,j9,n,n0,r,t,targetBad]};{linarith only[B,C,F0,I,V,W,a1,b0,c4,c5,d3,d4,f,g5,g9,h,j9,n,n0,t,targetBad,x]}};{linarith only[F0,G,J,L,V,a5,b0,c2,c5,c7,d3,f,gradezero,n,t,targetBad]}}}};{linarith only[B,E,F,F0,I,L,V,a1,a5,b0,b9,c5,c7,d3,d4,d5,d7,g5,g9,h,n0,t,targetBad]}}}}}}}};{rcases a7 with a7|a7;{linarith only[M,a3,a7,c0,f4]};{rcases d4 with d4|d4;{rcases n with n|n;{rcases y with y|y;{rcases g4 with g4|g4;{linarith only[B,C,E,F0,J,L,Q,S,W,a7,b0,c0,c5,d3,d4,f6,g4,g5,h,n,r,targetBad,x,y]};{linarith only[B,E,F0,I,J,L,M,Q,S,a7,c0,c5,d3,d4,f4,g4,h,h1,n,r,targetBad,y]}};{linarith only[C,E,F,F0,J,L,M,S,W,a7,b0,c5,d3,e4,e5,g5,h,h1,n,r,targetBad,x,y]}};{rcases a1 with a1|a1;{rcases c1 with c1|c1;{rcases y with y|y;{linarith only[B,E,F0,G,I,L,Q,V,a1,a7,b0,c0,c1,c5,d3,h,h1,n,r,t,targetBad,y]};{rcases g4 with g4|g4;{rcases P with P|P;{linarith only[B,F0,L,P,V,a1,b0,b9,c0,c1,c5,g4,g5,g7,h1,n,t,targetBad]};{linarith only[C,F0,I,L,P,V,a1,b0,c5,e4,g5,g7,gradeone,n,t,targetBad]}};{linarith only[C,F,F0,I,L,M,V,b9,c5,d3,e4,f4,g4,g5,gradezero,h,h1,n,t,targetBad,y]}}};{rcases y with y|y;{linarith only[E,F0,I,L,M,Q,V,a1,a7,b0,c1,c2,c5,d3,g3,gradezero,h,h1,j,n,r,t,targetBad,y]};{linarith only[C,E,F,F0,L,M,V,a1,a7,c1,c2,c5,e4,g7,gradezero,h,h1,n,r,t,targetBad,y]}}};{rcases g4 with g4|g4;{linarith only[B,C,F0,I,L,V,W,a1,a7,b0,b9,c0,c5,d4,f6,g4,g5,h,n,r,t,targetBad,x]};{linarith only[B,C,E,F0,I,L,M,V,a1,a7,c0,c5,d3,d4,f4,g4,h,h1,n,r,t,targetBad]}}}};{rcases n0 with n0|n0;{rcases b2 with b2|b2;{rcases d2 with d2|d2;{rcases m4 with m4|m4;{rcases g9 with g9|g9;{linarith only[E,F0,J,L,W,a5,b5,c2,c5,c7,d2,d3,d4,e5,g5,g7,g9,gradeone,m4,targetBad,x]};{rcases y with y|y;{rcases g4 with g4|g4;{rcases a1 with a1|a1;{linarith only[E,F0,J,L,M,Q,W,a1,a7,b0,c5,d2,e5,g4,g5,h,h1,m4,r,targetBad,x,y]};{linarith only[C,F0,J,L,M,W,a1,a7,b0,b2,c5,d4,g4,g5,h,h1,m4,r,targetBad,x]}};{rcases a1 with a1|a1;{linarith only[E,F0,I,J,L,M,Q,a1,a7,b0,c5,d3,d4,g4,g5,g9,h,m4,r,targetBad,y]};{rcases j9 with j9|j9;{linarith only[F0,I,J,L,M,W,a1,a7,b0,b1,b2,c5,d2,d3,d8,g4,g5,g9,h,j9,m4,r,targetBad]};{linarith only[B,C,E,F0,I,J,W,a1,a5,b0,c5,c7,d3,d4,g4,g5,g9,h,j9,m4,targetBad,x]}}}};{linarith only[C,F,F0,J,L,M,W,a7,b0,b2,c5,d3,d4,d5,e4,g5,h,m4,r,targetBad,x,y]}}};{rcases n with n|n;{linarith only[S,m4,n]};{rcases a1 with a1|a1;{linarith only[I,M,N,V,W,a1,a7,b0,b2,c2,c4,c5,d2,d3,e4,g0,g5,j,n,n0,r,t,targetBad,x]};{rcases j9 with j9|j9;{linarith only[B,C,F0,I,M,V,W,a1,a7,b0,b2,b9,c4,c5,d2,d3,d4,d8,g5,h,j9,n,n0,r,t,targetBad]};{linarith only[B,C,F0,I,V,W,a1,b0,b2,c4,c5,d3,d4,g5,h,j9,n,n0,t,targetBad,x]}}}}};{rcases c1 with c1|c1;{rcases n with n|n;{rcases y with y|y;{linarith only[B,C,E,F0,I,J,L,Q,S,b0,b9,c0,c1,c5,d2,d3,e4,g5,h,n,targetBad,y]};{linarith only[B,C,E,F,F0,J,L,S,b0,b9,c0,c1,c5,d2,d3,e2,e4,g0,g5,h,n,targetBad,y]}};{rcases g4 with g4|g4;{linarith only[B,C,F0,L,V,b0,b2,b9,c0,c1,c5,d2,d3,e4,g4,g5,g7,h,n,t,targetBad]};{linarith only[F0,I,L,M,N,V,b0,b2,b9,c5,d2,d3,f4,g0,g4,g5,h,n,t,targetBad]}}};{linarith only[c1,d2]}}};{rcases n with n|n;{linarith only[E,S,b2,n]};{rcases a1 with a1|a1;{rcases y with y|y;{linarith only[C,E,F0,I,L,M,Q,V,a1,a7,b0,c4,c5,d3,f6,g5,h,n,n0,r,t,targetBad,y]};{rcases g4 with g4|g4;{rcases g1 with g1|g1;{linarith only[C,F,F0,L,V,a1,b0,b1,c5,f6,g1,g4,g5,gradeone,h,n,t,targetBad,x,y]};{linarith only[B,C,F,F0,L,V,a1,b0,b9,c5,d3,e4,f6,g1,g5,h,n,t,targetBad,y]}};{linarith only[C,F,F0,I,L,V,b0,c5,d3,e4,g4,gradeone,h,h1,n,t,targetBad,y]}}};{rcases c1 with c1|c1;{linarith only[B,C,E,F0,I,M,V,a1,a7,b0,c0,c1,c4,c5,d3,d4,g5,h,n,n0,r,t,targetBad]};{rcases y with y|y;{rcases j9 with j9|j9;{rcases g9 with g9|g9;{linarith only[F0,J,L,S,V,a5,b1,c1,c2,c4,c5,c7,d3,d4,d8,g5,g9,gradezero,j9,n,n0,t,targetBad]};{rcases f with f|f|f;{rcases k7 with k7|k7;{linarith only[F0,I,Q,S,V,W,a1,b0,b2,c1,c2,c4,c5,d3,d8,f,g9,gradezero,h,j9,k7,n,n0,targetBad,x,y]};{rcases l0 with l0|l0;{rcases j5 with j5|j5;{rcases v5 with v5|v5;{rcases c3 with c3|c3;{linarith only[F0,I,L,M,V,W,a1,a7,b0,b2,b9,c1,c3,c5,d3,d4,d8,e4,f,g5,h,j5,j9,n,r,t,targetBad,x]};{linarith only[B,C,F0,Q,V,a1,a3,b0,b9,c0,c1,c2,c3,c4,c5,d3,d4,f,g5,h,j5,l0,n,n0,t,targetBad,v5,x,y]}};{rcases u8 with u8|u8;{rcases c3 with c3|c3;{linarith only[F0,I,L,M,V,W,a1,a7,b0,b2,b9,c1,c3,c5,d3,d4,d8,e4,f,g5,h,j5,j9,n,r,t,targetBad,x]};{rcases g4 with g4|g4;{linarith only[B,C,F0,Q,V,a1,a3,b0,b9,c0,c1,c2,c3,c4,c5,f,g4,g5,h,j5,l0,n,t,targetBad,u8,x,y]};{linarith only[B,C,F0,I,L,V,a1,a3,b0,b9,c0,c3,c5,d3,d4,g4,g5,g9,h,l0,n,t,targetBad]}}};{linarith only[B,F,F0,I,S,V,a5,b0,b9,c5,c7,d3,d4,g5,g9,h,j5,k7,n,t,targetBad,u8,v5]}}};{rcases r3 with r3|r3;{rcases c3 with c3|c3;{linarith only[B,C,F0,I,V,W,a1,a3,a5,b0,b9,c0,c3,c5,c7,d3,d4,g5,g9,h,j5,r3,t,targetBad,x]};{linarith only[B,C,F0,I,J,a1,a3,a5,b0,b9,c0,c3,c5,c7,d3,d4,g5,h,j5,l0,r3,t,targetBad]}};{rcases g1 with g1|g1;{rcases c3 with c3|c3;{linarith only[C,F0,I,M,Q,V,W,a1,a5,b0,b9,c1,c2,c3,c4,c5,d3,d4,g5,g9,h,j9,n0,q,r,r3,t,targetBad,x,y]};{linarith only[B,G,L,M,a5,b0,b9,c1,c2,c3,c5,c7,d4,f,g1,g5,j,j5,j9,l0,r,r3,t,targetBad,x]}};{linarith only[B,C,F0,V,W,a1,a3,b0,b9,c0,c4,c5,d3,d4,g1,g5,h,j5,l0,n0,t,targetBad,x]}}}};{linarith only[F0,I,J,M,S,V,W,a1,a5,b0,b2,b9,c1,c5,c7,d3,d4,d8,f,g5,g9,h,j9,k7,l0,n,r,targetBad,x]}}};{linarith only[F0,I,M,V,W,a1,a7,b0,b1,b9,c1,c4,c5,d3,d4,d8,f,g5,g9,h,j9,n,n0,r,t,targetBad]};{linarith only[C,F0,G,J,V,a1,a5,b0,c1,c2,c5,c7,d3,d4,f,gradezero,n,t,targetBad]}}};{rcases g4 with g4|g4;{rcases g9 with g9|g9;{linarith only[F0,J,L,V,a5,b5,c1,c2,c4,c5,c7,d3,d4,g3,g5,g9,gradezero,n,n0,t,targetBad]};{rcases w8 with w8|w8;{rcases k7 with k7|k7;{linarith only[F0,G,I,Q,S,V,W,a1,a5,b0,b2,c1,c2,c4,c5,d3,g9,gradezero,h,k7,n,n0,q,targetBad,x,y]};{rcases f with f|f|f;{rcases c3 with c3|c3;{linarith only[B,C,E,F0,I,V,W,a1,b0,c3,c4,c5,d3,d4,g5,g9,h,j9,n0,t,targetBad,x]};{rcases j5 with j5|j5;{rcases v5 with v5|v5;{linarith only[L,Q,W,a1,a5,c1,c2,c5,d4,f,g5,h,k7,q,v5,w8,x,y]};{rcases l0 with l0|l0;{rcases u8 with u8|u8;{linarith only[B,C,Q,a1,a3,a5,c0,c1,c2,c3,c4,c5,f,g4,h,j5,l0,q,u8,w8,x,y]};{linarith only[B,F,F0,I,S,V,a5,c5,c7,d3,d4,g5,g9,h,j5,j9,k7,n,t,targetBad,u8,v5]}};{rcases w3 with w3|w3;{rcases g1 with g1|g1;{rcases v1 with v1|v1;{rcases u8 with u8|u8;{linarith only[Q,S,W,a1,a5,b0,b2,c1,c2,c4,c5,f,g1,g5,h,j5,q,u8,v1,x,y]};{linarith only[B,F,F0,I,S,V,a5,c5,c7,d3,d4,g5,g9,h,j5,j9,k7,n,t,targetBad,u8,v5]}};{linarith only[F0,I,M,Q,V,a5,c1,c2,c3,c5,d3,d4,d8,f,g5,g9,h,j3,j9,l0,n,q,t,targetBad,v1,w3,y]}};{linarith only[B,F0,S,V,W,a1,a5,b2,c5,c7,d3,d4,g1,g5,g9,h,j5,j9,n,targetBad,v5,w8,x]}};{linarith only[S,W,a1,a5,b2,c7,d4,f,g4,g5,j5,w3,w8,x]}}}};{rcases w3 with w3|w3;{rcases r3 with r3|r3;{rcases l0 with l0|l0;{linarith only[B,F0,I,J,L,Q,a3,a5,b0,c0,c1,c2,c3,c5,d3,d4,g5,g9,h,j5,j9,l0,q,r3,t,targetBad,y]};{linarith only[B,F0,J,L,Q,S,W,a1,a5,b0,b2,c1,c2,c5,d3,d4,g5,h,j5,j9,l0,q,r3,targetBad,w3,x,y]}};{rcases g1 with g1|g1;{linarith only[B,G,L,M,W,a1,a5,b0,c1,c2,c3,c5,c7,d4,f,g1,g5,j,j3,j5,j9,r3,t,targetBad,x]};{rcases p0 with p0|p0;{linarith only[B,F0,J,L,Q,S,W,a1,a5,b0,c1,c2,c4,c5,d3,d4,g1,g5,h,j5,j9,p0,q,t,targetBad,x,y]};{linarith only[B,F,G,J,L,Q,a5,b0,c1,c2,c3,c5,d3,d4,g5,h,j,j5,j9,p0,q,t,targetBad,y]}}}};{linarith only[B,F0,I,J,L,Q,W,a1,a5,b0,c1,c2,c3,c5,d3,d4,g5,g9,h,j5,j9,q,t,targetBad,w3,x,y]}}}};{linarith only[W,a1,b1,d4,f,g4,g5,h,k7,w8,x]};{linarith only[F0,G,J,a5,b0,c1,c2,c5,c7,d3,d4,f,gradezero,t,targetBad,w8]}}};{linarith only[B,C,F0,V,W,a1,a5,b0,c1,c2,c5,c7,d3,d4,g4,g5,j9,n,t,targetBad,w8,x]}}};{linarith only[B,C,F0,I,V,W,a1,a5,c5,c7,d3,d4,g0,g4,g5,h,j9,n,t,targetBad,x]}}};{linarith only[B,C,E,F,F0,I,V,a1,b0,b9,c1,c2,c4,c5,d3,d5,g5,h,n,n0,t,targetBad,y]}}}}}};{linarith only[B,F,F0,L,M,V,a2,a5,a7,b1,b5,b9,c5,c7,d4,gradezero,h,h1,n0,r,s2,t,targetBad,x]}}}}

private theorem branch62i_2 {k l s a d o z i b yy R H T v w g e m xr yr uu zz rA rE:ℤ}
 (B:0≤ H) (C:0≤ k+2*i-m) (E:0≤ g)
 (F:0≤ a-o-yy+R-g+zz) (F0:0≤ i-b) (G:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v)
 (I:0≤ a-z) (J:0≤ 2+yy+v-g) (L:0≤ k+3*i+T)
 (M:0≤ k-2*a-4*R+4*H-2*xr) (N:0≤ 1-i-H) (P:0≤ -i∨0≤ -1+i)
 (Q:0≤ a-o+2*R-T-2*g+uu) (S:0≤ 2-rA) (V:0≤ yy+v-g+rA)
 (W:0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m) (a1:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m) (a2:0≤ -a-2*d+3*o+i)
 (a3:0≤ 2-rE) (a5:0≤ -a+o-2*R+T+2*g-uu) (a7:0≤ -4-xr+rE∨0≤ xr-rE)
 (a9:0≤ -k∨0≤ -2+k) (b0:0≤ 1-z) (b1:0≤ 1-e)
 (b2:0≤ -g∨0≤ -yy) (b5:0≤ a) (b6:0≤ -1-d∨0≤ d)
 (b8:0≤ l+o+2*yy+2*R∨0≤ 2*yy+2*R-2*T-2*g) (b9:0≤ 2+2*w) (c0:0≤ -k+2*a+4*R-4*H+2*xr)
 (c1:0≤ -xr∨0≤ -yr) (c2:0≤ l+2*a-o+4*R-2*g+2*yr) (c3:0≤ -rA∨0≤ -2+rA)
 (c4:0≤ -a+o+yy-R+g-zz) (c5:0≤ -s∨0≤ l-2*s+o) (c7:0≤ -yr+uu)
 (d2:0≤ -yr∨0≤ -2+yr) (d3:0≤ i) (d4:0≤ -xr+yr∨0≤ yr)
 (d5:0≤ 2*o+4*g-m) (d7:0≤ -d∨0≤ -1+d) (d8:0≤ -H+e)
 (e2:0≤ s) (e4:0≤ m) (e5:0≤ -2*l+4*i+3*m)
 (f:0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ -1+g∧0≤ -1-2*d+o) (f4:0≤ xr-yr∨0≤ xr) (f6:0≤ 2*a+2*i+4*R+m)
 (g0:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v) (g1:0≤ -a+z∨0≤ -2+a-z) (g3:0≤ 10*k-7*l-s+4*a+9*d-7*o-2*z+39*i-6*b+10*yy+5*v)
 (g4:0≤ -4-4*R∨0≤ 4*R) (g5:0≤ -2*d+o) (g7:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (g9:0≤ -z∨0≤ -1+z) (gradeone:0≤ 46*k-28*l-20*s+20*a+40*d-20*o-8*z+148*i+74*yy-8*R+16*H+37*v+16*w) (gradezero:0≤ 21*k-13*l-6*s+11*a+24*d-13*o-7*z+70*i+36*yy-2*R+4*H+2*T+18*v+4*w)
 (h:0≤ -l-2*a+o-4*R+2*g-2*yr) (h1:0≤ -d+o-z+i) (j:0≤ b)
 (j2:0≤ 11*k-16*s+4*a+8*d-2*z+40*i-4*b+8*yy+4*v) (j3:0≤ rE) (j5:0≤ yy-g+rA∨0≤ -4-yy+g-rA)
 (j9:0≤ -1-w∨0≤ w) (k7:0≤ 1-d∨0≤ -2+d) (l0:0≤ 4-4*yy+4*g-xr-4*rA+rE∨0≤ -8+4*yy-4*g+xr+4*rA-rE)
 (m4:0≤ -2+yy-g∨0≤ -yy+g) (n:0≤ -4+yy-g+rA∨0≤ -yy+g-rA) (n0:0≤ -4+yy-R+T-g+2*zz+rA∨0≤ -yy+R-T+g-2*zz-rA)
 (p:0≤ 1+2*d-o) (p0:0≤ -8+yy-R+T-g+2*zz+rA∨0≤ 4-yy+R-T+g-2*zz-rA) (q:0≤ -l+2*s-o)
 (r:0≤ 2*w+yr+rE) (r3:0≤ -4+R-T-xr+rE∨0≤ -R+T+xr-rE) (s2:0≤ rA)
 (t:0≤ yy) (targetBad:12*k-17*s+6*a-d+7*o-11*z+49*i-2*b+22*yy-R+2*H+2*T+11*v+2*w≤ -1) (u8:0≤ -8-R+T+2*zz∨0≤ 4+R-T-2*zz)
 (v1:0≤ -8-4*R∨0≤ 4+4*R) (v5:0≤ 4-k+2*a∨0≤ -8+k-2*a) (w3:0≤ 8-5*R+T∨0≤ -12+5*R-T)
 (w8:0≤ l-2*a-o-2*g∨0≤ -4-l+2*a+o+2*g) (x:0≤ -i+e) (y:0≤ yr-uu∨0≤ yr-zz):False:=by
 rcases c5 with c5|c5;{rcases f4 with f4|f4;{rcases w8 with w8|w8;{linarith only[B,F0,G,I,a2,a3,a5,b5,b9,c2,c5,c7,d3,d5,e4,g5,gradezero,q,r,targetBad,w8]};{rcases n with n|n;{linarith only[C,E,F0,I,J,M,S,a3,a5,b9,c2,c5,c7,d3,d5,e4,f4,h1,n,p,r,targetBad,w8]};{rcases a7 with a7|a7;{linarith only[C,I,L,M,V,a3,a7,c2,c5,d3,e4,f4,g7,h1,j,j2,n,r,t,targetBad,w8]};{linarith only[C,I,L,M,V,a7,b9,c2,c5,d3,e4,f4,g7,h1,j,j2,n,r,t,targetBad,w8]}}}};{rcases a7 with a7|a7;{linarith only[M,a3,a7,c0,f4]};{rcases b6 with b6|b6;{linarith only[C,F0,I,J,M,a2,a5,a7,b5,b6,c2,c5,c7,d5,e4,f6,p,q,r,t,targetBad]};{rcases n with n|n;{linarith only[C,E,F0,I,J,M,S,a5,a7,b5,b6,c2,c5,c7,d3,e4,f6,gradeone,h1,n,r,targetBad]};{rcases b8 with b8|b8;{rcases d2 with d2|d2;{linarith only[C,E,F0,I,L,M,V,a2,a7,b6,c2,c5,d2,d3,e4,h1,n,q,r,t,targetBad]};{linarith only[C,F0,I,J,L,M,V,a7,b8,c5,d2,d3,e4,g5,gradeone,h,h1,n,r,t,targetBad]}};{linarith only[C,F0,I,L,M,V,a2,a5,a7,b6,b8,c5,c7,d3,e4,f6,h1,n,r,t,targetBad]}}}}}};{exact branch62i_1 B C E F F0 G I J L M N P Q S V W a1 a2 a3 a5 a7 a9 b0 b1 b2 b5 b9 c0 c1 c2 c3 c4 c5 c7 d2 d3 d4 d5 d7 d8 e2 e4 e5 f f4 f6 g0 g1 g3 g4 g5 g7 g9 gradeone gradezero h h1 j j3 j5 j9 k7 l0 m4 n n0 p p0 q r r3 s2 t targetBad u8 v1 v5 w3 w8 x y}

private theorem branch62i_3 {k l s a d o z i b yy R H T v w g e m xr yr uu zz rA rB rE:ℤ}
 (B:0≤ H) (C:0≤ k+2*i-m) (E:0≤ g)
 (F:0≤ a-o-yy+R-g+zz) (F0:0≤ i-b) (G:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v)
 (I:0≤ a-z) (J:0≤ 2+yy+v-g) (L:0≤ k+3*i+T)
 (M:0≤ k-2*a-4*R+4*H-2*xr) (N:0≤ 1-i-H) (P:0≤ -i∨0≤ -1+i)
 (Q:0≤ a-o+2*R-T-2*g+uu) (S:0≤ 2-rA) (V:0≤ yy+v-g+rA)
 (W:0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m) (a1:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m) (a2:0≤ -a-2*d+3*o+i)
 (a3:0≤ 2-rE) (a5:0≤ -a+o-2*R+T+2*g-uu) (a6:0≤ 13*k-20*s+6*a+12*d-4*z+52*i-8*b+16*yy+8*v)
 (a7:0≤ -4-xr+rE∨0≤ xr-rE) (a9:0≤ -k∨0≤ -2+k) (b0:0≤ 1-z)
 (b1:0≤ 1-e) (b2:0≤ -g∨0≤ -yy) (b5:0≤ a)
 (b6:0≤ -1-d∨0≤ d) (b8:0≤ l+o+2*yy+2*R∨0≤ 2*yy+2*R-2*T-2*g) (b9:0≤ 2+2*w)
 (c0:0≤ -k+2*a+4*R-4*H+2*xr) (c1:0≤ -xr∨0≤ -yr) (c2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (c3:0≤ -rA∨0≤ -2+rA) (c4:0≤ -a+o+yy-R+g-zz) (c5:0≤ -s∨0≤ l-2*s+o)
 (c6:0≤ 2*w+rB) (c7:0≤ uu-zz∨0≤ -yr+uu) (d2:0≤ -yr∨0≤ -2+yr)
 (d3:0≤ i) (d4:0≤ -xr+yr∨0≤ yr) (d5:0≤ 2*o+4*g-m)
 (d7:0≤ -d∨0≤ -1+d) (d8:0≤ -H+e) (e1:0≤ -s∨0≤ -1+s)
 (e2:0≤ s) (e4:0≤ m) (e5:0≤ -2*l+4*i+3*m)
 (f:0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ -1+g∧0≤ -1-2*d+o) (f4:0≤ xr-yr∨0≤ xr) (f6:0≤ 2*a+2*i+4*R+m)
 (f9:0≤ 1+2*d+i) (g0:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v) (g1:0≤ -a+z∨0≤ -2+a-z)
 (g3:0≤ 10*k-7*l-s+4*a+9*d-7*o-2*z+39*i-6*b+10*yy+5*v) (g4:0≤ -4-4*R∨0≤ 4*R) (g5:0≤ -2*d+o)
 (g7:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b) (g9:0≤ -z∨0≤ -1+z) (gradeone:0≤ 46*k-28*l-20*s+20*a+40*d-20*o-8*z+148*i+74*yy-8*R+16*H+37*v+16*w)
 (gradezero:0≤ 21*k-13*l-6*s+11*a+24*d-13*o-7*z+70*i+36*yy-2*R+4*H+2*T+18*v+4*w) (h:0≤ -l-2*a+o-4*R+2*g-2*yr) (h1:0≤ -d+o-z+i)
 (h9:0≤ 2-rB) (j:0≤ b) (j2:0≤ 11*k-16*s+4*a+8*d-2*z+40*i-4*b+8*yy+4*v)
 (j3:0≤ rE) (j5:0≤ yy-g+rA∨0≤ -4-yy+g-rA) (j9:0≤ -1-w∨0≤ w)
 (k7:0≤ 1-d∨0≤ -2+d) (l0:0≤ 4-4*yy+4*g-xr-4*rA+rE∨0≤ -8+4*yy-4*g+xr+4*rA-rE) (m2:0≤ -a∨0≤ -1+a)
 (m4:0≤ -2+yy-g∨0≤ -yy+g) (n:0≤ -4+yy-g+rA∨0≤ -yy+g-rA) (n0:0≤ -4+yy-R+T-g+2*zz+rA∨0≤ -yy+R-T+g-2*zz-rA)
 (p:0≤ 1+2*d-o) (p0:0≤ -8+yy-R+T-g+2*zz+rA∨0≤ 4-yy+R-T+g-2*zz-rA) (q:0≤ -l+2*s-o)
 (r:0≤ 2*w+yr+rE) (r2:0≤ -4+R-T-xr-uu+rB∨0≤ -R+T+xr+uu-rB) (r3:0≤ -4+R-T-xr+rE∨0≤ -R+T+xr-rE)
 (s2:0≤ rA) (t:0≤ yy) (targetBad:12*k-17*s+6*a-d+7*o-11*z+49*i-2*b+22*yy-R+2*H+2*T+11*v+2*w≤ -1)
 (u8:0≤ -8-R+T+2*zz∨0≤ 4+R-T-2*zz) (v1:0≤ -8-4*R∨0≤ 4+4*R) (v5:0≤ 4-k+2*a∨0≤ -8+k-2*a)
 (w3:0≤ 8-5*R+T∨0≤ -12+5*R-T) (w8:0≤ l-2*a-o-2*g∨0≤ -4-l+2*a+o+2*g) (x:0≤ -i+e)
 (y:0≤ yr-uu∨0≤ yr-zz):False:=by
 rcases c7 with c7|c7;{rcases c5 with c5|c5;{rcases n with n|n;{linarith only[B,C,E,F,I,J,L,S,a2,a5,a6,b9,c5,c7,d3,e4,h1,j,n,targetBad]};{rcases f4 with f4|f4;{rcases d2 with d2|d2;{rcases a7 with a7|a7;{linarith only[F,F0,I,M,N,V,a2,a3,a5,a7,c2,c5,c7,d3,f4,f9,g7,h1,n,q,r,t,targetBad]};{linarith only[F0,I,L,M,V,a2,a7,c2,c5,d2,d3,d5,e4,g7,h1,n,p,q,r,t,targetBad]}};{linarith only[C,F0,I,L,M,V,a2,b9,c5,d2,d3,f4,f6,f9,g7,h1,n,t,targetBad]}};{rcases m2 with m2|m2;{rcases a7 with a7|a7;{linarith only[M,a3,a7,c0,f4]};{rcases b8 with b8|b8;{rcases d2 with d2|d2;{linarith only[C,F0,I,L,M,V,a2,a7,b8,c5,d2,d3,e4,e5,g7,m2,n,r,t,targetBad]};{linarith only[C,F0,I,J,L,M,V,b8,b9,c5,d2,d3,e4,f4,g5,gradeone,h,m2,n,t,targetBad]}};{rcases r2 with r2|r2;{linarith only[F,F0,I,L,M,N,Q,V,a2,a5,b9,c0,c5,c7,d3,f4,f9,h9,m2,n,r2,t,targetBad]};{linarith only[C,E,I,L,M,V,a2,a5,a6,b8,c5,c6,d3,e4,m2,n,r2,t,targetBad]}}}};{linarith only[B,C,F0,L,M,V,a2,b9,c5,d3,e4,f4,h1,m2,n,p,t,targetBad]}}}};{rcases n with n|n;{linarith only[B,E,F,I,J,S,W,a5,b0,b9,c5,c7,d3,e5,f6,g0,g5,h1,j,n,targetBad,x]};{rcases c1 with c1|c1;{rcases e1 with e1|e1;{linarith only[B,C,F0,I,J,L,V,a3,b9,c5,d3,e1,e4,gradeone,gradezero,h,h1,n,r,t,targetBad]};{rcases y with y|y;{linarith only[B,C,E,F,F0,L,Q,V,a5,b0,c0,c1,c5,c7,d3,e1,e4,gradeone,h,h1,n,t,targetBad,y]};{rcases d2 with d2|d2;{linarith only[B,E,F,F0,L,V,W,b0,b9,c0,c1,c5,d2,d3,e1,e4,g5,g7,gradeone,h,h1,n,t,targetBad,x,y]};{rcases f with f|f|f;{linarith only[B,F,F0,L,V,b0,b9,c0,c1,c5,e1,f,g5,g7,h,h1,n,t,targetBad,x,y]};{linarith only[B,F,F0,L,V,a2,b0,b9,c0,c1,c5,d2,e1,f,g5,g7,gradeone,h,n,t,targetBad,y]};{linarith only[B,F,F0,L,V,a2,b0,c0,c1,c5,d3,e1,f,g7,gradeone,h,n,t,targetBad,y]}}}}};{rcases y with y|y;{linarith only[E,F,F0,I,L,Q,V,a5,c1,c2,c5,c7,g3,gradeone,h,h1,n,p,t,targetBad,y]};{rcases e1 with e1|e1;{linarith only[B,C,E,F,F0,L,V,b5,b9,c1,c5,d3,e1,e4,gradezero,h,h1,n,t,targetBad,y]};{linarith only[B,E,F,F0,G,L,V,W,a3,b0,b9,c1,c5,e1,e5,g0,g3,gradeone,h,h1,j,n,p,r,t,targetBad,x,y]}}}}}};{exact branch62i_2 B C E F F0 G I J L M N P Q S V W a1 a2 a3 a5 a7 a9 b0 b1 b2 b5 b6 b8 b9 c0 c1 c2 c3 c4 c5 c7 d2 d3 d4 d5 d7 d8 e2 e4 e5 f f4 f6 g0 g1 g3 g4 g5 g7 g9 gradeone gradezero h h1 j j2 j3 j5 j9 k7 l0 m4 n n0 p p0 q r r3 s2 t targetBad u8 v1 v5 w3 w8 x y}

private theorem branch62i_4 {k l s a d o z i b yy R H T v w g e m xr yr uu zz rA rB rE:ℤ}
 (A2:0≤ 2-d∨0≤ -3+d) (B:0≤ H) (B9:0≤ 2-a+z∨0≤ -4+a-z)
 (C:0≤ k+2*i-m) (C6:0≤ 32-k-2*z∨0≤ -36+k+2*z) (C8:0≤ 28-k-2*z∨0≤ -32+k+2*z)
 (E:0≤ g) (F:0≤ a-o-yy+R-g+zz) (F0:0≤ i-b)
 (G:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v) (I:0≤ a-z) (J:0≤ 2+yy+v-g)
 (L:0≤ k+3*i+T) (M:0≤ k-2*a-4*R+4*H-2*xr) (N:0≤ 1-i-H)
 (P:0≤ -i∨0≤ -1+i) (Q:0≤ a-o+2*R-T-2*g+uu) (S:0≤ 2-rA)
 (V:0≤ yy+v-g+rA) (W:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m) (a1:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (a2:0≤ -a-2*d+3*o+i) (a3:0≤ 2-rE) (a5:0≤ -a+o-2*R+T+2*g-uu)
 (a6:0≤ 13*k-20*s+6*a+12*d-4*z+52*i-8*b+16*yy+8*v) (a7:0≤ -4-xr+rE∨0≤ xr-rE) (a8:0≤ -k+2*a∨0≤ -4+k-2*a)
 (a9:0≤ -k∨0≤ -2+k) (b0:0≤ 1-z) (b1:0≤ 1-e)
 (b2:0≤ -g∨0≤ -yy) (b5:0≤ a) (b6:0≤ -1-d∨0≤ d)
 (b8:0≤ l+o+2*yy+2*R∨0≤ 2*yy+2*R-2*T-2*g) (b9:0≤ 2+2*w) (c0:0≤ -k+2*a+4*R-4*H+2*xr)
 (c1:0≤ -xr∨0≤ -yr) (c2:0≤ l+2*a-o+4*R-2*g+2*yr) (c3:0≤ -rA∨0≤ -2+rA)
 (c4:0≤ -a+o+yy-R+g-zz) (c5:0≤ -s∨0≤ l-2*s+o) (c6:0≤ 2*w+rB)
 (c7:0≤ uu-zz∨0≤ -yr+uu) (d0:0≤ z) (d2:0≤ -yr∨0≤ -2+yr)
 (d3:0≤ i) (d4:0≤ -xr+yr∨0≤ yr) (d5:0≤ 2*o+4*g-m)
 (d7:0≤ -d∨0≤ -1+d) (d8:0≤ -H+e) (e1:0≤ -s∨0≤ -1+s)
 (e2:0≤ s) (e4:0≤ m) (e5:0≤ -2*l+4*i+3*m)
 (e8:0≤ -H∨0≤ -1+H) (f:0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ -1+g∧0≤ -1-2*d+o) (f4:0≤ xr-yr∨0≤ xr)
 (f6:0≤ 2*a+2*i+4*R+m) (f9:0≤ 1+2*d+i) (g0:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v)
 (g1:0≤ -a+z∨0≤ -2+a-z) (g3:0≤ 10*k-7*l-s+4*a+9*d-7*o-2*z+39*i-6*b+10*yy+5*v) (g4:0≤ -4-4*R∨0≤ 4*R)
 (g5:0≤ -2*d+o) (g7:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b) (g9:0≤ -z∨0≤ -1+z)
 (gradeone:0≤ 46*k-28*l-20*s+20*a+40*d-20*o-8*z+148*i+74*yy-8*R+16*H+37*v+16*w) (gradezero:0≤ 21*k-13*l-6*s+11*a+24*d-13*o-7*z+70*i+36*yy-2*R+4*H+2*T+18*v+4*w) (h:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (h1:0≤ -d+o-z+i) (h7:0≤ -yy∨0≤ -1+yy) (h9:0≤ 2-rB)
 (j:0≤ b) (j2:0≤ 11*k-16*s+4*a+8*d-2*z+40*i-4*b+8*yy+4*v) (j3:0≤ rE)
 (j5:0≤ yy-g+rA∨0≤ -4-yy+g-rA) (j9:0≤ -1-w∨0≤ w) (k7:0≤ 1-d∨0≤ -2+d)
 (l0:0≤ 4-4*yy+4*g-xr-4*rA+rE∨0≤ -8+4*yy-4*g+xr+4*rA-rE) (m2:0≤ -a∨0≤ -1+a) (m4:0≤ -2+yy-g∨0≤ -yy+g)
 (n:0≤ -4+yy-g+rA∨0≤ -yy+g-rA) (n0:0≤ -4+yy-R+T-g+2*zz+rA∨0≤ -yy+R-T+g-2*zz-rA) (n5:0≤ -v∨0≤ -1+v)
 (p:0≤ 1+2*d-o) (p0:0≤ -8+yy-R+T-g+2*zz+rA∨0≤ 4-yy+R-T+g-2*zz-rA) (q:0≤ -l+2*s-o)
 (r:0≤ 2*w+yr+rE) (r2:0≤ -4+R-T-xr-uu+rB∨0≤ -R+T+xr+uu-rB) (r3:0≤ -4+R-T-xr+rE∨0≤ -R+T+xr-rE)
 (s2:0≤ rA) (t:0≤ yy) (targetBad:12*k-17*s+6*a-d+7*o-11*z+49*i-2*b+22*yy-R+2*H+2*T+11*v+2*w≤ -1)
 (u7:0≤ 2*yy-R+T-2*g+2*zz+2*rA∨0≤ -4-2*yy+R-T+2*g-2*zz-2*rA) (u8:0≤ -8-R+T+2*zz∨0≤ 4+R-T-2*zz) (u9:0≤ 4+R-T-xr-uu+rB∨0≤ -8-R+T+xr+uu-rB)
 (v1:0≤ -8-4*R∨0≤ 4+4*R) (v5:0≤ 4-k+2*a∨0≤ -8+k-2*a) (w3:0≤ 8-5*R+T∨0≤ -12+5*R-T)
 (w8:0≤ l-2*a-o-2*g∨0≤ -4-l+2*a+o+2*g) (x:0≤ -i+e) (y:0≤ yr-uu∨0≤ yr-zz):False:=by
 rcases W with W|W;{exact branch62i_0 A2 B B9 C C6 C8 E F F0 G I J L M N P Q S V W a1 a2 a3 a5 a6 a7 a8 a9 b0 b1 b2 b5 b6 b8 b9 c0 c1 c2 c3 c4 c5 c6 c7 d0 d2 d3 d4 d5 d7 d8 e1 e2 e4 e5 e8 f f4 f6 g0 g1 g3 g5 g7 g9 gradeone gradezero h h1 h7 h9 j j2 j5 j9 m4 n n0 n5 p p0 q r r2 s2 t targetBad u7 u9 v5 w8 x y};{exact branch62i_3 B C E F F0 G I J L M N P Q S V W a1 a2 a3 a5 a6 a7 a9 b0 b1 b2 b5 b6 b8 b9 c0 c1 c2 c3 c4 c5 c6 c7 d2 d3 d4 d5 d7 d8 e1 e2 e4 e5 f f4 f6 f9 g0 g1 g3 g4 g5 g7 g9 gradeone gradezero h h1 h9 j j2 j3 j5 j9 k7 l0 m2 m4 n n0 p p0 q r r2 r3 s2 t targetBad u8 v1 v5 w3 w8 x y}

private theorem branch62i_5 {k l s a d o z i b yy R H T v w g e m xr yr uu zz rA rB:ℤ}
 (B:0≤ H) (C:0≤ k+2*i-m) (E:0≤ g)
 (F:0≤ a-o-yy+R-g+zz) (F0:0≤ i-b) (G:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v)
 (I:0≤ a-z) (J:0≤ 2+yy+v-g) (L:0≤ k+3*i+T)
 (M:0≤ k-2*a-4*R+4*H-2*xr) (N:0≤ 1-i-H) (Q:0≤ a-o+2*R-T-2*g+uu)
 (S:0≤ 2-rA) (V:0≤ yy+v-g+rA) (W:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (Xh:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g) (a2:0≤ -a-2*d+3*o+i) (a5:0≤ -a+o-2*R+T+2*g-uu)
 (a6:0≤ 13*k-20*s+6*a+12*d-4*z+52*i-8*b+16*yy+8*v) (b0:0≤ 1-z) (b1:0≤ 1-e)
 (b2:0≤ -g∨0≤ -yy) (b5:0≤ a) (b9:0≤ 2+2*w)
 (c0:0≤ -k+2*a+4*R-4*H+2*xr) (c1:0≤ -xr∨0≤ -yr) (c2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (c4:0≤ -a+o+yy-R+g-zz) (c5:0≤ -s∨0≤ l-2*s+o) (c6:0≤ 2*w+rB)
 (c7:0≤ uu-zz∨0≤ -yr+uu) (d0:0≤ z) (d2:0≤ -yr∨0≤ -2+yr)
 (d3:0≤ i) (d4:0≤ -xr+yr∨0≤ yr) (d5:0≤ 2*o+4*g-m)
 (d7:0≤ -d∨0≤ -1+d) (d8:0≤ -H+e) (e0:0≤ -zz∨0≤ -2+zz)
 (e1:0≤ -s∨0≤ -1+s) (e4:0≤ m) (e5:0≤ -2*l+4*i+3*m)
 (f:0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ -1+g∧0≤ -1-2*d+o) (f3:0≤ -4-xr-uu+rB∨0≤ xr+uu-rB) (f4:0≤ xr-yr∨0≤ xr)
 (f6:0≤ 2*a+2*i+4*R+m) (f7:0≤ -xr∨0≤ -2+xr) (f9:0≤ 1+2*d+i)
 (g0:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v) (g3:0≤ 10*k-7*l-s+4*a+9*d-7*o-2*z+39*i-6*b+10*yy+5*v) (g5:0≤ -2*d+o)
 (g7:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b) (gradeone:0≤ 46*k-28*l-20*s+20*a+40*d-20*o-8*z+148*i+74*yy-8*R+16*H+37*v+16*w) (gradezero:0≤ 21*k-13*l-6*s+11*a+24*d-13*o-7*z+70*i+36*yy-2*R+4*H+2*T+18*v+4*w)
 (h:0≤ -l-2*a+o-4*R+2*g-2*yr) (h1:0≤ -d+o-z+i) (h9:0≤ 2-rB)
 (j:0≤ b) (j2:0≤ 11*k-16*s+4*a+8*d-2*z+40*i-4*b+8*yy+4*v) (l2:0≤ -4-k+2*a∨0≤ k-2*a)
 (m4:0≤ -2+yy-g∨0≤ -yy+g) (m6:0≤ -xr-uu+rB∨0≤ -4+xr+uu-rB) (n:0≤ -4+yy-g+rA∨0≤ -yy+g-rA)
 (n0:0≤ -4+yy-R+T-g+2*zz+rA∨0≤ -yy+R-T+g-2*zz-rA) (p:0≤ 1+2*d-o) (q:0≤ -l+2*s-o)
 (r:0≤ 2*w+yr-zz+rA) (t:0≤ yy) (targetBad:12*k-17*s+6*a-d+7*o-11*z+49*i-2*b+22*yy-R+2*H+2*T+11*v+2*w≤ -1)
 (x:0≤ -i+e):False:=by
 rcases W with W|W;{rcases c5 with c5|c5;{rcases d2 with d2|d2;{rcases f4 with f4|f4;{rcases n with n|n;{linarith only[E,F,I,J,L,M,S,b5,c2,c5,d3,d5,e4,f4,h,h1,j,j2,n,r,targetBad]};{linarith only[C,F,L,M,V,a6,b0,b5,c2,c5,d3,e4,f4,h,h1,j,n,r,t,targetBad]}};{rcases n with n|n;{linarith only[E,F,F0,I,J,L,M,S,c5,d2,d3,d5,e4,f4,g7,h1,n,p,r,targetBad]};{linarith only[C,F,L,M,V,a6,b0,b5,c2,c5,d2,d3,e4,f4,h,h1,j,n,r,t,targetBad]}}};{rcases c7 with c7|c7;{rcases n with n|n;{linarith only[B,C,E,F,F0,I,J,S,W,a5,b0,b9,c5,c7,d3,e4,g7,h1,n,targetBad]};{rcases f3 with f3|f3;{rcases f4 with f4|f4;{linarith only[C,F,F0,M,N,V,a5,b9,c0,c2,c5,c7,d0,d2,d3,d5,e4,f3,f4,h,h1,h9,n,p,t,targetBad]};{linarith only[C,F,F0,M,N,V,a5,b9,c0,c5,c7,d0,d3,d5,e4,f3,f4,h1,h9,n,p,t,targetBad]}};{rcases e0 with e0|e0;{linarith only[C,F,F0,I,L,M,V,a5,c5,c6,d3,e0,f3,f6,f9,g7,h1,n,p,t,targetBad]};{rcases m6 with m6|m6;{linarith only[B,C,F0,I,J,L,Q,V,b0,b9,c0,c4,c5,d3,e0,e4,g5,h9,m6,n,t,targetBad]};{linarith only[C,I,J,L,M,V,a5,a6,b5,c5,c6,d3,e4,f6,h1,j,m6,n,t,targetBad]}}}}};{rcases m6 with m6|m6;{rcases m4 with m4|m4;{linarith only[B,C,E,I,J,a5,a6,b0,b9,c0,c5,c7,d2,d3,e4,h1,h9,j,m4,m6,targetBad]};{rcases f4 with f4|f4;{linarith only[M,c0,c2,c7,d2,f4,h,h9,m6]};{rcases n with n|n;{linarith only[S,m4,n]};{rcases e0 with e0|e0;{linarith only[B,C,F,F0,I,M,V,a5,b9,c5,c7,d2,d3,e0,e4,f4,f9,g7,h1,n,t,targetBad]};{linarith only[B,C,F0,I,L,M,Q,V,b5,b9,c0,c4,c5,d3,e0,e4,f4,g5,h9,m6,n,t,targetBad]}}}}};{rcases n with n|n;{linarith only[B,C,E,F0,I,J,S,W,a5,b9,c5,c7,d2,d3,d5,e4,h1,n,p,targetBad]};{linarith only[C,I,J,L,M,V,a5,a6,b5,c5,c6,d3,e4,f6,h1,j,m6,n,t,targetBad]}}}}};{rcases c1 with c1|c1;{rcases d2 with d2|d2;{rcases f4 with f4|f4;{rcases l2 with l2|l2;{rcases n with n|n;{linarith only[B,C,E,F,F0,J,L,M,S,b0,c2,c5,d3,e5,f4,g5,g7,h,l2,n,r,targetBad]};{rcases Xh with Xh|Xh|Xh;{linarith only[C,F,F0,L,M,N,V,Xh,b0,c2,c5,d3,e5,f4,g0,g5,h,l2,n,r,t,targetBad]};{linarith only[B,C,F,F0,L,M,V,Xh,b0,c0,c1,c2,c5,d3,e5,f4,g0,g5,h,l2,n,r,t,targetBad]};{linarith only[B,C,F,F0,L,M,V,Xh,b0,c2,c5,e5,f4,g5,g7,h,l2,n,r,t,targetBad]}}};{rcases n with n|n;{linarith only[B,E,F,G,I,J,L,S,b0,c5,d3,g5,h,h1,j,l2,n,r,targetBad]};{rcases Xh with Xh|Xh|Xh;{linarith only[C,F,I,L,M,V,Xh,a2,c2,c5,d3,e4,f4,g3,h,h1,j,n,r,t,targetBad]};{linarith only[B,F,F0,I,L,M,V,Xh,a2,c0,c1,c2,d3,f4,g7,h,l2,n,p,r,t,targetBad]};{rcases d4 with d4|d4;{linarith only[B,F,G,I,L,V,Xh,b0,c0,c5,d3,d4,g5,h,h1,j,l2,n,r,t,targetBad]};{linarith only[B,F,G,I,L,V,Xh,c0,c1,c5,d3,d4,g5,h,h1,j,l2,n,r,t,targetBad]}}}}};{rcases d4 with d4|d4;{rcases l2 with l2|l2;{rcases n with n|n;{linarith only[B,E,F,J,L,S,b0,b1,c0,c5,d4,g0,g5,h,h1,j,l2,n,r,targetBad,x]};{rcases Xh with Xh|Xh|Xh;{linarith only[B,C,F0,G,J,L,M,V,Xh,b5,b9,c0,c5,d3,d4,e4,f4,g0,g5,gradeone,h,h1,l2,n,p,t,targetBad]};{linarith only[B,C,F,F0,L,M,V,Xh,b0,c0,c1,c2,c5,d2,d3,e5,f4,g0,g5,h,l2,n,r,t,targetBad]};{linarith only[B,C,F,F0,L,M,V,Xh,b0,c2,c5,d2,e5,f4,g5,g7,h,l2,n,r,t,targetBad]}}};{rcases n with n|n;{linarith only[B,E,F,G,I,J,L,S,a2,b0,c5,d3,g5,h,j,l2,n,r,targetBad]};{rcases Xh with Xh|Xh|Xh;{linarith only[F,F0,I,L,M,V,Xh,b5,d2,d3,f4,f9,g7,h1,n,r,t,targetBad]};{linarith only[B,C,F,I,L,V,Xh,a2,c0,c1,c5,d2,e5,g0,h1,n,p,r,t,targetBad]};{linarith only[B,C,F,F0,I,L,V,W,Xh,c0,c5,d4,e5,f4,h,h1,n,p,r,t,targetBad]}}}};{rcases e1 with e1|e1;{rcases n with n|n;{linarith only[C,E,F,G,J,L,M,S,b5,c5,d0,d2,d3,e1,e4,f4,h1,j,n,r,targetBad]};{linarith only[F,F0,I,L,M,V,b5,d2,d3,e1,f4,f9,g7,h1,n,r,t,targetBad]}};{rcases n with n|n;{rcases l2 with l2|l2;{linarith only[B,E,F,F0,J,L,S,b0,b1,c0,c1,c5,d4,g5,g7,h,h1,l2,n,r,targetBad,x]};{linarith only[B,C,F,F0,I,J,L,S,W,b5,c0,c1,c5,d3,d4,e5,g5,h,l2,n,r,targetBad]}};{rcases Xh with Xh|Xh|Xh;{linarith only[Xh,e1]};{linarith only[B,C,F,F0,L,V,Xh,b0,c0,c1,c5,d2,d3,e1,e5,g5,g7,n,r,t,targetBad]};{linarith only[B,F,F0,I,L,V,W,Xh,b0,b1,c0,c1,c5,d4,e1,h,h1,n,r,t,targetBad,x]}}}}}};{rcases n with n|n;{linarith only[B,C,F0,J,L,S,W,b0,b9,c0,c1,c5,d2,d3,e4,e5,g5,h,n,targetBad]};{rcases e1 with e1|e1;{linarith only[B,C,F0,I,J,L,V,b9,c5,d2,d3,e1,e4,g5,gradezero,h,h1,n,t,targetBad]};{rcases Xh with Xh|Xh|Xh;{linarith only[Xh,e1]};{rcases d7 with d7|d7;{linarith only[B,C,F0,J,L,V,Xh,a2,b0,b9,c0,c1,c5,d2,d7,e1,e5,g7,gradeone,h,n,p,t,targetBad]};{linarith only[B,F0,L,V,Xh,b0,b9,c0,c1,d3,d7,e1,g5,g7,n,t,targetBad]}};{linarith only[B,C,E,F0,I,L,V,W,Xh,b0,b9,c0,c1,c5,d2,d3,e1,e4,g5,h,n,t,targetBad]}}}}};{rcases f4 with f4|f4;{rcases d4 with d4|d4;{rcases l2 with l2|l2;{rcases n with n|n;{linarith only[B,E,F,F0,J,L,S,b0,b1,c0,c5,d4,g5,g7,h,h1,l2,n,r,targetBad,x]};{rcases Xh with Xh|Xh|Xh;{linarith only[C,F,F0,L,M,V,Xh,b0,c5,e5,f4,g5,g7,h1,l2,n,r,t,targetBad]};{linarith only[C,E,F,F0,L,M,V,Xh,b0,c1,c2,c5,e5,f4,h1,l2,n,r,t,targetBad]};{linarith only[B,C,F,F0,L,M,V,Xh,b0,c5,e5,f4,g5,g7,h,l2,n,r,t,targetBad]}}};{rcases m4 with m4|m4;{linarith only[B,E,F,F0,I,J,L,S,b0,c0,c5,d3,d4,g0,g5,h,l2,m4,r,targetBad]};{rcases n with n|n;{linarith only[S,m4,n]};{rcases Xh with Xh|Xh|Xh;{linarith only[C,F,G,L,M,V,Xh,b5,c5,d0,d3,e4,f4,h1,j,n,r,t,targetBad]};{linarith only[C,E,F,G,L,M,V,Xh,c1,c2,c5,e5,f4,f6,h1,n,r,t,targetBad]};{linarith only[B,E,F,F0,G,I,L,V,Xh,b0,c0,c5,d3,d4,h,h1,n,r,t,targetBad]}}}}};{rcases n with n|n;{rcases Xh with Xh|Xh|Xh;{linarith only[B,C,E,F,F0,I,J,L,S,W,Xh,c5,d3,d4,e4,e5,h,h1,n,r,targetBad]};{linarith only[B,C,E,F,F0,J,L,S,W,Xh,b0,c5,d3,d4,e4,e5,h,h1,n,r,targetBad]};{linarith only[B,C,E,F,F0,I,J,L,S,W,Xh,c5,d4,e5,g5,h,h1,n,r,targetBad]}};{rcases n0 with n0|n0;{rcases Xh with Xh|Xh|Xh;{linarith only[B,C,E,G,I,J,Xh,b0,c1,c2,c4,c5,d3,e4,g5,j,n,n0,r,t,targetBad]};{linarith only[B,C,E,G,J,M,Xh,b0,c1,c2,c4,c5,d3,e5,f4,g5,j,n,n0,r,t,targetBad]};{linarith only[B,G,J,L,V,Xh,b0,c1,c5,d3,g5,h,j,n,n0,r,t,targetBad]}};{linarith only[B,C,F,G,L,V,a2,b1,b5,c5,d4,d5,e4,h,h1,j,n,n0,r,t,targetBad,x]}}}};{rcases n with n|n;{rcases d4 with d4|d4;{rcases Xh with Xh|Xh|Xh;{linarith only[C,E,F,F0,I,J,L,M,S,W,Xh,c0,c5,d3,d4,e4,e5,f4,h,h1,n,r,targetBad]};{linarith only[E,F,F0,J,L,M,N,S,Xh,a2,b0,b5,c1,c2,d3,f4,n,p,q,r,targetBad]};{linarith only[B,C,E,F,F0,J,L,M,S,W,Xh,c0,c5,d4,e5,f4,g5,h,h1,n,r,targetBad]}};{rcases Xh with Xh|Xh|Xh;{linarith only[B,E,F,I,J,L,S,Xh,c5,d3,g0,h,h1,n,r,targetBad]};{linarith only[B,E,F,I,J,L,S,W,Xh,c5,g0,h,h1,n,r,targetBad]};{linarith only[B,E,F,F0,I,J,L,S,W,Xh,c5,d4,g0,g5,h,h1,n,r,targetBad]}}};{rcases Xh with Xh|Xh|Xh;{linarith only[F,F0,I,L,M,V,Xh,b5,c1,d3,f4,f9,g7,h1,n,r,t,targetBad]};{linarith only[B,F,G,I,L,V,Xh,b1,b5,c1,c2,c5,d5,e5,g0,h1,j,n,r,t,targetBad,x]};{rcases n0 with n0|n0;{linarith only[B,G,J,L,V,Xh,b0,c1,c5,d3,g5,h,j,n,n0,r,t,targetBad]};{rcases d4 with d4|d4;{linarith only[B,F,F0,I,L,M,V,W,Xh,c0,c5,d4,f4,g0,h,h1,n,n0,p,r,t,targetBad]};{linarith only[B,F,G,L,V,W,Xh,b1,c5,d4,g5,h,h1,j,n,n0,r,t,targetBad,x]}}}}}}}};{rcases c5 with c5|c5;{rcases f4 with f4|f4;{rcases n with n|n;{linarith only[E,F,F0,I,J,L,M,S,c2,c5,d3,d5,e4,f4,g7,h,h1,n,p,r,targetBad]};{linarith only[F,F0,I,L,M,V,b5,c2,c5,d3,f4,f9,g7,h,h1,n,r,t,targetBad]}};{rcases f3 with f3|f3;{rcases c7 with c7|c7;{linarith only[E,F,F0,J,M,N,a2,a5,b9,c0,c5,c7,d3,d5,e4,f3,f4,h1,h9,p,t,targetBad]};{rcases n with n|n;{linarith only[C,E,F,G,J,M,N,S,a5,c0,c2,c5,c7,d0,d3,d5,e4,f3,f4,h1,h9,j,n,r,targetBad]};{linarith only[F,G,M,V,a2,a5,b1,b5,c0,c2,c5,c7,d0,d3,d5,d8,e4,f3,f4,h1,h9,j,n,r,t,targetBad]}}};{rcases n with n|n;{linarith only[C,E,F0,I,J,L,M,S,a5,c5,c6,d3,e4,f3,f6,g7,h1,n,p,targetBad]};{rcases e0 with e0|e0;{linarith only[C,E,F,L,M,V,a5,a6,b5,c5,c6,d0,d5,e0,e4,f3,h1,j,n,t,targetBad]};{rcases m6 with m6|m6;{linarith only[E,F0,I,L,M,N,Q,V,b5,b9,c0,c4,c5,d3,e0,f4,g5,h9,m6,n,t,targetBad]};{linarith only[C,I,J,L,M,V,a5,a6,b5,c5,c6,d3,e4,f6,h1,j,m6,n,t,targetBad]}}}}}};{rcases c1 with c1|c1;{rcases e1 with e1|e1;{rcases n with n|n;{linarith only[B,C,E,F,F0,I,J,L,S,b5,c5,d3,e1,e4,gradezero,h,h1,n,r,targetBad]};{linarith only[B,C,F,F0,I,J,L,V,c5,d3,e1,e4,g5,gradezero,h,h1,n,r,t,targetBad]}};{rcases n with n|n;{rcases Xh with Xh|Xh|Xh;{linarith only[Xh,e1]};{linarith only[B,C,E,F,F0,J,L,S,Xh,a2,b0,c0,c1,c5,d3,d5,e4,h,n,p,r,targetBad]};{rcases d4 with d4|d4;{linarith only[B,E,F,F0,G,I,J,L,S,Xh,b0,c0,c5,d4,h,h1,j,n,r,targetBad]};{linarith only[B,E,F,F0,G,I,J,L,S,Xh,b0,c0,c1,c5,d4,h,h1,j,n,r,targetBad]}}};{rcases Xh with Xh|Xh|Xh;{linarith only[Xh,e1]};{rcases f with f|f|f;{linarith only[B,F0,L,V,Xh,b0,b9,c0,c1,e1,f,g5,g7,h1,n,t,targetBad,x]};{linarith only[B,F,F0,L,V,Xh,b0,b1,c0,c1,c5,e1,f,g5,g7,h,h1,n,r,t,targetBad,x]};{linarith only[B,C,F,F0,J,L,V,Xh,b0,b9,c0,c1,c5,e1,e5,f,g5,g7,h,h1,n,r,t,targetBad]}};{rcases d4 with d4|d4;{linarith only[B,E,F,F0,G,I,L,V,Xh,b0,c0,c5,d3,d4,h,h1,n,r,t,targetBad]};{linarith only[B,E,F,F0,G,I,L,V,Xh,b0,c0,c1,c5,d3,d4,h,h1,n,r,t,targetBad]}}}}};{rcases d4 with d4|d4;{rcases Xh with Xh|Xh|Xh;{rcases n with n|n;{linarith only[B,E,F,I,J,L,S,Xh,c5,d3,g0,h,h1,n,r,targetBad]};{linarith only[B,C,F,F0,I,J,L,V,Xh,c5,d3,e4,g5,gradezero,h,h1,n,r,t,targetBad]}};{rcases n with n|n;{linarith only[B,E,F,I,J,L,S,Xh,a2,b0,b1,b9,c1,c2,c4,c5,d3,d5,e4,g0,h,h1,n,p,q,targetBad,x]};{linarith only[B,E,F,F0,I,L,V,Xh,b0,c1,c2,c5,d3,g7,gradezero,h1,n,r,t,targetBad]}};{rcases n with n|n;{linarith only[B,E,F,F0,G,I,J,L,S,Xh,b0,c0,c5,d3,d4,h,h1,n,r,targetBad]};{linarith only[B,E,F,F0,G,I,L,V,Xh,b0,c0,c5,d3,d4,h,h1,n,r,t,targetBad]}}};{rcases e0 with e0|e0;{rcases n with n|n;{linarith only[B,C,E,F,F0,J,L,S,a2,b0,b9,c5,d3,d4,d5,e0,e4,h,n,p,targetBad]};{linarith only[B,F,G,I,L,V,b1,b5,c5,d4,d5,e0,e5,g0,h,h1,j,n,r,t,targetBad,x]}};{rcases b2 with b2|b2;{rcases n with n|n;{rcases Xh with Xh|Xh|Xh;{linarith only[B,C,E,F,G,I,J,L,S,Xh,c5,d3,e4,g5,h,h1,j,n,r,targetBad]};{linarith only[B,C,E,F,G,J,L,S,Xh,a2,b0,c1,c2,c5,d3,e4,h1,j,n,r,targetBad]};{rcases f7 with f7|f7;{linarith only[B,E,F,F0,G,I,J,L,S,Xh,b0,c0,c5,d3,d4,f7,h,h1,n,r,targetBad]};{linarith only[F,G,J,L,M,S,W,b0,b1,b2,b5,c1,c5,d3,d8,e5,f7,g5,h,j,n,r,targetBad]}}};{linarith only[B,F,G,I,L,V,b0,b2,c1,c5,d3,e0,g0,g5,h,j,n,r,t,targetBad]}};{rcases n with n|n;{linarith only[E,S,b2,n]};{rcases n0 with n0|n0;{rcases Xh with Xh|Xh|Xh;{linarith only[B,C,F,F0,G,I,J,L,V,Xh,b0,b2,b5,b9,c1,c2,c4,c5,d3,e0,e4,g0,g5,h,j,n,q,r,t,targetBad]};{linarith only[B,C,F,F0,G,I,L,V,Xh,b0,b5,c1,c2,c4,c5,d3,d5,e0,e5,g0,g5,h,j,n,n0,r,t,targetBad]};{linarith only[B,G,L,S,V,Xh,b0,c1,c5,d3,g5,h,j,n,n0,r,t,targetBad]}};{linarith only[B,F,G,J,L,V,b1,c5,d4,e0,g5,h,h1,j,n,n0,r,t,targetBad,x]}}}}}}}}

private theorem tree62i {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rD rE rF:ℤ}
 (A2:0≤ 2-d∨0≤ -3+d) (B:0≤ H) (B9:0≤ 2-a+z∨0≤ -4+a-z)
 (C:0≤ k+2*i-m) (C6:0≤ 32-k-2*z∨0≤ -36+k+2*z) (C8:0≤ 28-k-2*z∨0≤ -32+k+2*z)
 (E:0≤ g) (F:0≤ a-o-yy+R-g+zz) (F0:0≤ i-b)
 (G:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v) (I:0≤ a-z) (J:0≤ 2+yy+v-g)
 (L:0≤ k+3*i+T) (M:0≤ k-2*a-4*R+4*H-2*xr) (N:0≤ 1-i-H)
 (P:0≤ -i∨0≤ -1+i) (Q:0≤ a-o+2*R-T-2*g+uu) (S:0≤ 2-rA)
 (V:0≤ yy+v-g+rA) (W:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m) (Xh:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (a1:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m) (a2:0≤ -a-2*d+3*o+i) (a3:0≤ 2-rE)
 (a5:0≤ -a+o-2*R+T+2*g-uu) (a6:0≤ 13*k-20*s+6*a+12*d-4*z+52*i-8*b+16*yy+8*v) (a7:0≤ -4-xr+rE∨0≤ xr-rE)
 (a8:0≤ -k+2*a∨0≤ -4+k-2*a) (a9:0≤ -k∨0≤ -2+k) (b0:0≤ 1-z)
 (b1:0≤ 1-e) (b2:0≤ -g∨0≤ -yy) (b5:0≤ a)
 (b6:0≤ -1-d∨0≤ d) (b8:0≤ l+o+2*yy+2*R∨0≤ 2*yy+2*R-2*T-2*g) (b9:0≤ 2+2*w)
 (c0:0≤ -k+2*a+4*R-4*H+2*xr) (c1:0≤ -xr∨0≤ -yr) (c2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (c3:0≤ -rA∨0≤ -2+rA) (c4:0≤ -a+o+yy-R+g-zz) (c5:0≤ -s∨0≤ l-2*s+o)
 (c6:0≤ 2*w+rB) (c7:0≤ uu-zz∨0≤ -yr+uu) (d0:0≤ z)
 (d2:0≤ -yr∨0≤ -2+yr) (d3:0≤ i) (d4:0≤ -xr+yr∨0≤ yr)
 (d5:0≤ 2*o+4*g-m) (d7:0≤ -d∨0≤ -1+d) (d8:0≤ -H+e)
 (e0:0≤ -zz∨0≤ -2+zz) (e1:0≤ -s∨0≤ -1+s) (e2:0≤ s)
 (e4:0≤ m) (e5:0≤ -2*l+4*i+3*m) (e8:0≤ -H∨0≤ -1+H)
 (f:0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ -1+g∧0≤ -1-2*d+o) (f3:0≤ -4-xr-uu+rB∨0≤ xr+uu-rB) (f4:0≤ xr-yr∨0≤ xr)
 (f6:0≤ 2*a+2*i+4*R+m) (f7:0≤ -xr∨0≤ -2+xr) (f9:0≤ 1+2*d+i)
 (g0:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v) (g1:0≤ -a+z∨0≤ -2+a-z) (g3:0≤ 10*k-7*l-s+4*a+9*d-7*o-2*z+39*i-6*b+10*yy+5*v)
 (g4:0≤ -4-4*R∨0≤ 4*R) (g5:0≤ -2*d+o) (g7:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (g9:0≤ -z∨0≤ -1+z) (gradeone:0≤ 46*k-28*l-20*s+20*a+40*d-20*o-8*z+148*i+74*yy-8*R+16*H+37*v+16*w) (gradezero:0≤ 21*k-13*l-6*s+11*a+24*d-13*o-7*z+70*i+36*yy-2*R+4*H+2*T+18*v+4*w)
 (h:0≤ -l-2*a+o-4*R+2*g-2*yr) (h1:0≤ -d+o-z+i) (h7:0≤ -yy∨0≤ -1+yy)
 (h9:0≤ 2-rB) (j:0≤ b) (j2:0≤ 11*k-16*s+4*a+8*d-2*z+40*i-4*b+8*yy+4*v)
 (j3:0≤ rE) (j5:0≤ yy-g+rA∨0≤ -4-yy+g-rA) (j9:0≤ -1-w∨0≤ w)
 (k7:0≤ 1-d∨0≤ -2+d) (l0:0≤ 4-4*yy+4*g-xr-4*rA+rE∨0≤ -8+4*yy-4*g+xr+4*rA-rE) (l2:0≤ -4-k+2*a∨0≤ k-2*a)
 (m2:0≤ -a∨0≤ -1+a) (m4:0≤ -2+yy-g∨0≤ -yy+g) (m6:0≤ -xr-uu+rB∨0≤ -4+xr+uu-rB)
 (n:0≤ -4+yy-g+rA∨0≤ -yy+g-rA) (n0:0≤ -4+yy-R+T-g+2*zz+rA∨0≤ -yy+R-T+g-2*zz-rA) (n5:0≤ -v∨0≤ -1+v)
 (p:0≤ 1+2*d-o) (p0:0≤ -8+yy-R+T-g+2*zz+rA∨0≤ 4-yy+R-T+g-2*zz-rA) (q:0≤ -l+2*s-o)
 (r:0≤ 2*w+yr+rE∨0≤ 2*w+yr-zz+rA) (r2:0≤ -4+R-T-xr-uu+rB∨0≤ -R+T+xr+uu-rB) (r3:0≤ -4+R-T-xr+rE∨0≤ -R+T+xr-rE)
 (s2:0≤ rA) (t:0≤ yy) (u7:0≤ 2*yy-R+T-2*g+2*zz+2*rA∨0≤ -4-2*yy+R-T+2*g-2*zz-2*rA)
 (u8:0≤ -8-R+T+2*zz∨0≤ 4+R-T-2*zz) (u9:0≤ 4+R-T-xr-uu+rB∨0≤ -8-R+T+xr+uu-rB) (v1:0≤ -8-4*R∨0≤ 4+4*R)
 (v5:0≤ 4-k+2*a∨0≤ -8+k-2*a) (w3:0≤ 8-5*R+T∨0≤ -12+5*R-T) (w8:0≤ l-2*a-o-2*g∨0≤ -4-l+2*a+o+2*g)
 (x:0≤ -i+e) (y:0≤ yr-uu∨0≤ yr-zz):0≤ 12*k-17*s+6*a-d+7*o-11*z+49*i-2*b+22*yy-R+2*H+2*T+11*v+2*w:=by
 by_contra! bad
 have targetBad:12*k-17*s+6*a-d+7*o-11*z+49*i-2*b+22*yy-R+2*H+2*T+11*v+2*w≤ -1:=by clear * - bad;omega
 rcases r with r|r;{exact branch62i_4 A2 B B9 C C6 C8 E F F0 G I J L M N P Q S V W a1 a2 a3 a5 a6 a7 a8 a9 b0 b1 b2 b5 b6 b8 b9 c0 c1 c2 c3 c4 c5 c6 c7 d0 d2 d3 d4 d5 d7 d8 e1 e2 e4 e5 e8 f f4 f6 f9 g0 g1 g3 g4 g5 g7 g9 gradeone gradezero h h1 h7 h9 j j2 j3 j5 j9 k7 l0 m2 m4 n n0 n5 p p0 q r r2 r3 s2 t targetBad u7 u8 u9 v1 v5 w3 w8 x y};{exact branch62i_5 B C E F F0 G I J L M N Q S V W Xh a2 a5 a6 b0 b1 b2 b5 b9 c0 c1 c2 c4 c5 c6 c7 d0 d2 d3 d4 d5 d7 d8 e0 e1 e4 e5 f f3 f4 f6 f7 f9 g0 g3 g5 g7 gradeone gradezero h h1 h9 j j2 l2 m4 m6 n n0 p q r t targetBad x}
section
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w:ℤ}
theorem row62i (r:Cell .ha o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .ha k l s a d o i b yy P R H T v):
 0≤ 12*k-17*s+6*a-d+7*o-11*(a%2)+49*i-2*b+22*yy-R+2*H+2*T+11*v+2*w:=by
 have oldgrade:=row_i r pr
 have newgrade:=charge61 r pr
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
 simp only[Tag.route,score,bonus43,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 have pe:=old₂ (by simp[Tag.route])
 simp only[Tag.route,extra53] at pe
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,⟨ng,nh,ni,nj,nk⟩,nl⟩:=he
 subst zd
 refine tree62i (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%4)) (rB:=((xr+uu)%4)) (rD:=((R-T+xr+uu)%4)) (rE:=((xr)%4)) (rF:=((yr)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
 ·simp only[grade61] at newgrade;linarith only[newgrade]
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


private theorem tree62j {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA rB rC:ℤ}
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
 simp only[Tag.route,score,bonus43,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 have pe:=old₂ (by simp[Tag.route])
 simp only[Tag.route,extra53] at pe
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,ng,⟨nh,ni⟩⟩:=he
 subst zd
 refine tree62j (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%4)) (rB:=((xr)%4)) (rC:=((yr)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - pc;omega
 ·clear * - ;omega
 ·clear * - r15 r18;omega
 ·clear * - previous;omega
 ·simp only[grade] at oldgrade;linarith only[oldgrade]
 ·clear * - r3;omega
 ·clear * - r5;omega
 ·clear * - r45;omega
end


private theorem tree62c {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz rA rB rC rD:ℤ}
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
 rcases n with n|n|n;{linarith only[F,I,a0,c6,d6,extra2,h,n,targetBad]};{rcases a5 with a5|a5|a5;{rcases new38 with new38|new38;{linarith only[F,I,c6,extra2,g9,h,n,new38,targetBad]};{rcases new31 with new31|new31|new31;{linarith only[F,d6,extra2,f0,h0,n,new31,new38,targetBad]};{linarith only[F,I,extra2,f0,g9,h0,n,new31,new38,targetBad]};{linarith only[F,I,a5,d6,extra2,extra22,f0,g9,h0,n,new31,new38,targetBad]}}};{rcases new31 with new31|new31|new31;{linarith only[F,c6,f0,h0,n,new31,targetBad,v]};{rcases new38 with new38|new38;{linarith only[F,I,c6,extra2,g9,h,n,new38,targetBad]};{linarith only[F,I,extra2,g9,h,n,new31,new38,targetBad]}};{linarith only[F,I,a5,c6,extra2,extra22,f0,g9,n,new31,targetBad]}};{rcases new38 with new38|new38;{linarith only[F,I,c6,extra2,g9,h,n,new38,targetBad]};{linarith only[a5,extra2,extra22,f0,h0,n,new38,r,targetBad]}}};{rcases new31 with new31|new31|new31;{linarith only[F,a0,c6,d6,extra2,h,new31,targetBad]};{rcases e3 with e3|e3;{linarith only[F,a0,c6,e3,extra2,h,new31,targetBad]};{rcases new38 with new38|new38;{rcases a5 with a5|a5|a5;{rcases p with p|p;{linarith only[I,S,a0,a5,c5,c6,e3,extra2,extra22,h,new38,p,targetBad]};{linarith only[a0,a5,a9,c5,c6,e3,extra2,extra22,h,n,new38,p,r,targetBad]}};{rcases new32 with new32|new32|new32;{linarith only[I,a0,a5,c6,e3,extra22,h,new32,new38,r,targetBad]};{rcases p with p|p;{linarith only[I,S,a0,a5,c5,c6,e3,extra2,extra22,h,new32,new38,p,targetBad]};{linarith only[I,a0,a5,a9,c5,c6,e3,extra2,extra22,h,n,new32,new38,p,targetBad]}};{linarith only[I,a0,a5,c6,extra2,extra22,g9,h,new32,new38,targetBad]}};{rcases p with p|p;{rcases new32 with new32|new32|new32;{linarith only[I,S,a0,a5,c5,c6,e3,extra22,h,new32,new38,p,r,targetBad]};{linarith only[I,S,a0,a5,c5,c6,e3,extra2,extra22,h,new32,new38,p,targetBad]};{linarith only[I,S,a0,a5,c5,c6,e3,extra2,extra22,h,new32,new38,p,targetBad]}};{rcases new32 with new32|new32|new32;{linarith only[F,a0,c6,e3,h,new31,new32,targetBad]};{linarith only[a0,a5,a9,c5,c6,e3,extra2,extra22,h,n,new32,new38,p,targetBad]};{linarith only[F,a0,a5,a9,c5,c6,e3,extra2,extra22,h,n,new32,p,targetBad]}}}};{linarith only[F,I,a0,extra2,g9,h,new31,new38,targetBad]}}};{rcases f2 with f2|f2;{linarith only[I,f2,g9,new31]};{rcases new32 with new32|new32|new32;{linarith only[F,c6,d7,extra2,new32,targetBad]};{rcases a5 with a5|a5|a5;{linarith only[F,a0,a5,c6,d6,extra2,extra22,f2,h,targetBad]};{linarith only[I,a5,c6,d7,extra2,extra22,f2,new31,new32,targetBad]};{linarith only[F,a0,a5,c6,extra2,extra22,f2,h,new31,new32,targetBad]}};{rcases a5 with a5|a5|a5;{linarith only[F,a0,a5,c6,extra2,extra22,f2,h,h0,new32,targetBad]};{linarith only[I,a0,a5,c6,d6,extra2,extra22,g9,h,new32,targetBad]};{linarith only[F,a0,a5,c6,extra2,extra22,f2,h,new32,targetBad]}}}}}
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
 refine tree62c (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%2)) (rB:=((xr+uu)%2)) (rC:=((xr)%2)) (rD:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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

private theorem branch62q_0 {k l s a d o z i b R H T w g e m π₀ yr y g₁ zd P rB:ℤ}
 (A:0≤ -a+2*o+i+y) (A7:0≤ -2-l-d+o+P∨0≤ l+d-o-P) (B:0≤ -e∨0≤ -g₁∧0≤ 2*d-o∨0≤ -1+g₁∧0≤ -1-2*d+o)
 (D:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁) (E5:0≤ i-b) (F:0≤ -i+e)
 (I:0≤ 1-y) (J:0≤ -k∨0≤ -2+k) (K:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (L:0≤ i) (L5:0≤ -s∨0≤ -1+s) (M:0≤ 1+w)
 (P9:0≤ 1-g∨0≤ -2+g) (Q9:0≤ -4-k+2*d-2*z+2*P+2*rB∨0≤ k-2*d+2*z-2*P-2*rB) (S:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (W:0≤ 1-rB) (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P) (a0:0≤ z)
 (a1:0≤ zd) (a5:0≤ g₁) (a8:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (a9:0≤ 2*o+4*g-m) (b0:0≤ i+R-g+P) (b2:0≤ a)
 (b8:0≤ 1+4*T+π₀) (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁) (c0:0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (c1:0≤ 2*a+2*i+4*R+m) (c2:0≤ 1-e) (c3:0≤ 1-i-H)
 (c7:0≤ -1-d∨0≤ d) (c8:0≤ g) (d3:0≤ 1+4*R-e+π₀)
 (d4:0≤ -H+e) (d6:0≤ -i∨0≤ -1+i) (d9:0≤ a-z)
 (e2:0≤ m) (e5:0≤ rB) (e7:0≤ 1+2*d-o)
 (f7:0≤ d-P∨0≤ -2-d+P) (gradezero:0≤ 7*k-3*l-6*s-d+2*o+24*i-2*R+2*H+2*w+3*P) (h:0≤ k+2*i-m)
 (h3:0≤ 1-z) (j9:0≤ 2*d-o∨0≤ -1-2*d+o) (k2:0≤ -e∨0≤ -1+e)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr) (p:0≤ -2*d+o) (p0:0≤ -R-g₁∨0≤ -1+R+g₁)
 (q:0≤ -d+P) (q2:0≤ -m∨0≤ -1+m) (r:0≤ k+3*i+T)
 (t:0≤ -2*l+4*i+3*m) (targetBad:12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w≤ -1) (v:0≤ w+yr+rB)
 (w6:0≤ -d+2*g₁-P∨0≤ -2+d-2*g₁+P) (x:0≤ d+P):False:=by
 rcases a8 with a8|a8;{rcases c7 with c7|c7;{rcases B with B|B|B;{linarith only[A,B,F,I,b2,c7,e7]};{linarith only[A,B,F,I,b2,c2,c7]};{rcases c with c|c|c;{linarith only[A,E5,I,W,Xh,a8,b0,b2,b8,c,c7,d9,e2,e7,h,n,t,targetBad,v]};{linarith only[A,E5,F,I,M,Xh,a1,a8,b2,b8,c,c7,d3,e2,e7,h,q,targetBad]};{linarith only[A,B,E5,I,W,Xh,a8,b0,b8,c,c7,d9,e2,h,n,t,targetBad,v]}}};{rcases f7 with f7|f7;{rcases B with B|B|B;{rcases L5 with L5|L5;{linarith only[B,E5,L,L5,W,Xh,b0,b2,c7,d4,d9,e2,gradezero,h,n,p,q,r,targetBad,v]};{rcases c with c|c|c;{linarith only[L5,c]};{linarith only[B,E5,F,L5,M,a1,a8,b0,c,c8,d3,e2,f7,h,h3,r,t,targetBad]};{rcases J with J|J;{linarith only[B,F,J,L5,a5,c,r]};{linarith only[E5,J,L,W,Xh,a5,a8,b0,b8,c,h,h3,n,p,r,t,targetBad,v]}}}};{rcases c with c|c|c;{rcases Q9 with Q9|Q9;{linarith only[B,E5,L,Q9,W,a0,b0,b2,c,e2,h,n,r,t,targetBad,v]};{linarith only[B,E5,L,Q9,b0,c,c7,d9,e2,h,n,p,q,r,t,targetBad,v]}};{rcases Q9 with Q9|Q9;{linarith only[B,E5,M,Q9,W,a0,a1,a8,b0,c,c3,c8,d3,d4,e2,f7,gradezero,h,r,t,targetBad]};{rcases L5 with L5|L5;{linarith only[B,E5,L,L5,Q9,b0,c7,d9,e2,h,n,p,q,r,t,targetBad,v]};{linarith only[B,E5,F,L5,Q9,a1,a8,b0,b8,c,c2,c8,d9,e5,f7,h,h3,n,t,targetBad,v]}}};{rcases Q9 with Q9|Q9;{rcases L5 with L5|L5;{linarith only[B,E5,L,L5,Q9,W,a0,b0,b2,e2,h,n,r,t,targetBad,v]};{linarith only[B,E5,L5,Q9,W,a0,a5,a8,b0,b8,c,c3,gradezero,h,n,r,t,targetBad,v]}};{rcases J with J|J;{rcases d6 with d6|d6;{linarith only[B,E5,J,Q9,a5,b0,c,c7,d6,d9,h,n,p,q,r,t,targetBad,v]};{linarith only[B,E5,Xh,a5,a8,b8,c,c3,c7,d6,d9,gradezero,h,h3,p,q,r,targetBad]}};{linarith only[E5,J,L,W,Xh,a5,a8,b0,b8,c,h,h3,n,p,r,t,targetBad,v]}}}};{rcases c with c|c|c;{linarith only[B,E5,L,W,Xh,b0,b2,c,d9,e2,h,n,r,t,targetBad,v]};{rcases L5 with L5|L5;{linarith only[B,E5,L,L5,W,Xh,b0,b2,d9,e2,h,n,r,t,targetBad,v]};{linarith only[B,E5,F,L5,M,Xh,a1,a8,b0,c,c8,d3,e2,f7,h,h3,r,t,targetBad]}};{linarith only[B,E5,L,W,Xh,a8,b0,b8,c,c7,e2,h,h3,n,q,t,targetBad,v]}}};{rcases c with c|c|c;{linarith only[E5,L,W,Xh,b0,b2,c,c7,d9,e2,f7,h,n,r,t,targetBad,v]};{linarith only[A,E5,F,I,L,M,a1,a8,c,c7,d3,e2,e7,f7,h,h3,r,t,targetBad]};{linarith only[E5,W,a5,a8,b0,b2,b8,c,c3,c7,d9,e7,f7,gradezero,h,n,r,t,targetBad,v]}}}};{rcases K with K|K;{rcases c7 with c7|c7;{rcases B with B|B|B;{linarith only[A,B,F,I,b2,c7,e7]};{linarith only[A,B,F,I,b2,c2,c7]};{rcases c with c|c|c;{linarith only[B,E5,K,L,W,Xh,b0,b2,c,d9,e2,h,n,r,targetBad,v]};{linarith only[A,E5,F,I,K,W,Xh,a1,a8,b0,b2,b8,c,c1,c7,d9,e2,e7,h,n,targetBad,v]};{linarith only[A,B,E5,F,I,K,a8,b2,b8,c,c3,c7,d9,e7,gradezero,h,targetBad,x]}}};{rcases k2 with k2|k2;{rcases c with c|c|c;{linarith only[E5,L,W,Xh,b0,b2,c,c7,d4,d9,e2,gradezero,h,k2,n,q,r,targetBad,v]};{rcases j9 with j9|j9;{linarith only[E5,K,a1,a8,b0,c,c7,c8,d3,d4,d9,e2,gradezero,h,j9,k2,p,r,targetBad]};{linarith only[E5,F,L,M,Xh,a1,a8,b0,c,c7,c8,d3,h,j9,r,targetBad]}};{rcases A7 with A7|A7;{linarith only[A7,E5,K,L,W,Xh,a5,b0,b2,c,d9,e7,n,r,targetBad,v]};{linarith only[A7,E5,F,K,a5,c,c7,d4,d9,gradezero,k2,q,r,targetBad]}}};{rcases B with B|B|B;{linarith only[B,k2]};{rcases c with c|c|c;{rcases Q9 with Q9|Q9;{linarith only[B,E5,K,L,Q9,W,a0,b0,b2,c,e2,h,n,r,targetBad,v]};{linarith only[B,E5,K,L,Q9,b0,c,c7,d9,e2,h,n,p,q,r,targetBad,v]}};{linarith only[B,E5,K,M,a1,a8,c,c7,d3,d9,e2,h,k2,p,q,r,targetBad]};{rcases Q9 with Q9|Q9;{linarith only[B,E5,K,Q9,W,a0,a5,b0,b2,c,c3,e2,gradezero,h,n,r,targetBad,v]};{linarith only[B,E5,K,Q9,a5,b0,c,c7,d9,n,p,q,r,targetBad,v]}}};{rcases c with c|c|c;{linarith only[B,E5,K,L,W,Xh,b0,b2,c,d9,e2,h,n,r,targetBad,v]};{linarith only[B,E5,K,M,a1,a8,c,c7,d3,d9,e2,e7,h,k2,q,r,targetBad]};{linarith only[B,E5,F,K,L,W,Xh,b0,b2,c,c2,c7,d9,e2,e7,h,n,q,r,targetBad,v]}}}}};{rcases q2 with q2|q2;{rcases j9 with j9|j9;{rcases L5 with L5|L5;{rcases Q9 with Q9|Q9;{linarith only[E5,K,L,L5,M,Q9,W,a0,a9,b2,e2,h,n,r,targetBad,v]};{linarith only[E5,K,L,L5,Q9,a9,b0,d9,e2,h,j9,n,r,targetBad,v,x]}};{rcases c with c|c|c;{linarith only[L5,c]};{linarith only[F,L5,a1,a8,c,c2,d3,q2]};{linarith only[E5,F,K,L5,a5,a8,a9,b8,c,c3,d9,gradezero,h,j9,q2,targetBad,x]}}};{rcases c with c|c|c;{linarith only[E5,K,L,W,Xh,a9,b0,b2,c,d9,e2,h,j9,n,q2,r,targetBad,v]};{linarith only[E5,F,L,M,Xh,a1,a8,c,d3,h,j9,q2,r,targetBad,x]};{linarith only[E5,F,K,M,W,Xh,a5,a8,b2,b8,c,c2,d9,j9,n,q2,r,targetBad,v,x]}}};{rcases D with D|D;{rcases c7 with c7|c7;{linarith only[D,a9,c7,e2,e7]};{rcases c with c|c|c;{linarith only[E5,K,L,M,W,a8,b2,b8,c,c2,c7,c8,d4,d9,gradezero,h,n,q,q2,targetBad,v]};{rcases j9 with j9|j9;{linarith only[D,E5,F,K,L,W,a1,a8,a9,b0,c,c1,c8,d3,h,h3,j9,n,q2,r,targetBad,v]};{linarith only[E5,F,K,L,W,a1,a8,b0,c,c1,c7,c8,d3,h,h3,j9,n,q2,r,targetBad,v]}};{rcases S with S|S;{rcases w6 with w6|w6;{linarith only[D,E5,F,K,M,S,W,b2,c,c2,d9,e7,h,n,q,q2,r,targetBad,v,w6]};{linarith only[D,E5,F,K,S,W,a5,b2,c,c0,d9,h,n,q,r,targetBad,v,w6]}};{rcases d6 with d6|d6;{rcases w6 with w6|w6;{rcases Q9 with Q9|Q9;{linarith only[E5,K,M,Q9,S,W,a0,a9,b2,c,d6,h,r,targetBad,w6]};{rcases j9 with j9|j9;{linarith only[E5,K,Q9,S,a9,b0,b2,c,d6,d9,j9,n,r,targetBad,v,w6]};{linarith only[D,E5,F,L,Q9,S,Xh,a8,b0,b8,c,c0,d9,h3,j9,n,q,r,targetBad,v]}}};{linarith only[D,E5,F,K,L,M,S,b2,c,c0,d9,h,p,q,r,targetBad,w6]}};{linarith only[D,E5,F,K,M,S,Xh,a8,b2,b8,c,c0,c3,d6,d9,gradezero,q,r,targetBad]}}}}};{rcases c with c|c|c;{linarith only[E5,K,L,M,W,a9,b2,c,d9,h,n,q2,r,targetBad,v,x]};{rcases J with J|J;{linarith only[E5,F,J,K,M,Xh,a1,a8,a9,b0,c,c1,d3,h,h3,q2,r,targetBad]};{linarith only[A,E5,I,J,K,L,M,a1,a9,b0,c,c1,c8,e7,h,h3,r,targetBad]}};{rcases j9 with j9|j9;{rcases B with B|B|B;{rcases S with S|S;{linarith only[B,D,E5,K,L,S,c,d4,gradezero,h3,j9,q,q2,r,targetBad]};{rcases w6 with w6|w6;{linarith only[B,E5,F,K,S,a9,b0,b2,c,d4,d9,gradezero,j9,r,targetBad,w6]};{rcases p0 with p0|p0;{linarith only[B,E5,F,K,S,b0,c,c0,d4,d9,gradezero,j9,p0,r,targetBad,w6]};{rcases Q9 with Q9|Q9;{linarith only[B,E5,F,K,Q9,S,W,b2,c,c0,d4,gradezero,h,j9,r,targetBad]};{linarith only[E5,F,K,L,Q9,S,a0,b0,c,c0,d9,j9,n,p0,r,targetBad,v]}}}}};{rcases S with S|S;{rcases d6 with d6|d6;{rcases J with J|J;{linarith only[J,d6,h,q2]};{rcases P9 with P9|P9;{rcases p0 with p0|p0;{linarith only[E5,J,K,S,W,a5,b0,b2,c,d6,d9,j9,n,p0,r,targetBad,v]};{linarith only[D,E5,J,K,L,P9,S,W,a8,b8,c,c2,d9,j9,n,p0,q,r,targetBad,v]}};{linarith only[B,D,E5,J,K,L,P9,S,W,b0,c,c2,h3,n,q,r,targetBad,v]}}};{linarith only[D,E5,K,S,a5,c,c2,c3,d6,d9,gradezero,h3,j9,q,r,targetBad,x]}};{rcases Q9 with Q9|Q9;{rcases d6 with d6|d6;{linarith only[B,E5,K,M,Q9,S,W,a0,b2,c,c0,d4,d6,gradezero,h,q2,r,targetBad]};{linarith only[E5,F,K,Q9,S,W,b2,c,c0,c3,d6,gradezero,h,j9,r,targetBad]}};{rcases d6 with d6|d6;{rcases J with J|J;{linarith only[J,d6,h,q2]};{linarith only[B,D,E5,F,J,K,L,Q9,S,a8,b0,b8,c,c0,d9,n,p,q,r,targetBad,v]}};{linarith only[B,D,E5,F,K,Q9,S,b0,c,c0,d6,d9,n,p,q,q2,r,targetBad,v]}}}};{linarith only[B,j9]}};{rcases B with B|B|B;{rcases S with S|S;{rcases J with J|J;{linarith only[B,F,J,h,q2]};{linarith only[B,D,E5,J,K,L,S,W,a5,b0,c,d9,e7,n,q,q2,r,targetBad,v]}};{rcases Q9 with Q9|Q9;{linarith only[B,E5,F,K,M,Q9,S,W,Xh,a0,b2,c,c0,h,j9,r,targetBad]};{rcases w6 with w6|w6;{rcases p0 with p0|p0;{linarith only[B,E5,F,Q9,S,Xh,a8,b0,b8,c,c0,d9,j9,n,p0,r,targetBad,v,w6]};{linarith only[B,E5,F,K,M,S,b0,b2,c,d9,e7,h,p0,r,targetBad,w6]}};{linarith only[E5,F,K,L,Q9,S,b0,b2,c,c0,d9,j9,n,r,targetBad,v,w6]}}}};{linarith only[B,j9]};{rcases p0 with p0|p0;{rcases S with S|S;{linarith only[B,E5,F,K,S,W,b0,b2,c,c2,d9,e7,h,n,p0,q2,r,targetBad,v]};{rcases Q9 with Q9|Q9;{linarith only[E5,F,K,M,Q9,S,W,Xh,a0,a8,b2,b8,c,c0,h,j9,p0,r,targetBad]};{rcases w6 with w6|w6;{rcases d6 with d6|d6;{linarith only[E5,F,Q9,S,Xh,a8,b0,b8,c,c0,d6,d9,j9,n,p0,r,targetBad,v,w6]};{linarith only[E5,F,K,Q9,S,Xh,a8,b0,b8,c,c0,d6,d9,j9,n,p0,r,targetBad,v]}};{linarith only[E5,F,K,L,M,Q9,S,a0,a9,b0,c,c0,e7,h,h3,j9,n,p0,r,targetBad,v,w6]}}}};{rcases S with S|S;{linarith only[B,D,E5,K,S,W,b0,b2,c,c2,d9,e7,h,n,p0,q,r,targetBad,v,x]};{rcases w6 with w6|w6;{linarith only[E5,F,K,M,S,b0,b2,c,c2,d9,e7,h,p0,r,targetBad,w6]};{rcases Q9 with Q9|Q9;{linarith only[E5,F,K,M,Q9,S,W,a0,a8,b2,b8,c,c0,h,j9,p0,r,targetBad]};{linarith only[E5,F,K,L,Q9,S,b0,b2,c,c0,d9,j9,n,r,targetBad,v,w6]}}}}}}}}}}}

private theorem branch62q_1 {k l s a d o z i b yy R H T w g e m π₀ yr uu zz y g₁ zd P rA rB:ℤ}
 (A:0≤ -a+2*o+i+y) (A7:0≤ -2-l-d+o+P∨0≤ l+d-o-P) (B:0≤ -e∨0≤ -g₁∧0≤ 2*d-o∨0≤ -1+g₁∧0≤ -1-2*d+o)
 (C:0≤ yr-uu∨0≤ yr-zz) (D:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁) (E:0≤ a-o-yy+R-g+zz)
 (E5:0≤ i-b) (F:0≤ -i+e) (G:0≤ yy)
 (I:0≤ 1-y) (J:0≤ -k∨0≤ -2+k) (K:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (L:0≤ i) (L5:0≤ -s∨0≤ -1+s) (M:0≤ 1+w)
 (P7:0≤ -k-2*d-R-T∨0≤ -2+k+2*d+R+T) (P9:0≤ 1-g∨0≤ -2+g) (Q9:0≤ -4-k+2*d-2*z+2*P+2*rB∨0≤ k-2*d+2*z-2*P-2*rB)
 (S:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m) (W:0≤ 1-rB) (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (a0:0≤ z) (a1:0≤ zd) (a5:0≤ g₁)
 (a8:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀) (a9:0≤ 2*o+4*g-m) (b0:0≤ i+R-g+P)
 (b2:0≤ a) (b3:0≤ a-o+2*R-T-2*g+uu) (b8:0≤ 1+4*T+π₀)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁) (c0:0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁) (c1:0≤ 2*a+2*i+4*R+m)
 (c2:0≤ 1-e) (c3:0≤ 1-i-H) (c6:0≤ w+rA)
 (c7:0≤ -1-d∨0≤ d) (c8:0≤ g) (d2:0≤ 1-rA)
 (d3:0≤ 1+4*R-e+π₀) (d4:0≤ -H+e) (d6:0≤ -i∨0≤ -1+i)
 (d9:0≤ a-z) (e2:0≤ m) (e5:0≤ rB)
 (e7:0≤ 1+2*d-o) (f5:0≤ -d∨0≤ -1+d) (f7:0≤ d-P∨0≤ -2-d+P)
 (gradezero:0≤ 7*k-3*l-6*s-d+2*o+24*i-2*R+2*H+2*w+3*P) (h:0≤ k+2*i-m) (h3:0≤ 1-z)
 (j9:0≤ 2*d-o∨0≤ -1-2*d+o) (k2:0≤ -e∨0≤ -1+e) (k4:0≤ rA)
 (l8:0≤ -4-k-2*o-2*R+2*rA∨0≤ k+2*o+2*R-2*rA) (n:0≤ -l-2*a+o-4*R+2*g-2*yr) (p:0≤ -2*d+o)
 (p0:0≤ -R-g₁∨0≤ -1+R+g₁) (q:0≤ -d+P) (q2:0≤ -m∨0≤ -1+m)
 (r:0≤ k+3*i+T) (t:0≤ -2*l+4*i+3*m) (targetBad:12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w≤ -1)
 (v:0≤ w+yr+rB) (w6:0≤ -d+2*g₁-P∨0≤ -2+d-2*g₁+P) (x:0≤ d+P):False:=by
 rcases c0 with c0|c0;{rcases c7 with c7|c7;{rcases c with c|c|c;{linarith only[A,E5,I,W,Xh,b0,b2,c,c7,d9,e2,e7,h,n,r,t,targetBad,v]};{linarith only[A,E5,I,W,Xh,a1,b0,c,c1,c7,d9,e2,e7,h,n,r,t,targetBad,v]};{rcases S with S|S;{rcases K with K|K;{linarith only[A,E5,F,I,K,W,Xh,a5,b2,c,c0,c2,c7,d9,n,r,targetBad,v,x]};{rcases D with D|D;{linarith only[D,a9,c7,e2,e7]};{linarith only[A,D,E5,I,K,S,W,Xh,b0,c,c0,c2,c7,d9,e7,h,n,r,t,targetBad,v,x]}}};{linarith only[A,E5,F,I,S,W,Xh,b0,b2,c,c0,c2,c7,d9,e7,n,r,t,targetBad,v]}}};{rcases K with K|K;{rcases f5 with f5|f5;{rcases C with C|C;{rcases l8 with l8|l8;{rcases d6 with d6|d6;{linarith only[A,I,c1,d2,d6,e2,h,l8]};{rcases c with c|c|c;{linarith only[E5,Xh,c,c3,c7,d6,d9,e2,e7,gradezero,h,q,r,targetBad]};{rcases a8 with a8|a8;{linarith only[C,E5,F,M,a1,a8,b0,b3,c,c3,c7,c8,d3,d6,e2,gradezero,h,h3,n,q,r,targetBad]};{linarith only[C,E5,F,M,a1,a8,a9,b0,b3,c,c3,c7,c8,d3,d6,d9,gradezero,h,n,r,targetBad]}};{linarith only[C,E5,K,a5,b3,c,c0,c3,c7,c8,d2,d6,d9,gradezero,h3,l8,n,q,r,targetBad]}}};{rcases j9 with j9|j9;{rcases c with c|c|c;{rcases P7 with P7|P7;{linarith only[C,E5,P7,W,a9,b2,b3,c,c6,c7,d9,e2,f5,h,j9,l8,n,q,r,targetBad,v]};{linarith only[C,E5,K,L,P7,W,b2,b3,c,c7,d9,e2,h,n,q,r,targetBad,v]}};{linarith only[C,E5,L,a1,a9,b0,b3,c,c6,c7,d9,e2,f5,h,j9,k4,l8,n,r,targetBad]};{rcases P7 with P7|P7;{rcases d6 with d6|d6;{linarith only[E5,K,P7,a5,c,c6,c7,d6,d9,f5,j9,l8,q,r,targetBad]};{linarith only[E5,K,a5,c,c3,c7,d6,d9,f5,gradezero,j9,q,r,targetBad]}};{linarith only[C,E5,K,L,P7,W,a5,b2,b3,c,c0,c3,c7,d9,gradezero,n,q,r,targetBad,v]}}};{rcases c with c|c|c;{linarith only[C,E5,L,W,Xh,b0,b2,b3,c,c7,c8,d9,e2,h,j9,n,r,targetBad,v]};{linarith only[C,E5,L,a1,b0,b3,c,c1,c6,c7,c8,e2,h,h3,j9,l8,n,r,targetBad]};{linarith only[E5,K,W,Xh,a5,c,c0,c7,d9,j9,n,q,r,targetBad,v]}}}};{rcases a8 with a8|a8;{rcases f7 with f7|f7;{rcases c with c|c|c;{rcases l8 with l8|l8;{linarith only[C,E,E5,G,M,a9,b0,c,c7,d2,d9,e2,f7,h,l8,n,p,r,targetBad]};{linarith only[C,E,E5,G,L,a8,b0,b8,c,c6,c7,c8,d9,e2,h,h3,l8,n,p,targetBad]}};{rcases d6 with d6|d6;{rcases l8 with l8|l8;{linarith only[b0,c7,c8,d2,d6,e2,f7,h,l8,p]};{linarith only[C,E,E5,G,L,a1,a9,b0,c,c6,c8,d9,e2,f5,f7,h,l8,n,r,targetBad]}};{linarith only[C,E,E5,G,M,a1,b0,c,c3,c8,d6,d9,e2,f5,f7,gradezero,h,n,r,targetBad]}};{rcases l8 with l8|l8;{rcases d6 with d6|d6;{linarith only[b0,c7,c8,d2,d6,e2,f7,h,l8,p]};{linarith only[C,E,E5,G,a5,b0,c,c0,c3,c7,c8,d6,gradezero,h3,n,r,targetBad]}};{linarith only[C,E,E5,G,L,a5,b0,c,c6,c7,c8,d9,l8,n,p,r,targetBad]}}};{rcases c with c|c|c;{linarith only[C,E,E5,G,K,L,M,c,c7,d9,e2,f7,h,n,p,r,targetBad]};{linarith only[A,E5,F,I,K,L,M,a1,a8,c,c7,d3,e2,e7,f7,h,h3,r,targetBad]};{linarith only[C,E,E5,G,K,M,a5,c,c7,d9,e2,f7,h,n,p,r,targetBad]}}};{rcases L5 with L5|L5;{rcases l8 with l8|l8;{linarith only[E5,K,L,L5,M,c7,d2,d9,e2,h,l8,p,q,r,targetBad]};{linarith only[C,E,E5,G,K,L,L5,c6,c7,d9,e2,h,l8,n,q,r,targetBad]}};{rcases c with c|c|c;{linarith only[L5,c]};{linarith only[C,E,E5,F,G,K,L5,M,a1,a8,a9,b0,b2,c,c7,c8,d3,d9,h,h3,n,p,r,targetBad]};{rcases d6 with d6|d6;{linarith only[C,E,E5,F,G,K,L5,W,a5,a8,a9,b0,b2,b8,c,c0,c7,d6,d9,n,r,targetBad,v]};{linarith only[C,E,E5,G,K,L5,M,a5,b0,c,c3,c7,c8,d6,d9,gradezero,n,r,targetBad]}}}}}};{rcases L5 with L5|L5;{linarith only[E5,K,L,L5,W,b0,b2,d9,e2,e7,f5,h,n,q,r,targetBad,v]};{rcases a8 with a8|a8;{rcases c with c|c|c;{linarith only[L5,c]};{linarith only[E5,F,K,L,M,a1,a8,b0,c,c8,d3,e2,f5,h,h3,r,targetBad]};{linarith only[E5,K,L5,W,a5,a8,b0,b8,c,c3,d9,e7,f5,gradezero,h,n,q,r,targetBad,v]}};{rcases c with c|c|c;{linarith only[L5,c]};{linarith only[E5,F,K,L,L5,M,a1,a8,c,c1,d3,f5,h,h3,q,r,targetBad]};{linarith only[E5,F,K,L5,W,a5,c,c0,c2,d9,f5,n,p,q,r,targetBad,v]}}}}};{rcases c with c|c|c;{rcases l8 with l8|l8;{linarith only[E5,K,W,b0,b2,c,c1,c2,c7,c8,d2,d4,d9,e2,gradezero,h,h3,l8,n,p,q,r,targetBad,v]};{rcases P7 with P7|P7;{linarith only[E5,K,P7,W,b2,c,c6,c7,c8,d9,e2,h,l8,n,p,q,r,targetBad,v]};{linarith only[E5,K,L,P7,W,b0,b2,c,c7,c8,d9,e2,h,n,p,q,targetBad,v]}}};{rcases l8 with l8|l8;{rcases d6 with d6|d6;{linarith only[A,I,c1,d2,d6,e2,h,l8]};{rcases a8 with a8|a8;{linarith only[E5,F,K,M,a1,a8,b0,c,c1,c3,c7,c8,d3,d6,e2,gradezero,h,h3,r,targetBad]};{linarith only[E5,F,K,a1,a8,b0,c,c1,c3,c7,c8,d3,d6,d9,e7,gradezero,h,h3,r,targetBad]}}};{linarith only[E5,K,L,a1,b0,c,c6,c7,c8,d9,e2,h,k4,l8,r,targetBad]}};{rcases P7 with P7|P7;{rcases S with S|S;{rcases B with B|B|B;{rcases j9 with j9|j9;{linarith only[B,E5,F,K,P7,S,a5,b0,c,c7,d4,d9,gradezero,j9,q,r,targetBad]};{linarith only[B,E5,F,K,P7,S,W,Xh,a5,b0,c,c0,c7,h3,j9,n,q,r,targetBad,v]}};{rcases D with D|D;{rcases d6 with d6|d6;{rcases l8 with l8|l8;{linarith only[A,I,c1,d2,d6,e2,h,l8]};{linarith only[B,D,E5,K,P7,S,a5,c,c6,c7,d6,d9,l8,q,r,targetBad]}};{linarith only[B,D,E5,K,S,a5,c,c3,c7,d6,d9,gradezero,q,r,targetBad]}};{rcases d6 with d6|d6;{rcases l8 with l8|l8;{linarith only[A,I,c1,d2,d6,e2,h,l8]};{linarith only[B,E5,K,P7,S,W,Xh,a5,b0,c,c0,c6,c7,d6,d9,h3,l8,n,q,r,targetBad,v]}};{linarith only[B,D,E5,K,S,a5,c,c2,c3,c7,d6,d9,gradezero,h3,p,q,r,targetBad]}}};{linarith only[B,E5,F,K,P7,S,W,b0,b2,c,c2,c7,d9,e7,h,n,q,r,targetBad,v]}};{rcases d6 with d6|d6;{rcases j9 with j9|j9;{rcases B with B|B|B;{linarith only[B,E5,K,L,S,a9,b0,c,c0,d4,d9,gradezero,h3,j9,r,targetBad]};{rcases l8 with l8|l8;{linarith only[A,I,c1,d2,d6,e2,h,l8]};{linarith only[B,E5,K,L,S,b0,c,c0,c6,c8,d9,l8,p,r,targetBad]}};{linarith only[B,j9]}};{linarith only[E5,K,M,S,Xh,a9,b0,b2,c,c0,d6,d9,j9,r,targetBad]}};{linarith only[E5,K,M,S,Xh,a9,b0,c,c0,c3,d6,d9,gradezero,h3,r,targetBad]}}};{rcases d6 with d6|d6;{rcases S with S|S;{rcases D with D|D;{linarith only[D,E5,K,L,P7,S,W,Xh,a5,b2,c,d9,e7,h,n,q,r,targetBad,v]};{linarith only[D,E5,K,L,P7,S,W,a5,c,c2,d9,h,n,q,r,targetBad,v]}};{rcases B with B|B|B;{rcases j9 with j9|j9;{linarith only[B,E5,K,L,S,a9,b0,c,c0,d4,d9,gradezero,h3,j9,r,targetBad]};{linarith only[E5,K,S,W,Xh,a9,b0,b2,c,c0,d6,d9,j9,n,r,targetBad,v]}};{linarith only[B,E5,K,L,P7,S,W,c,c0,c8,d9,h,h3,n,p,q,r,targetBad,v]};{linarith only[B,E5,K,S,W,Xh,a9,b0,b2,c,c0,d6,d9,n,r,targetBad,v]}}};{rcases S with S|S;{rcases D with D|D;{linarith only[D,E5,K,L,P7,S,W,Xh,a5,b2,c,d9,e7,h,n,q,r,targetBad,v]};{linarith only[D,E5,K,P7,S,W,a5,c,c2,d6,d9,h,n,q,r,targetBad,v]}};{linarith only[E5,K,S,W,Xh,a9,b0,c,c0,c3,d6,d9,gradezero,h3,n,r,targetBad,v]}}}}}}};{exact branch62q_0 A A7 B D E5 F I J K L L5 M P9 Q9 S W Xh a0 a1 a5 a8 a9 b0 b2 b8 c c0 c1 c2 c3 c7 c8 d3 d4 d6 d9 e2 e5 e7 f7 gradezero h h3 j9 k2 n p p0 q q2 r t targetBad v w6 x}

private theorem branch62q_2 {k l s a d o z i b R H T w g e m π₀ yr y g₁ zd P rA rB:ℤ}
 (A:0≤ -a+2*o+i+y) (D:0≤ -g) (E5:0≤ i-b)
 (F:0≤ -i+e) (I:0≤ 1-y) (J:0≤ -k∨0≤ -2+k)
 (K:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m) (L:0≤ i) (L5:0≤ -s∨0≤ -1+s)
 (M:0≤ 1+w) (Q9:0≤ -4-k+2*d-2*z+2*P+2*rB∨0≤ k-2*d+2*z-2*P-2*rB) (S:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (W:0≤ 1-rB) (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P) (a0:0≤ z)
 (a1:0≤ zd) (a4:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g) (a5:0≤ g₁)
 (a8:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀) (a9:0≤ 2*o+4*g-m) (b0:0≤ 2+2*a-2*o+2*i+4*R-m-2*y+4*P)
 (b2:0≤ a) (b8:0≤ 1+4*T+π₀) (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (c1:0≤ 2*a+2*i+4*R+m) (c2:0≤ 1-e) (c3:0≤ 1-i-H)
 (c6:0≤ w+rA) (c8:0≤ g) (d2:0≤ 1-rA)
 (d3:0≤ 1+4*R-e+π₀) (d4:0≤ -H+e) (d6:0≤ -i∨0≤ -1+i)
 (d9:0≤ a-z) (e2:0≤ m) (e7:0≤ 1+2*d-o)
 (f5:0≤ -d∨0≤ -1+d) (f7:0≤ d-P) (g4:0≤ -a+z∨0≤ -2+a-z)
 (gradezero:0≤ 7*k-3*l-6*s-d+2*o+24*i-2*R+2*H+2*w+3*P) (h:0≤ k+2*i-m) (h3:0≤ 1-z)
 (h9:0≤ y) (k0:0≤ -2-k∨0≤ k) (k4:0≤ rA)
 (l8:0≤ -4-k-2*o-2*R+2*rA∨0≤ k+2*o+2*R-2*rA) (n:0≤ -l-2*a+o-4*R+2*g-2*yr) (p:0≤ -2*d+o)
 (p1:0≤ -o∨0≤ -1+o) (p9:0≤ -R∨0≤ -1+R) (q:0≤ -d+P)
 (q2:0≤ -m∨0≤ -1+m) (r:0≤ k+3*i+T) (t:0≤ -2*l+4*i+3*m)
 (targetBad:12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w≤ -1) (u:0≤ -e∨0≤ -g∧0≤ -y∨0≤ -1+g∧0≤ -1+y) (v:0≤ w+yr+rB)
 (x:0≤ d+P):False:=by
 rcases a4 with a4|a4;{rcases L5 with L5|L5;{rcases p1 with p1|p1;{rcases p9 with p9|p9;{rcases l8 with l8|l8;{linarith only[A,D,E5,L5,M,a9,b0,d2,d9,e2,f7,h,l8,r,t,targetBad,x]};{linarith only[E5,L,L5,c6,d9,e2,h,l8,p1,p9,r,t,targetBad,x]}};{linarith only[D,E5,L,L5,W,b2,d9,e2,h,n,p1,p9,r,t,targetBad,v,x]}};{linarith only[D,E5,L,L5,M,W,Xh,b2,e2,h,h3,n,p1,q,r,t,targetBad,v]}};{rcases u with u|u|u;{rcases c with c|c|c;{linarith only[L5,c]};{rcases a8 with a8|a8;{rcases J with J|J;{linarith only[F,J,L5,a1,a4,a8,c,d3,d4,h,u]};{linarith only[A,D,E5,F,J,L,W,a1,a8,b0,c,d3,e7,f7,h,h3,h9,n,r,t,targetBad,v]}};{rcases J with J|J;{linarith only[F,J,L5,a1,a8,c,d3,h,u]};{linarith only[A,E5,F,J,L,a1,a8,b0,c,d3,d4,e7,f7,gradezero,h,h3,h9,r,t,targetBad,u]}}};{rcases S with S|S;{rcases K with K|K;{rcases J with J|J;{linarith only[F,J,L5,a5,c,r,u]};{linarith only[D,E5,J,K,L,M,W,a5,b2,c,d9,e7,n,q,r,targetBad,v,x]}};{rcases q2 with q2|q2;{linarith only[E5,F,K,L5,M,a4,a5,b2,c,c8,d4,d9,f7,gradezero,q2,r,targetBad,u,x]};{rcases J with J|J;{linarith only[F,J,h,q2,u]};{linarith only[D,E5,J,K,L,M,S,W,a5,b2,c,d9,e7,n,q,q2,r,targetBad,v]}}}};{rcases J with J|J;{linarith only[F,J,L5,a5,c,r,u]};{rcases K with K|K;{linarith only[D,E5,J,K,L,M,W,a5,b2,c,d9,e7,n,q,r,targetBad,v,x]};{rcases q2 with q2|q2;{linarith only[D,E5,J,K,L,M,S,a5,a9,b2,c,c8,d9,e2,q2,r,targetBad,x]};{rcases f5 with f5|f5;{linarith only[D,S,b0,f5,f7,h9,q2]};{linarith only[D,E5,F,K,S,W,a5,b0,b2,c,d9,f5,f7,h,h9,n,p,r,targetBad,u,v]}}}}}}};{rcases a8 with a8|a8;{rcases c with c|c|c;{linarith only[L5,c]};{rcases f5 with f5|f5;{rcases d6 with d6|d6;{linarith only[A,F,L5,a1,a8,b0,c,d3,d6,e7,f5,f7,u]};{linarith only[D,E5,F,M,Xh,a1,a4,a8,a9,c,c3,d3,d6,e2,e7,gradezero,h,h3,q,r,targetBad]}};{linarith only[D,E5,F,L,L5,W,a1,a4,a8,c,d3,d4,e7,f5,h,h3,n,q,r,t,targetBad,v]}};{rcases J with J|J;{rcases d6 with d6|d6;{linarith only[J,L5,a5,c,d6,r]};{rcases k0 with k0|k0;{linarith only[E5,F,M,Xh,a4,a5,a8,b8,c,c2,c3,d9,gradezero,h,k0,r,targetBad,x]};{linarith only[A,D,E5,W,Xh,a5,a8,b0,b8,c,d6,e7,h,h3,h9,k0,n,q,t,targetBad,v]}}};{linarith only[A,D,E5,J,L,W,Xh,a5,a8,b0,b8,c,e7,h,h3,h9,n,q,t,targetBad,v]}}};{rcases S with S|S;{rcases c with c|c|c;{linarith only[L5,c]};{rcases K with K|K;{linarith only[A,E5,F,K,L5,M,a1,a8,b0,b2,c,d3,f7,h,h3,h9,r,targetBad,x]};{linarith only[D,E5,F,K,L,L5,M,S,Xh,a1,a8,b0,c,d3,h,h3,h9,q,r,targetBad]}};{rcases q2 with q2|q2;{linarith only[E5,F,L5,M,Xh,a4,a5,a8,b2,b8,c,c3,d9,gradezero,q2,r,targetBad,x]};{rcases f5 with f5|f5;{linarith only[D,S,e7,f5,q2]};{rcases K with K|K;{linarith only[D,E5,F,K,W,Xh,a5,a9,b0,b2,c,c2,d9,f5,h9,n,q,q2,r,targetBad,v]};{linarith only[D,E5,F,K,S,W,a5,b0,b2,c,c2,d9,f5,h,h9,n,q,r,targetBad,v]}}}}};{rcases c with c|c|c;{linarith only[L5,c]};{rcases q2 with q2|q2;{linarith only[F,L5,a1,a8,c,c2,d3,q2]};{linarith only[A,E5,L5,S,W,Xh,a1,b0,c,c8,h,h3,n,q,q2,r,t,targetBad,u,v]}};{rcases K with K|K;{rcases q2 with q2|q2;{linarith only[E5,F,K,L5,S,a4,a5,a8,b8,c,c3,c8,d9,f7,gradezero,q2,r,targetBad,x]};{linarith only[D,E5,F,K,M,S,a5,b0,b2,c,c2,d9,e7,f7,h,h9,q2,r,targetBad]}};{rcases f5 with f5|f5;{rcases q2 with q2|q2;{linarith only[E5,F,K,L5,S,a4,a5,a8,b8,c,c3,c8,d9,f7,gradezero,q2,r,targetBad,x]};{linarith only[D,S,b0,f5,f7,h9,q2]}};{linarith only[D,E5,K,M,S,a5,b0,b2,c,c3,d9,f5,f7,gradezero,h,h9,p,r,targetBad]}}}}}};{linarith only[D,u]}}};{rcases a8 with a8|a8;{rcases L5 with L5|L5;{rcases Q9 with Q9|Q9;{linarith only[D,E5,L,L5,M,Q9,W,Xh,a0,b2,c1,d9,e2,f7,h,n,p,q,r,t,targetBad,v]};{linarith only[D,E5,L,L5,Q9,Xh,a8,d3,d4,d9,e2,gradezero,h,h3,n,q,r,t,targetBad,v,x]}};{rcases c with c|c|c;{linarith only[L5,c]};{rcases d6 with d6|d6;{rcases f5 with f5|f5;{linarith only[A,E5,I,L5,W,a1,a4,a8,b0,c,c8,d3,d4,d6,e7,f5,f7,h3,n,r,t,targetBad,v]};{linarith only[D,E5,F,L,W,a1,a4,a8,c,d3,d4,e7,f5,h,h3,n,q,r,t,targetBad,v]}};{linarith only[A,E5,F,I,Xh,a1,a4,a8,c,c3,c8,d3,d6,e7,gradezero,h,h3,r,targetBad]}};{rcases f5 with f5|f5;{rcases p1 with p1|p1;{linarith only[D,E5,L5,a5,a8,a9,b8,c,c3,d9,f7,gradezero,h3,p1,r,t,targetBad,x]};{linarith only[D,E5,W,Xh,a4,a5,a8,b0,b2,b8,c,c3,d9,f5,f7,h,h9,n,p1,r,targetBad,v]}};{linarith only[D,E5,L,M,W,a5,a8,a9,b8,c,e7,f5,h,h3,n,q,r,t,targetBad,v]}}}};{rcases S with S|S;{rcases K with K|K;{rcases g4 with g4|g4;{rcases Q9 with Q9|Q9;{rcases c with c|c|c;{linarith only[D,E5,K,L,M,Q9,W,b2,c,e2,e7,g4,h,n,q,r,targetBad,v]};{linarith only[E5,F,K,M,Q9,W,a1,a8,b2,c,d3,e2,g4,h,r,targetBad]};{rcases f5 with f5|f5;{linarith only[E5,K,Q9,W,a4,a5,b2,c,c3,c8,e2,f5,f7,g4,gradezero,h,r,targetBad]};{linarith only[D,E5,F,K,W,a5,b0,b2,c,c2,d9,e2,f5,h,h9,n,q,r,targetBad,v]}}};{rcases c with c|c|c;{linarith only[D,E5,L,Q9,Xh,a4,a8,a9,c,d3,d4,d9,e2,e7,h,n,q,r,targetBad,v]};{rcases L5 with L5|L5;{linarith only[D,E5,F,L,L5,Q9,Xh,a8,a9,d3,d9,e2,h,n,q,r,targetBad,v,x]};{linarith only[D,E5,F,L5,Q9,S,Xh,a1,a8,c,c1,d3,g4,h,h3,n,q,r,targetBad,v,x]}};{rcases L5 with L5|L5;{linarith only[D,E5,K,L,L5,Q9,Xh,a4,a5,a8,c,d3,d4,d9,h,n,q,r,targetBad,v,x]};{linarith only[D,E5,F,K,L5,M,Q9,S,Xh,a5,a8,b8,c,d3,d9,n,q,r,targetBad,v]}}}};{rcases c with c|c|c;{linarith only[D,E5,F,K,L,W,a0,a8,c,d3,e2,e7,g4,h,n,q,r,targetBad,v,x]};{linarith only[D,E5,F,K,L,W,a0,a1,a8,b0,c,d3,e7,g4,h,h9,n,q,r,targetBad,v,x]};{linarith only[D,E5,F,K,W,a0,a5,a8,b0,c,c2,d3,e7,g4,h,h9,n,q,r,targetBad,v,x]}}};{rcases q2 with q2|q2;{rcases g4 with g4|g4;{rcases d6 with d6|d6;{rcases l8 with l8|l8;{linarith only[D,F,a8,a9,d2,d3,d6,e2,h,l8,q2]};{rcases Q9 with Q9|Q9;{rcases c with c|c|c;{linarith only[E5,K,L,M,Q9,W,b2,c,c8,e2,f7,g4,h,n,p,r,targetBad,v]};{linarith only[E5,K,M,Q9,W,a1,b0,b2,c,c8,d6,e2,f7,g4,h,h9,p,r,targetBad]};{linarith only[E5,K,M,Q9,W,a5,b2,c,c8,d6,f7,g4,h,n,p,q2,r,targetBad,v]}};{rcases c with c|c|c;{linarith only[D,E5,L,Q9,Xh,a4,a8,a9,c,d3,d4,d9,e2,e7,h,n,q,r,targetBad,v]};{linarith only[E5,K,L,a1,a4,a8,c,c6,c8,d3,d4,d9,h,k4,l8,q2,r,targetBad,x]};{linarith only[D,E5,F,K,L,Q9,a5,a8,a9,c,c8,d3,d9,e2,n,q2,r,targetBad,v,x]}}}};{rcases c with c|c|c;{linarith only[E5,Xh,c,c3,d6,d9,e2,e7,gradezero,h,r,targetBad,x]};{linarith only[E5,F,Xh,a1,a8,c,c3,d3,d6,d9,e7,gradezero,h,q2,r,targetBad,x]};{linarith only[D,E5,F,K,Xh,a4,a5,a8,a9,b8,c,c3,c8,d6,d9,e2,e7,f7,gradezero,h,q2,r,targetBad,x]}}};{rcases c with c|c|c;{linarith only[A,E5,F,I,K,L,W,a0,a8,c,c8,d3,e2,g4,h,n,r,targetBad,v,x]};{linarith only[A,E5,F,I,K,L,W,a0,a1,a8,c,c8,d3,g4,h,n,q2,r,targetBad,v,x]};{linarith only[A,E5,F,I,K,W,a0,a5,a8,c,c2,c8,d3,g4,h,n,q2,r,targetBad,v,x]}}};{rcases f5 with f5|f5;{linarith only[D,S,e7,f5,q2]};{rcases c with c|c|c;{linarith only[E5,K,L,M,W,b2,c,c8,d9,f5,h,n,p,q,q2,r,targetBad,v]};{linarith only[A,E5,K,L,M,a1,b0,c,c8,f5,f7,h,h3,h9,p,q2,r,targetBad]};{linarith only[D,E5,F,K,L,M,S,W,a5,a8,b2,b8,c,d9,e7,f5,h,n,q,targetBad,v]}}}}};{rcases c with c|c|c;{rcases l8 with l8|l8;{linarith only[A,D,E5,F,I,M,S,a8,a9,c,c3,c8,d2,d3,d9,e2,e7,f7,gradezero,h,h3,l8,q,r,t,targetBad,x]};{linarith only[D,E5,L,S,W,Xh,b2,c,c6,d9,e2,h,l8,n,q,r,t,targetBad,v]}};{rcases l8 with l8|l8;{rcases L5 with L5|L5;{linarith only[A,D,E5,F,I,L5,M,S,a8,a9,c3,c8,d2,d3,e2,f7,gradezero,h,h3,l8,r,t,targetBad,x]};{rcases q2 with q2|q2;{linarith only[F,L5,a1,a8,c,c2,d3,q2]};{linarith only[A,D,E5,F,S,a1,a8,b0,c,c3,d2,d3,f7,gradezero,h,h3,h9,l8,q2,r,t,targetBad]}}};{rcases K with K|K;{linarith only[E5,K,L,Xh,a1,a4,a8,c,c6,c8,d3,d4,d9,gradezero,h,k4,l8,q,r,targetBad]};{linarith only[A,E5,F,I,K,L,S,Xh,a1,a8,c,c6,c8,d3,h,h3,k4,l8,q,r,targetBad]}}};{rcases L5 with L5|L5;{rcases l8 with l8|l8;{linarith only[A,D,E5,F,I,L5,S,W,a8,a9,c3,c8,d2,d3,d9,e2,e7,f7,gradezero,h,h3,l8,n,q,r,t,targetBad,v,x]};{linarith only[D,E5,L,L5,S,W,Xh,b2,c6,d9,e2,h,l8,n,q,r,t,targetBad,v]}};{rcases f5 with f5|f5;{rcases q2 with q2|q2;{linarith only[E5,F,L5,a4,a5,a8,b8,c,c3,c8,d9,f7,gradezero,q2,r,t,targetBad,x]};{linarith only[D,S,b0,f5,f7,h9,q2]}};{rcases K with K|K;{linarith only[E5,F,K,S,W,a5,b2,c,c2,d9,f5,h,n,q,r,targetBad,v]};{linarith only[D,E5,K,M,S,a5,b0,b2,c,c3,d9,f5,f7,gradezero,h,h9,p,r,targetBad]}}}}}}}

private theorem branch62q_3 {k l s a d o z i b R H T w g e m π₀ yr y g₁ zd P rA rB:ℤ}
 (A:0≤ -a+2*o+i+y) (D:0≤ -g) (E5:0≤ i-b)
 (F:0≤ -i+e) (I:0≤ 1-y) (J:0≤ -k∨0≤ -2+k)
 (K:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m) (L:0≤ i) (L5:0≤ -s∨0≤ -1+s)
 (M:0≤ 1+w) (Q9:0≤ -4-k+2*d-2*z+2*P+2*rB∨0≤ k-2*d+2*z-2*P-2*rB) (S:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (W:0≤ 1-rB) (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P) (a0:0≤ z)
 (a1:0≤ zd) (a4:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g) (a5:0≤ g₁)
 (a8:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀) (a9:0≤ 2*o+4*g-m) (b0:0≤ 2+2*a-2*o+2*i+4*R-m-2*y+4*P)
 (b2:0≤ a) (b8:0≤ 1+4*T+π₀) (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (c0:0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁) (c1:0≤ 2*a+2*i+4*R+m) (c2:0≤ 1-e)
 (c3:0≤ 1-i-H) (c6:0≤ w+rA) (c7:0≤ -1-d∨0≤ d)
 (c8:0≤ g) (d2:0≤ 1-rA) (d3:0≤ 1+4*R-e+π₀)
 (d4:0≤ -H+e) (d6:0≤ -i∨0≤ -1+i) (d9:0≤ a-z)
 (e2:0≤ m) (e7:0≤ 1+2*d-o) (f5:0≤ -d∨0≤ -1+d)
 (f7:0≤ d-P∨0≤ -2-d+P) (g4:0≤ -a+z∨0≤ -2+a-z) (gradezero:0≤ 7*k-3*l-6*s-d+2*o+24*i-2*R+2*H+2*w+3*P)
 (h:0≤ k+2*i-m) (h3:0≤ 1-z) (h9:0≤ y)
 (k0:0≤ -2-k∨0≤ k) (k4:0≤ rA) (l8:0≤ -4-k-2*o-2*R+2*rA∨0≤ k+2*o+2*R-2*rA)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr) (p:0≤ -2*d+o) (p1:0≤ -o∨0≤ -1+o)
 (p9:0≤ -R∨0≤ -1+R) (q:0≤ -d+P) (q2:0≤ -m∨0≤ -1+m)
 (r:0≤ k+3*i+T) (t:0≤ -2*l+4*i+3*m) (targetBad:12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w≤ -1)
 (u:0≤ -e∨0≤ -g∧0≤ -y∨0≤ -1+g∧0≤ -1+y) (v:0≤ w+yr+rB) (x:0≤ d+P):False:=by
 rcases f7 with f7|f7;{exact branch62q_2 A D E5 F I J K L L5 M Q9 S W Xh a0 a1 a4 a5 a8 a9 b0 b2 b8 c c1 c2 c3 c6 c8 d2 d3 d4 d6 d9 e2 e7 f5 f7 g4 gradezero h h3 h9 k0 k4 l8 n p p1 p9 q q2 r t targetBad u v x};{rcases c7 with c7|c7;{linarith only[D,a9,c7,e2,e7]};{rcases L5 with L5|L5;{linarith only[D,E5,L,L5,M,W,b2,c7,d9,e2,e7,f7,h,n,r,t,targetBad,v]};{rcases c with c|c|c;{linarith only[L5,c]};{rcases a8 with a8|a8;{linarith only[A,E5,F,I,L,M,a1,a8,c,c7,d3,e2,e7,f7,h,h3,r,t,targetBad]};{linarith only[D,E5,F,L,M,a1,a8,a9,c,c1,c7,d3,e7,f7,h,h3,r,t,targetBad]}};{rcases c0 with c0|c0;{rcases S with S|S;{linarith only[D,E5,S,W,a5,a9,b2,c,c0,e7,f7,h,h3,n,r,t,targetBad,v]};{linarith only[A,D,E5,L,S,W,a9,b0,c,c0,e7,f7,h,h3,n,r,t,targetBad,v]}};{rcases S with S|S;{linarith only[D,E5,F,S,W,Xh,a5,b2,c,c0,c7,d9,e7,f7,n,r,t,targetBad,v]};{linarith only[D,E5,F,L,S,W,Xh,a9,b2,c,c0,d9,f7,h,n,r,t,targetBad,v]}}}}}}

private theorem branch62q_4 {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (A:0≤ -a+2*o+i+y) (B:0≤ -e∨0≤ -g₁∧0≤ 2*d-o∨0≤ -1+g₁∧0≤ -1-2*d+o) (C:0≤ yr-uu∨0≤ yr-zz)
 (D:0≤ a+2*d-i+e-m+4*g₁) (E:0≤ a-o-yy+R-g+zz) (E5:0≤ i-b)
 (F:0≤ -i+e) (G:0≤ yy) (I:0≤ 1-y)
 (J:0≤ -k∨0≤ -2+k) (K:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m) (K1:0≤ -l+o∨0≤ -2+l-o)
 (L:0≤ i) (L5:0≤ -s∨0≤ -1+s) (M:0≤ 1+w)
 (P7:0≤ -k-2*d-R-T∨0≤ -2+k+2*d+R+T) (Q9:0≤ -4-k+2*d-2*z+2*P+2*rB∨0≤ k-2*d+2*z-2*P-2*rB) (S:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (W:0≤ 1-rB) (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P) (a0:0≤ z)
 (a1:0≤ zd) (a4:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g) (a5:0≤ g₁)
 (a7:0≤ k-2*a-4*R+4*H-2*xr) (a8:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀) (a9:0≤ 2*o+4*g-m)
 (b0:0≤ 2+2*a-2*o+2*i+4*R-m-2*y+4*P) (b1:0≤ -k+2*a+4*R-4*H+2*xr) (b2:0≤ a)
 (b3:0≤ a-o+2*R-T-2*g+uu) (b8:0≤ 1+4*T+π₀) (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (c0:0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁) (c1:0≤ 2*a+2*i+4*R+m) (c2:0≤ 1-e)
 (c3:0≤ 1-i-H) (c6:0≤ w+rA) (c7:0≤ -1-d∨0≤ d)
 (c8:0≤ g) (d0:0≤ -g∨0≤ -1+g) (d2:0≤ 1-rA)
 (d3:0≤ 1+4*R-e+π₀) (d4:0≤ -H+e) (d6:0≤ -i∨0≤ -1+i)
 (d9:0≤ a-z) (e2:0≤ m) (e5:0≤ rB)
 (e7:0≤ 1+2*d-o) (f5:0≤ -d∨0≤ -1+d) (f7:0≤ d-P∨0≤ -2-d+P)
 (g4:0≤ -a+z∨0≤ -2+a-z) (g8:0≤ -1-R∨0≤ R) (gradezero:0≤ 7*k-3*l-6*s-d+2*o+24*i-2*R+2*H+2*w+3*P)
 (h:0≤ k+2*i-m) (h3:0≤ 1-z) (h9:0≤ y)
 (j4:0≤ -g₁∨0≤ -1+g₁) (j9:0≤ 2*d-o∨0≤ -1-2*d+o) (k0:0≤ -2-k∨0≤ k)
 (k2:0≤ -e∨0≤ -1+e) (l8:0≤ -4-k-2*o-2*R+2*rA∨0≤ k+2*o+2*R-2*rA) (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (p:0≤ -2*d+o) (p0:0≤ -R-g₁∨0≤ -1+R+g₁) (q:0≤ -d+P)
 (r:0≤ k+3*i+T) (t:0≤ -2*l+4*i+3*m) (t7:0≤ -g+g₁∨0≤ -1+g-g₁)
 (targetBad:12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w≤ -1) (u:0≤ -e∨0≤ -g∧0≤ -y∨0≤ -1+g∧0≤ -1+y) (u5:0≤ -2-d-2*R-P∨0≤ d+2*R+P)
 (v:0≤ w+yr+rB) (x:0≤ d+P):False:=by
 rcases g8 with g8|g8;{rcases c with c|c|c;{linarith only[E5,L,M,c,d9,e2,g8,h,r,t,targetBad,x]};{rcases L5 with L5|L5;{linarith only[E5,L,L5,M,c1,e2,g8,h,h3,r,t,targetBad,x]};{rcases a8 with a8|a8;{rcases J with J|J;{rcases a4 with a4|a4;{rcases f5 with f5|f5;{rcases d6 with d6|d6;{linarith only[A,I,J,L5,a1,a4,a8,c,d3,d4,d6,e7,f5,h]};{linarith only[A,E5,F,I,M,Xh,a1,a4,a7,a8,b1,c,c3,d3,d6,e2,gradezero,h,h3,q,r,targetBad]}};{linarith only[A,E5,F,I,J,M,Xh,a1,a4,a7,a8,b1,c,c3,d3,d4,e2,f5,gradezero,h,h3,q,r,t,targetBad]}};{rcases f5 with f5|f5;{rcases d6 with d6|d6;{linarith only[A,I,J,L5,a1,a4,a8,c,c8,d3,d4,d6,e7,f5,h,t]};{linarith only[A,E5,F,I,W,Xh,a1,a4,a7,a8,b1,c,c3,d3,d6,e2,gradezero,h,h3,n,q,r,targetBad,v]}};{linarith only[A,E5,F,I,J,W,Xh,a1,a4,a7,a8,b1,c,c3,d3,d4,e2,f5,gradezero,h,h3,n,q,r,t,targetBad,v]}}};{linarith only[A,E5,F,J,L,M,a1,a8,b0,c,d3,e7,h,h3,r,t,targetBad]}};{rcases J with J|J;{rcases d6 with d6|d6;{linarith only[F,J,L5,a1,a8,c,d3,d6,h]};{linarith only[E5,F,Xh,a1,a8,c,c1,c3,d3,d6,d9,e7,gradezero,h,h3,r,targetBad,x]}};{linarith only[A,E5,F,J,L,M,a1,a8,b0,c,c1,d3,e7,h,h3,r,t,targetBad]}}}};{rcases K with K|K;{rcases k0 with k0|k0;{linarith only[E5,F,M,Xh,a5,c,c2,c3,d9,g8,gradezero,k0,r,targetBad,x]};{linarith only[E5,K,M,a5,c,d9,g8,k0,r,targetBad,x]}};{rcases a8 with a8|a8;{rcases f5 with f5|f5;{rcases B with B|B|B;{rcases j9 with j9|j9;{linarith only[A,B,D,E5,F,I,K,M,W,a5,a8,a9,b0,b8,c,c1,f5,g8,h,h3,j9,n,p,targetBad,v]};{linarith only[A,B,E5,F,I,K,M,W,Xh,a5,a8,b0,b8,c,f5,g8,h,h3,j9,n,r,targetBad,v]}};{rcases d6 with d6|d6;{linarith only[A,B,E5,I,K,W,Xh,a5,a8,b0,b8,c,c1,d6,f5,g8,h,h3,n,p,targetBad,v]};{linarith only[B,E5,K,a5,a8,a9,b8,c,c3,d6,d9,gradezero,h,h3,r,targetBad,x]}};{linarith only[A,B,E5,K,L,M,a8,a9,b0,b8,c,c3,e7,g8,gradezero,h,h3,r,targetBad]}};{linarith only[A,E5,I,K,L,M,W,a5,a8,b8,c,c3,c8,f5,gradezero,h,h3,n,q,targetBad,v]}};{rcases S with S|S;{rcases B with B|B|B;{linarith only[A,B,E5,F,K,M,S,a5,b0,c,d9,e7,g8,h,r,targetBad]};{rcases d6 with d6|d6;{linarith only[A,B,E5,K,M,S,a5,b0,c,d6,d9,g8,h,r,targetBad]};{linarith only[B,D,E5,K,S,a5,c,c2,c3,d6,d9,gradezero,h3,q,r,targetBad,x]}};{linarith only[A,B,D,E5,F,K,M,S,Xh,b0,c,c2,e7,g8,h,h3,h9,r,targetBad]}};{rcases c7 with c7|c7;{linarith only[A,D,E5,I,K,S,Xh,a8,b0,b2,b8,c,c2,c3,c7,d9,e7,gradezero,r,targetBad]};{rcases c0 with c0|c0;{rcases j9 with j9|j9;{rcases B with B|B|B;{rcases t7 with t7|t7;{rcases f5 with f5|f5;{linarith only[A,B,E5,K,S,a9,b0,c,c0,d4,d9,f5,gradezero,j9,r,t7,targetBad]};{linarith only[A,E5,K,L,M,S,a9,b0,c,c0,f5,h,h3,h9,p,r,targetBad]}};{linarith only[A,B,E5,K,L,S,b0,c,c0,c7,d4,d9,gradezero,h3,j9,p,r,t7,targetBad]}};{rcases f5 with f5|f5;{rcases d6 with d6|d6;{linarith only[A,B,I,S,a9,c0,d6,f5,g8,j9,p]};{linarith only[A,B,E5,F,K,S,Xh,a8,b0,b8,c,c0,c3,d3,d6,g8,gradezero,h,h3,j9,p,targetBad]}};{linarith only[A,E5,K,L,M,S,a9,b0,c,c0,f5,h,h3,h9,p,r,targetBad]}};{linarith only[B,j9]}};{linarith only[A,E5,F,K,L,M,S,Xh,a8,b0,b8,c,c0,c7,h3,h9,j9,r,targetBad]}};{rcases f5 with f5|f5;{rcases t7 with t7|t7;{rcases j9 with j9|j9;{rcases B with B|B|B;{linarith only[B,E5,F,L,S,Xh,a8,a9,b0,b8,c,c7,d4,d9,f5,gradezero,h9,j9,r,t7,targetBad]};{linarith only[B,F,a8,a9,c2,d3,f5,g8,j9,t7]};{linarith only[B,D,E5,M,S,Xh,a8,b0,b8,c,c0,c2,f5,h9,r,t7,targetBad]}};{linarith only[D,E5,M,S,Xh,a8,b0,b8,c,c0,c2,f5,h9,j9,r,t7,targetBad]}};{rcases j9 with j9|j9;{rcases B with B|B|B;{linarith only[A,B,D,E5,F,K,L,S,b0,b2,c,c7,d4,f5,gradezero,h3,j9,r,t7,targetBad]};{linarith only[A,B,E5,F,I,K,S,b0,c,c0,c3,f5,g8,gradezero,h3,j9,r,t7,targetBad]};{linarith only[B,j9]}};{rcases u with u|u|u;{rcases p0 with p0|p0;{rcases u5 with u5|u5;{linarith only[A,F,I,S,b0,c0,e7,f5,t7,u,u5]};{linarith only[D,E5,K,L,M,S,c,e7,f5,h,h3,j9,p0,r,t7,targetBad,u,u5]}};{linarith only[D,E5,K,L,M,S,b0,c,c7,d9,h,h9,j9,p0,r,targetBad,u]}};{linarith only[F,L,S,c0,e2,f5,t7,u]};{rcases p0 with p0|p0;{linarith only[D,E5,K,M,S,b0,c,c0,c7,d9,h,h3,j9,p0,r,targetBad,u]};{linarith only[D,E5,K,L,M,S,b0,c,c2,c7,d9,h,j9,p0,r,targetBad,u]}}}}};{rcases B with B|B|B;{linarith only[B,D,E5,K,L,M,S,b0,c,c0,d9,f5,h,h3,h9,p,r,targetBad]};{linarith only[B,D,E5,K,M,S,b0,c,c0,d9,f5,g8,h,h3,h9,p,r,targetBad]};{linarith only[B,D,E5,K,L,M,S,b0,c,c0,c2,d9,f5,h,h3,h9,r,targetBad]}}}}}}}}};{rcases f7 with f7|f7;{rcases J with J|J;{rcases k2 with k2|k2;{rcases c with c|c|c;{rcases C with C|C;{linarith only[C,E5,L,M,W,b2,b3,c,c8,d4,d9,e2,f7,gradezero,h,k2,n,r,targetBad,v,x]};{linarith only[C,E,E5,G,L,M,c,d4,d9,e2,f7,g8,gradezero,h,k2,n,r,targetBad,x]}};{linarith only[E5,L,M,Xh,a1,c,d4,d9,e2,g8,gradezero,h,k2,r,targetBad,x]};{rcases C with C|C;{linarith only[C,E5,F,J,W,Xh,a5,b2,b3,c,d4,d9,g8,gradezero,k2,n,r,targetBad,v,x]};{linarith only[C,E,E5,F,G,J,M,Xh,a5,c,d4,d9,f7,gradezero,k2,n,r,targetBad,x]}}};{rcases B with B|B|B;{linarith only[B,k2]};{rcases C with C|C;{rcases l8 with l8|l8;{rcases c with c|c|c;{linarith only[E5,Xh,b2,c,c3,d2,e2,f7,g8,gradezero,h,h3,l8,p,r,targetBad,x]};{linarith only[E5,Xh,a1,b2,c,c3,d2,e2,f7,g8,gradezero,h,h3,l8,p,r,targetBad,x]};{linarith only[E5,F,a5,c,c2,c3,d2,d9,f7,g8,gradezero,h,l8,p,r,t,targetBad,x]}};{rcases c with c|c|c;{rcases Q9 with Q9|Q9;{linarith only[C,E5,L,M,Q9,W,a0,b2,b3,c,c8,e2,f7,h,n,p,r,targetBad,v]};{linarith only[C,E5,L,Q9,b3,c,d9,e2,g8,h,n,r,t,targetBad,v,x]}};{linarith only[B,E5,L,a1,c,c6,d9,e2,g8,h,l8,q,r,t,targetBad,x]};{rcases Q9 with Q9|Q9;{rcases f5 with f5|f5;{linarith only[B,E5,F,Q9,W,a0,a5,b2,c,c2,c3,f5,f7,gradezero,h,r,t,targetBad]};{linarith only[B,C,E5,F,J,a5,b3,c,c2,c3,c8,d9,f5,gradezero,n,q,r,targetBad]}};{rcases K with K|K;{linarith only[B,C,E5,J,K,Q9,a5,b3,c,c3,c6,d9,gradezero,l8,n,q,r,targetBad,v,x]};{rcases d6 with d6|d6;{linarith only[E5,J,K,Q9,Xh,a5,c,d6,d9,g8,h,n,p,r,targetBad,v,x]};{rcases g4 with g4|g4;{rcases d0 with d0|d0;{rcases f5 with f5|f5;{linarith only[B,E5,K,Q9,a5,a9,c,c2,d0,d6,d9,f5,g8,k2,n,q,r,targetBad,v]};{linarith only[J,Q9,e5,f5,h3,q]}};{linarith only[B,D,E5,K,c,c2,c3,d0,d6,g4,gradezero,h3,q,r,targetBad]}};{linarith only[A,B,E5,F,I,J,Xh,a0,a5,c,c2,c3,g4,gradezero,p,q,r,targetBad]}}}}}}};{rcases l8 with l8|l8;{rcases c with c|c|c;{linarith only[C,E,E5,G,c,c3,d2,d9,e2,f7,g8,gradezero,h,l8,n,p,r,targetBad,x]};{linarith only[C,E,E5,G,a1,c,c3,d2,d9,e2,f7,g8,gradezero,h,l8,n,p,r,targetBad,x]};{linarith only[C,E,E5,G,a5,c,c3,d2,d9,e2,f7,g8,gradezero,h,l8,n,p,r,targetBad,x]}};{rcases c with c|c|c;{linarith only[C,E,E5,G,L,Xh,c,c6,d9,e2,h,l8,n,p,r,targetBad,x]};{linarith only[E5,L,Xh,a1,c,c6,d9,e2,g8,h,l8,p,q,r,t,targetBad]};{linarith only[C,E,E5,G,J,Xh,a5,c,c6,d9,l8,n,p,r,targetBad,x]}}}};{rcases C with C|C;{rcases c with c|c|c;{linarith only[B,C,E5,L,M,W,b2,b3,c,c8,d9,e2,e7,f7,h,n,q,r,targetBad,v,x]};{linarith only[B,C,E5,L,W,a1,b2,b3,c,c8,d9,e2,f7,g8,h,n,r,targetBad,v,x]};{linarith only[B,C,E5,F,J,W,b2,b3,c,c2,c8,d9,f7,g8,n,r,targetBad,v,x]}};{rcases c with c|c|c;{linarith only[B,C,E,E5,G,L,M,c,d9,e2,f7,g8,h,n,r,targetBad,x]};{linarith only[B,C,E,E5,G,L,M,a1,c,d9,e2,f7,g8,h,n,r,targetBad,x]};{linarith only[B,C,E,E5,G,J,L,M,c,d9,e2,f7,g8,h,n,r,targetBad,x]}}}}};{rcases c with c|c|c;{linarith only[E5,J,L,Xh,b2,c,c2,d4,e7,gradezero,h3,r,targetBad,x]};{linarith only[E5,J,L,M,Xh,a1,c,g8,p,r,targetBad,x]};{rcases C with C|C;{rcases S with S|S;{rcases a8 with a8|a8;{linarith only[C,E5,J,L,S,W,a5,a8,b3,b8,c,g8,h,h3,n,r,targetBad,v,x]};{rcases B with B|B|B;{rcases K with K|K;{linarith only[B,C,D,E5,J,K,L,W,a8,b3,b8,c,d9,g8,h3,n,q,r,targetBad,v,x]};{rcases g4 with g4|g4;{rcases j4 with j4|j4;{linarith only[B,D,E5,J,K,L,M,S,W,a8,b8,c,g4,h3,j4,n,q,r,targetBad,v]};{linarith only[B,D,E5,K,L,S,c,d4,d9,e7,f7,gradezero,h3,j4,q,r,targetBad,x]}};{linarith only[B,D,E5,K,L,S,W,a5,c,g4,g8,h,n,q,r,targetBad,v,x]}}};{rcases f5 with f5|f5;{rcases K1 with K1|K1;{rcases P7 with P7|P7;{linarith only[A,B,D,E5,I,J,K1,L,M,P7,a8,b8,c,c2,f5,h3,p,q,targetBad]};{linarith only[A,B,C,D,E5,I,J,K1,L,M,P7,W,a5,a8,b2,b3,b8,c,c2,f5,h3,n,p,q,r,targetBad,v]}};{linarith only[A,B,C,D,E5,I,J,K1,S,W,a8,b3,b8,c,c2,f5,g8,h3,n,p,q,targetBad,v]}};{linarith only[C,D,E5,L,S,W,a5,a8,b3,b8,c,c2,d9,f5,g8,n,q,r,targetBad,v]}};{linarith only[B,C,D,E5,L,S,W,a8,b0,b3,b8,c,c2,d9,f7,h3,h9,n,r,targetBad,v,x]}}};{rcases j9 with j9|j9;{rcases a8 with a8|a8;{linarith only[C,E5,J,L,M,S,a5,a8,b3,b8,c,d9,g8,h,h3,n,targetBad,x]};{rcases K1 with K1|K1;{rcases P7 with P7|P7;{linarith only[A,D,E5,I,J,K1,L,M,P7,a5,a8,b8,c,c2,h3,j9,q,r,targetBad]};{linarith only[C,D,E5,K1,L,P7,S,W,a5,b2,b3,c,c2,d9,j9,n,q,r,targetBad,v]}};{rcases B with B|B|B;{linarith only[B,C,D,E5,L,S,a8,b3,b8,c,d4,d9,g8,gradezero,j9,n,q,r,targetBad]};{linarith only[B,C,D,K1,S,a8,b3,b8,c2,g8,n,p]};{linarith only[B,j9]}}}};{rcases B with B|B|B;{rcases K with K|K;{linarith only[B,D,E5,J,K,L,S,W,a5,c,d9,n,q,r,targetBad,v,x]};{rcases j4 with j4|j4;{linarith only[B,D,E5,J,K,L,S,W,c,d9,g8,j4,n,q,r,targetBad,v]};{linarith only[D,E5,K,L,S,W,b0,c,c2,d9,f7,h,h3,h9,j4,j9,n,r,targetBad,v,x]}}};{linarith only[B,j9]};{rcases K with K|K;{linarith only[B,D,E5,J,K,L,S,W,a5,b2,c,c2,d9,h,n,q,r,targetBad,v,x]};{linarith only[B,D,E5,K,L,S,W,b0,c,c2,d9,f7,h,h3,h9,j9,n,r,targetBad,v,x]}}}}};{linarith only[C,E,E5,G,J,L,M,a5,c,d9,f7,g8,n,p,r,targetBad,x]}}}};{rcases c with c|c|c;{rcases C with C|C;{linarith only[A,C,E5,I,L,M,W,Xh,b2,b3,c,c8,d9,e2,f7,h,n,r,targetBad,v]};{linarith only[A,C,E,E5,G,I,L,M,b2,c,d9,e2,e7,f7,h,n,r,t,targetBad]}};{linarith only[A,E5,I,L,M,a1,b2,c,d9,e2,e7,f7,g8,h,r,t,targetBad]};{rcases J with J|J;{rcases B with B|B|B;{linarith only[B,D,E5,F,J,Xh,a5,c,d4,d9,e2,e7,f7,gradezero,h3,r,targetBad]};{linarith only[A,B,D,E5,I,J,a5,c,c2,c3,d9,f7,gradezero,h,h3,r,t,targetBad]};{linarith only[A,B,E5,F,I,J,Xh,b2,c,c2,c3,d9,e7,f7,gradezero,r,targetBad]}};{rcases K with K|K;{rcases c7 with c7|c7;{linarith only[A,D,E5,I,K,b2,c,c2,c3,c7,d9,e2,e7,f7,gradezero,r,targetBad]};{rcases B with B|B|B;{linarith only[B,E5,K,a5,c,c7,d4,d9,e7,f7,gradezero,r,targetBad]};{linarith only[B,E5,K,a5,c,c2,c7,d4,d9,f7,gradezero,r,targetBad]};{linarith only[B,E5,K,c,c2,c7,d4,d9,e7,f7,gradezero,r,targetBad]}}};{rcases S with S|S;{linarith only[A,D,E5,I,J,K,L,S,W,b2,c,c2,d9,e7,f7,g8,h,n,r,targetBad,v]};{rcases c7 with c7|c7;{linarith only[A,D,E5,I,K,S,W,b0,b2,c,c2,c7,d9,e7,f7,g8,h,n,r,targetBad,v]};{rcases B with B|B|B;{linarith only[B,D,E5,K,L,S,W,b0,b2,c,c7,d9,f7,g8,h,h9,n,p,r,targetBad,v]};{linarith only[B,D,E5,J,K,L,S,W,c,c2,d9,f7,g8,n,r,targetBad,v]};{linarith only[B,D,E5,K,L,S,W,b0,b2,c,c2,c7,d9,f7,g8,h,h9,n,r,targetBad,v]}}}}}}}}

private theorem branch62q_5 {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (A:0≤ -a+2*o+i+y) (B:0≤ -e∨0≤ -g₁∧0≤ 2*d-o∨0≤ -1+g₁∧0≤ -1-2*d+o) (C:0≤ yr-uu∨0≤ yr-zz)
 (D:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁) (E:0≤ a-o-yy+R-g+zz) (E5:0≤ i-b)
 (F:0≤ -i+e) (G:0≤ yy) (I:0≤ 1-y)
 (J:0≤ -k∨0≤ -2+k) (K:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m) (K1:0≤ -l+o∨0≤ -2+l-o)
 (L:0≤ i) (L5:0≤ -s∨0≤ -1+s) (M:0≤ 1+w)
 (P7:0≤ -k-2*d-R-T∨0≤ -2+k+2*d+R+T) (Q9:0≤ -4-k+2*d-2*z+2*P+2*rB∨0≤ k-2*d+2*z-2*P-2*rB) (S:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (W:0≤ 1-rB) (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P) (a0:0≤ z)
 (a1:0≤ zd) (a4:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g) (a5:0≤ g₁)
 (a7:0≤ k-2*a-4*R+4*H-2*xr) (a8:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀) (a9:0≤ 2*o+4*g-m)
 (b0:0≤ 2+2*a-2*o+2*i+4*R-m-2*y+4*P) (b1:0≤ -k+2*a+4*R-4*H+2*xr) (b2:0≤ a)
 (b3:0≤ a-o+2*R-T-2*g+uu) (b8:0≤ 1+4*T+π₀) (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (c0:0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁) (c1:0≤ 2*a+2*i+4*R+m) (c2:0≤ 1-e)
 (c3:0≤ 1-i-H) (c6:0≤ w+rA) (c7:0≤ -1-d∨0≤ d)
 (c8:0≤ g) (d0:0≤ -g∨0≤ -1+g) (d2:0≤ 1-rA)
 (d3:0≤ 1+4*R-e+π₀) (d4:0≤ -H+e) (d6:0≤ -i∨0≤ -1+i)
 (d9:0≤ a-z) (e2:0≤ m) (e5:0≤ rB)
 (e7:0≤ 1+2*d-o) (f5:0≤ -d∨0≤ -1+d) (f7:0≤ d-P∨0≤ -2-d+P)
 (g4:0≤ -a+z∨0≤ -2+a-z) (g8:0≤ -1-R∨0≤ R) (gradezero:0≤ 7*k-3*l-6*s-d+2*o+24*i-2*R+2*H+2*w+3*P)
 (h:0≤ k+2*i-m) (h3:0≤ 1-z) (h9:0≤ y)
 (j4:0≤ -g₁∨0≤ -1+g₁) (j9:0≤ 2*d-o∨0≤ -1-2*d+o) (k0:0≤ -2-k∨0≤ k)
 (k2:0≤ -e∨0≤ -1+e) (k4:0≤ rA) (l8:0≤ -4-k-2*o-2*R+2*rA∨0≤ k+2*o+2*R-2*rA)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr) (p:0≤ -2*d+o) (p0:0≤ -R-g₁∨0≤ -1+R+g₁)
 (p1:0≤ -o∨0≤ -1+o) (p9:0≤ -R∨0≤ -1+R) (q:0≤ -d+P)
 (q2:0≤ -m∨0≤ -1+m) (r:0≤ k+3*i+T) (t:0≤ -2*l+4*i+3*m)
 (t7:0≤ -g+g₁∨0≤ -1+g-g₁) (targetBad:12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w≤ -1) (u:0≤ -e∨0≤ -g∧0≤ -y∨0≤ -1+g∧0≤ -1+y)
 (u5:0≤ -2-d-2*R-P∨0≤ d+2*R+P) (v:0≤ w+yr+rB) (x:0≤ d+P):False:=by
 rcases D with D|D;{exact branch62q_3 A D E5 F I J K L L5 M Q9 S W Xh a0 a1 a4 a5 a8 a9 b0 b2 b8 c c0 c1 c2 c3 c6 c7 c8 d2 d3 d4 d6 d9 e2 e7 f5 f7 g4 gradezero h h3 h9 k0 k4 l8 n p p1 p9 q q2 r t targetBad u v x};{exact branch62q_4 A B C D E E5 F G I J K K1 L L5 M P7 Q9 S W Xh a0 a1 a4 a5 a7 a8 a9 b0 b1 b2 b3 b8 c c0 c1 c2 c3 c6 c7 c8 d0 d2 d3 d4 d6 d9 e2 e5 e7 f5 f7 g4 g8 gradezero h h3 h9 j4 j9 k0 k2 l8 n p p0 q r t t7 targetBad u u5 v x}

private theorem branch62q_6 {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (A:0≤ -a+2*o+i+y) (A7:0≤ -2-l-d+o+P∨0≤ l+d-o-P) (B:0≤ -e∨0≤ -g₁∧0≤ 2*d-o∨0≤ -1+g₁∧0≤ -1-2*d+o)
 (C:0≤ yr-uu∨0≤ yr-zz) (D:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁) (E:0≤ a-o-yy+R-g+zz)
 (E5:0≤ i-b) (F:0≤ -i+e) (G:0≤ yy)
 (I:0≤ 1-y) (J:0≤ -k∨0≤ -2+k) (K:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (K1:0≤ -l+o∨0≤ -2+l-o) (L:0≤ i) (L5:0≤ -s∨0≤ -1+s)
 (M:0≤ 1+w) (P7:0≤ -k-2*d-R-T∨0≤ -2+k+2*d+R+T) (P9:0≤ 1-g∨0≤ -2+g)
 (Q9:0≤ -4-k+2*d-2*z+2*P+2*rB∨0≤ k-2*d+2*z-2*P-2*rB) (S:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m) (W:0≤ 1-rB)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P) (a0:0≤ z) (a1:0≤ zd)
 (a4:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g) (a5:0≤ g₁) (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (a8:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀) (a9:0≤ 2*o+4*g-m) (b0:0≤ i+R-g+P∨0≤ 2+2*a-2*o+2*i+4*R-m-2*y+4*P)
 (b1:0≤ -k+2*a+4*R-4*H+2*xr) (b2:0≤ a) (b3:0≤ a-o+2*R-T-2*g+uu)
 (b8:0≤ 1+4*T+π₀) (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁) (c0:0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (c1:0≤ 2*a+2*i+4*R+m) (c2:0≤ 1-e) (c3:0≤ 1-i-H)
 (c6:0≤ w+rA) (c7:0≤ -1-d∨0≤ d) (c8:0≤ g)
 (d0:0≤ -g∨0≤ -1+g) (d2:0≤ 1-rA) (d3:0≤ 1+4*R-e+π₀)
 (d4:0≤ -H+e) (d6:0≤ -i∨0≤ -1+i) (d9:0≤ a-z)
 (e2:0≤ m) (e5:0≤ rB) (e7:0≤ 1+2*d-o)
 (f5:0≤ -d∨0≤ -1+d) (f7:0≤ d-P∨0≤ -2-d+P) (g4:0≤ -a+z∨0≤ -2+a-z)
 (g8:0≤ -1-R∨0≤ R) (gradezero:0≤ 7*k-3*l-6*s-d+2*o+24*i-2*R+2*H+2*w+3*P) (h:0≤ k+2*i-m)
 (h3:0≤ 1-z) (h9:0≤ y) (j4:0≤ -g₁∨0≤ -1+g₁)
 (j9:0≤ 2*d-o∨0≤ -1-2*d+o) (k0:0≤ -2-k∨0≤ k) (k2:0≤ -e∨0≤ -1+e)
 (k4:0≤ rA) (l8:0≤ -4-k-2*o-2*R+2*rA∨0≤ k+2*o+2*R-2*rA) (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (p:0≤ -2*d+o) (p0:0≤ -R-g₁∨0≤ -1+R+g₁) (p1:0≤ -o∨0≤ -1+o)
 (p9:0≤ -R∨0≤ -1+R) (q:0≤ -d+P) (q2:0≤ -m∨0≤ -1+m)
 (r:0≤ k+3*i+T) (t:0≤ -2*l+4*i+3*m) (t7:0≤ -g+g₁∨0≤ -1+g-g₁)
 (targetBad:12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w≤ -1) (u:0≤ -e∨0≤ -g∧0≤ -y∨0≤ -1+g∧0≤ -1+y) (u5:0≤ -2-d-2*R-P∨0≤ d+2*R+P)
 (v:0≤ w+yr+rB) (w6:0≤ -d+2*g₁-P∨0≤ -2+d-2*g₁+P) (x:0≤ d+P):False:=by
 rcases b0 with b0|b0;{exact branch62q_1 A A7 B C D E E5 F G I J K L L5 M P7 P9 Q9 S W Xh a0 a1 a5 a8 a9 b0 b2 b3 b8 c c0 c1 c2 c3 c6 c7 c8 d2 d3 d4 d6 d9 e2 e5 e7 f5 f7 gradezero h h3 j9 k2 k4 l8 n p p0 q q2 r t targetBad v w6 x};{exact branch62q_5 A B C D E E5 F G I J K K1 L L5 M P7 Q9 S W Xh a0 a1 a4 a5 a7 a8 a9 b0 b1 b2 b3 b8 c c0 c1 c2 c3 c6 c7 c8 d0 d2 d3 d4 d6 d9 e2 e5 e7 f5 f7 g4 g8 gradezero h h3 h9 j4 j9 k0 k2 k4 l8 n p p0 p1 p9 q q2 r t t7 targetBad u u5 v x}

private theorem branch62q_7 {k l s a d o z i b yy R H T w g e m π₀ yr zz y g₁ P rC:ℤ}
 (A:0≤ -a+2*o+i+y) (B:0≤ -e∨0≤ -g₁∧0≤ 2*d-o∨0≤ -1+g₁∧0≤ -1-2*d+o) (D:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (E:0≤ a-o-yy+R-g+zz) (E5:0≤ i-b) (F:0≤ -i+e)
 (G:0≤ yy) (I:0≤ 1-y) (J:0≤ -k∨0≤ -2+k)
 (K:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m) (K1:0≤ -l+o∨0≤ -2+l-o) (L:0≤ i)
 (L5:0≤ -1+s) (N:0≤ -4*s+2*d-o-4*T) (S:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (U:0≤ 1-rC) (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P) (a5:0≤ g₁)
 (a8:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀) (a9:0≤ 2*o+4*g-m) (b0:0≤ i+R-g+P∨0≤ 2+2*a-2*o+2*i+4*R-m-2*y+4*P)
 (b2:0≤ a) (b8:0≤ 1+4*T+π₀) (c:0≤ -s-T-g₁)
 (c0:0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁) (c2:0≤ 1-e) (c3:0≤ 1-i-H)
 (c7:0≤ -1-d∨0≤ d) (c8:0≤ g) (d4:0≤ -H+e)
 (d6:0≤ -i∨0≤ -1+i) (d9:0≤ a-z) (e2:0≤ m)
 (e7:0≤ 1+2*d-o) (f5:0≤ -d∨0≤ -1+d) (f7:0≤ d-P∨0≤ -2-d+P)
 (gradezero:0≤ 7*k-3*l-6*s-d+2*o+24*i-2*R+2*H+2*w+3*P) (h:0≤ k+2*i-m) (h3:0≤ 1-z)
 (h9:0≤ y) (j9:0≤ 2*d-o∨0≤ -1-2*d+o) (k0:0≤ -2-k∨0≤ k)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr) (p:0≤ -2*d+o) (p1:0≤ -o∨0≤ -1+o)
 (q:0≤ -d+P) (q2:0≤ -m∨0≤ -1+m) (r:0≤ k+3*i+T)
 (t:0≤ -2*l+4*i+3*m) (targetBad:12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w≤ -1) (u:0≤ -e∨0≤ -g∧0≤ -y∨0≤ -1+g∧0≤ -1+y)
 (v:0≤ w+yr-zz+rC) (x:0≤ d+P):False:=by
 rcases D with D|D;{rcases a8 with a8|a8;{rcases c7 with c7|c7;{linarith only[D,a9,c7,e2,e7]};{rcases p1 with p1|p1;{linarith only[D,E5,L5,N,a8,a9,b8,c3,c7,d9,gradezero,h3,p1,q,r,t,targetBad]};{rcases f5 with f5|f5;{linarith only[A,E,E5,G,I,L,N,U,Xh,a8,b8,f5,h,h3,n,p1,q,r,targetBad,v]};{linarith only[A,E,E5,G,I,L,N,U,a8,b8,f5,h,h3,n,p,q,r,t,targetBad,v]}}}};{rcases K with K|K;{linarith only[D,E,E5,F,G,K,L5,N,U,a8,a9,b8,c3,d9,gradezero,n,q,r,targetBad,v,x]};{rcases S with S|S;{linarith only[D,E,E5,F,G,K,L5,N,S,U,a8,b8,c3,d9,gradezero,n,q,r,targetBad,v,x]};{rcases p1 with p1|p1;{linarith only[D,E5,L5,N,Xh,a8,a9,b8,c3,d4,d9,e2,gradezero,p1,q,r,targetBad,x]};{rcases f5 with f5|f5;{linarith only[D,E,E5,F,G,L,N,U,Xh,a8,a9,b8,d9,f5,n,p1,q,r,targetBad,v]};{rcases b0 with b0|b0;{rcases c0 with c0|c0;{linarith only[E,E5,G,K,L,S,U,a9,b0,c,c0,c8,f5,h,h3,n,p,q,r,targetBad,v]};{linarith only[D,E,E5,F,G,K,L,S,U,a9,c,c0,d9,f5,h,n,p,q,r,targetBad,v]}};{linarith only[D,E,E5,G,K,S,U,a5,a9,b0,c,d9,f5,h,h9,n,r,targetBad,v]}}}}}}};{rcases c0 with c0|c0;{rcases b0 with b0|b0;{rcases a8 with a8|a8;{rcases S with S|S;{rcases j9 with j9|j9;{rcases d6 with d6|d6;{rcases J with J|J;{linarith only[J,L5,a5,c,d6,r]};{rcases K with K|K;{linarith only[A,E,E5,G,I,J,K,L,N,U,a8,b8,h,h3,n,q,targetBad,v,x]};{linarith only[A,E,E5,G,I,J,K,L,S,U,a5,a8,b8,c,h,h3,j9,n,q,targetBad,v,x]}}};{linarith only[E5,Xh,a5,a8,b2,b8,c,c3,d6,gradezero,h,h3,j9,r,targetBad,x]}};{linarith only[A,E,E5,G,I,L,N,U,Xh,a8,b8,h,h3,j9,n,q,r,targetBad,v,x]}};{rcases J with J|J;{rcases d6 with d6|d6;{linarith only[J,L5,N,d6,p,r]};{linarith only[E5,N,S,Xh,a8,b8,c,c0,c3,d6,e7,gradezero,h3,r,targetBad,x]}};{linarith only[A,E,E5,G,I,J,L,S,U,Xh,a5,a8,b0,b8,c,h,h3,n,p,r,targetBad,v]}}};{rcases J with J|J;{rcases f5 with f5|f5;{rcases S with S|S;{rcases q2 with q2|q2;{linarith only[E5,F,L,L5,N,a8,b8,c3,d9,gradezero,h,q2,t,targetBad,x]};{rcases k0 with k0|k0;{linarith only[F,c2,h,k0,q2]};{rcases d6 with d6|d6;{linarith only[J,d6,h,q2]};{rcases K with K|K;{linarith only[D,E,E5,F,G,K,N,U,a8,b8,c,c3,d6,d9,e2,gradezero,h,h3,n,targetBad,v,x]};{linarith only[D,E,E5,G,K,N,S,U,a8,b8,c,c3,d6,f5,gradezero,h,h3,k0,n,r,targetBad,v,x]}}}}};{rcases d6 with d6|d6;{linarith only[A,I,J,L5,N,b2,d6,f5,r]};{linarith only[A,E,E5,G,I,S,U,Xh,b0,c,c0,c3,d6,d9,gradezero,h3,n,r,t,targetBad,v,x]}}};{linarith only[E,E5,F,G,J,U,a5,c,c2,c3,d9,f5,gradezero,h,n,q,r,t,targetBad,v]}};{rcases K with K|K;{linarith only[A,E,E5,G,I,J,K,L,U,a5,b2,c,d9,n,r,targetBad,v,x]};{rcases S with S|S;{rcases K1 with K1|K1;{linarith only[E,E5,G,J,K1,L,N,U,d9,n,p,q,r,targetBad,v,x]};{rcases d6 with d6|d6;{linarith only[A,D,E,E5,G,I,K,K1,S,U,b2,c,c2,d6,h,h3,n,q,r,targetBad,v,x]};{linarith only[A,D,E,E5,G,I,J,K,S,U,a5,a8,b8,c,c2,d6,e7,h3,n,q,r,targetBad,v]}}};{linarith only[A,E,E5,G,I,J,K,L,S,U,a9,b0,c,c0,d9,n,p,r,targetBad,v]}}}}};{rcases f7 with f7|f7;{rcases a8 with a8|a8;{rcases j9 with j9|j9;{rcases d6 with d6|d6;{rcases J with J|J;{linarith only[J,L5,a5,c,d6,r]};{rcases S with S|S;{rcases K with K|K;{linarith only[A,E,E5,G,I,J,K,L,U,a5,a8,b2,b8,c,h,h3,j9,n,q,targetBad,v]};{linarith only[A,E,E5,G,I,J,K,L,S,U,a5,a8,b8,c,h,h3,j9,n,q,targetBad,v,x]}};{rcases K with K|K;{linarith only[A,E,E5,G,I,J,K,L,S,U,a5,a8,b8,c,c0,h,h3,j9,n,q,targetBad,v]};{linarith only[A,E,E5,G,J,K,L,S,U,a5,a8,b0,b8,c,c0,c8,f7,h,h3,j9,n,targetBad,v]}}}};{linarith only[E5,a5,a8,b8,c,c3,d6,d9,gradezero,h,h3,j9,r,t,targetBad,x]}};{linarith only[A,E,E5,G,I,L,N,U,Xh,a8,b8,h,h3,j9,n,q,r,targetBad,v,x]}};{rcases S with S|S;{rcases K with K|K;{rcases J with J|J;{rcases d6 with d6|d6;{linarith only[J,L5,a5,c,d6,r]};{linarith only[E,E5,F,G,K,L5,N,U,c2,c3,d6,d9,f7,gradezero,n,q,r,targetBad,v,x]}};{linarith only[E,E5,G,J,K,L,N,U,d9,f7,n,p,r,targetBad,v,x]}};{rcases K1 with K1|K1;{rcases J with J|J;{linarith only[E,E5,G,J,K1,L5,N,U,d9,n,p,q,r,targetBad,v,x]};{linarith only[E,E5,G,J,K1,L,N,U,a5,c,d9,n,q,r,targetBad,v,x]}};{rcases d6 with d6|d6;{linarith only[A,D,E,E5,G,I,K,K1,S,U,c,c2,d6,h,h3,n,p,q,r,targetBad,v,x]};{rcases k0 with k0|k0;{linarith only[E5,F,K,N,c2,c3,c8,d9,f7,gradezero,h,k0,r,targetBad,x]};{linarith only[D,E,E5,G,K,N,S,U,c,c2,c3,d6,d9,gradezero,h3,k0,n,q,r,targetBad,v,x]}}}}};{rcases K with K|K;{rcases J with J|J;{rcases d6 with d6|d6;{linarith only[J,L5,a5,c,d6,r]};{linarith only[E,E5,G,K,S,U,a5,c,c0,c3,d6,e2,f7,gradezero,h,h3,n,r,targetBad,v,x]}};{linarith only[E,E5,G,J,K,L,U,a5,c,c3,d9,f7,gradezero,n,r,targetBad,v,x]}};{rcases d6 with d6|d6;{rcases J with J|J;{linarith only[J,L5,a5,c,d6,r]};{rcases B with B|B|B;{linarith only[A,B,E,E5,G,J,K,L,S,U,a8,b0,b8,c,c0,d4,d9,f7,gradezero,h3,h9,n,r,targetBad,v]};{linarith only[A,B,E,E5,F,G,J,K,L,S,U,a8,b0,b8,c,c0,f7,h3,h9,n,p,r,targetBad,v]};{linarith only[A,B,E,E5,G,J,K,L,S,U,b0,b2,c,c0,f7,h3,h9,n,r,targetBad,v]}}};{linarith only[E,E5,G,K,S,U,a5,a9,b0,c,c0,c3,d6,e2,f7,gradezero,h,h3,h9,n,r,targetBad,v,x]}}}}};{rcases S with S|S;{rcases K with K|K;{linarith only[A,D,E,E5,G,I,K,L,U,a5,c,c2,e7,f7,h,h3,n,r,t,targetBad,v]};{linarith only[A,D,E,E5,G,I,K,L,S,U,Xh,c,c2,c8,e7,f7,h,h3,n,r,targetBad,v]}};{rcases K with K|K;{linarith only[A,E,E5,F,G,I,K,L5,N,U,b2,c2,d9,e7,f7,n,r,targetBad,v]};{linarith only[A,E,E5,G,I,K,L,S,U,Xh,a9,b0,c,c0,d9,f7,h,h3,n,r,targetBad,v]}}}}};{rcases J with J|J;{rcases d6 with d6|d6;{linarith only[J,L5,a5,c,d6,r]};{rcases K with K|K;{linarith only[A,E,E5,F,G,I,K,N,U,b2,c2,c3,d6,d9,e2,gradezero,h,n,r,targetBad,v,x]};{rcases f7 with f7|f7;{rcases S with S|S;{rcases k0 with k0|k0;{linarith only[E5,F,K,N,c2,c3,c8,d6,d9,f7,gradezero,h,k0,r,targetBad,x]};{linarith only[D,E,E5,G,K,N,S,U,c,c2,c3,d6,d9,f7,gradezero,h3,k0,n,q,r,targetBad,v,x]}};{rcases B with B|B|B;{linarith only[B,F,d6]};{linarith only[B,D,E5,F,K,S,c,c0,c3,d6,d9,gradezero,h3,q,r,targetBad,x]};{linarith only[B,E,E5,F,G,J,K,U,c,c2,c8,d9,f7,h,n,r,targetBad,v,x]}}};{linarith only[A,D,E,E5,F,G,I,J,K,N,U,Xh,a9,c,c2,f7,h,h3,n,r,targetBad,v]}}}};{rcases S with S|S;{rcases K with K|K;{linarith only[A,E,E5,G,I,J,K,L,U,a5,b2,c,d9,n,r,targetBad,v,x]};{rcases K1 with K1|K1;{linarith only[E,E5,G,J,K1,L,N,U,a5,c,d9,n,q,r,targetBad,v,x]};{rcases d6 with d6|d6;{linarith only[A,D,E,E5,G,I,K,K1,S,U,c,c2,d6,h,h3,n,p,q,r,targetBad,v,x]};{linarith only[A,D,E,E5,G,I,J,K,S,U,a5,c,c2,d6,h3,n,q,r,targetBad,v,x]}}}};{rcases K with K|K;{linarith only[A,E,E5,G,I,J,K,L,U,a5,b2,c,d9,n,r,targetBad,v,x]};{rcases K1 with K1|K1;{linarith only[E,E5,G,J,K1,L,N,U,a5,c,d9,n,q,r,targetBad,v,x]};{rcases c7 with c7|c7;{rcases b0 with b0|b0;{linarith only[A,D,E,E5,G,I,J,K,S,U,a9,b0,b2,c,c2,c7,d9,e7,n,r,targetBad,v]};{linarith only[A,D,E,E5,G,I,J,K,S,U,a9,b0,b2,c,c2,c7,d9,e7,n,r,targetBad,v]}};{rcases b0 with b0|b0;{rcases f5 with f5|f5;{rcases f7 with f7|f7;{linarith only[D,E,E5,G,J,K,N,S,U,a9,b0,b2,c,c0,c8,d9,f5,f7,n,r,targetBad,v]};{linarith only[E,E5,F,G,K,L,S,U,a9,b0,b2,c,c0,c7,d9,f7,h,n,p,r,targetBad,v]}};{linarith only[E,E5,F,G,K,L,S,U,a9,b0,b2,c,c0,d9,f5,h,n,p,q,r,targetBad,v]}};{rcases f7 with f7|f7;{rcases u with u|u|u;{linarith only[A,D,E5,F,K,K1,S,b0,c,d4,d9,f7,gradezero,h3,h9,r,targetBad,u]};{linarith only[E,E5,F,G,J,K,K1,S,U,a9,b0,c,c0,d9,f7,h9,n,p,q,r,targetBad,u,v]};{rcases d6 with d6|d6;{linarith only[A,D,E,E5,G,K,K1,S,U,b0,c,c2,c7,d6,f7,h,h3,n,p,r,targetBad,u,v]};{linarith only[A,D,E,E5,G,J,K,S,U,a5,b0,c,c2,c7,d6,f7,h3,n,p,r,targetBad,u,v]}}};{linarith only[A,D,E,E5,F,G,K,L,S,U,a9,b0,c,c0,c7,d9,f7,h,n,p,r,targetBad,v]}}}}}}}}}

private theorem branch62q_8 {k l s a d o z i b yy R H T w g e m π₀ yr zz y g₁ zd P rC:ℤ}
 (A:0≤ -a+2*o+i+y) (B:0≤ -e∨0≤ -g₁∧0≤ 2*d-o∨0≤ -1+g₁∧0≤ -1-2*d+o) (D:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (E:0≤ a-o-yy+R-g+zz) (E5:0≤ i-b) (F:0≤ -i+e)
 (G:0≤ yy) (I:0≤ 1-y) (J:0≤ -k∨0≤ -2+k)
 (K:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m) (K1:0≤ -l+o∨0≤ -2+l-o) (L:0≤ i)
 (L5:0≤ -1+s) (M:0≤ 1+w) (N:0≤ -s∨0≤ -4*s+π₀-4*zd∨0≤ -4*s+2*d-o-4*T)
 (S:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m) (U:0≤ 1-rC) (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (a0:0≤ z) (a1:0≤ zd) (a5:0≤ g₁)
 (a8:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀) (a9:0≤ 2*o+4*g-m) (b0:0≤ i+R-g+P∨0≤ 2+2*a-2*o+2*i+4*R-m-2*y+4*P)
 (b2:0≤ a) (b8:0≤ 1+4*T+π₀) (c:0≤ -s-T-g₁)
 (c0:0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁) (c2:0≤ 1-e) (c3:0≤ 1-i-H)
 (c7:0≤ -1-d∨0≤ d) (c8:0≤ g) (d0:0≤ -g∨0≤ -1+g)
 (d3:0≤ 1+4*R-e+π₀) (d4:0≤ -H+e) (d6:0≤ -i∨0≤ -1+i)
 (d9:0≤ a-z) (e2:0≤ m) (e7:0≤ 1+2*d-o)
 (f5:0≤ -d∨0≤ -1+d) (f7:0≤ d-P∨0≤ -2-d+P) (g4:0≤ -a+z∨0≤ -2+a-z)
 (gradezero:0≤ 7*k-3*l-6*s-d+2*o+24*i-2*R+2*H+2*w+3*P) (h:0≤ k+2*i-m) (h3:0≤ 1-z)
 (h9:0≤ y) (j9:0≤ 2*d-o∨0≤ -1-2*d+o) (k0:0≤ -2-k∨0≤ k)
 (k2:0≤ -e∨0≤ -1+e) (n:0≤ -l-2*a+o-4*R+2*g-2*yr) (p:0≤ -2*d+o)
 (p1:0≤ -o∨0≤ -1+o) (q:0≤ -d+P) (q2:0≤ -m∨0≤ -1+m)
 (r:0≤ k+3*i+T) (t:0≤ -2*l+4*i+3*m) (targetBad:12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w≤ -1)
 (u:0≤ -e∨0≤ -g∧0≤ -y∨0≤ -1+g∧0≤ -1+y) (v:0≤ w+yr-zz+rC) (x:0≤ d+P):False:=by
 rcases N with N|N|N;{linarith only[L5,N]};{rcases K with K|K;{rcases B with B|B|B;{rcases D with D|D;{rcases a8 with a8|a8;{linarith only[B,D,E,E5,F,G,K,L5,N,U,a1,a5,a8,a9,c,d9,h3,n,r,targetBad,v,x]};{linarith only[B,D,E,E5,F,G,K,L5,N,U,a1,a5,a8,a9,c,d9,n,r,targetBad,v,x]}};{rcases a8 with a8|a8;{linarith only[A,B,E,E5,F,G,I,K,L5,N,U,a1,a5,a8,c,d9,h,h3,n,r,targetBad,v,x]};{linarith only[B,D,E,E5,F,G,K,L5,N,U,a1,a5,a8,c,d4,d9,gradezero,h3,n,r,targetBad,v,x]}}};{rcases a8 with a8|a8;{linarith only[A,B,E5,I,K,L5,N,a1,a5,a8,c,c3,gradezero,h,h3,q,r,targetBad]};{linarith only[A,B,E,E5,G,I,K,L5,N,U,a1,a8,b2,c3,d4,d9,gradezero,h,n,r,targetBad,v,x]}};{linarith only[A,B,E,E5,F,G,I,K,L5,U,b2,c,c2,d9,n,r,targetBad,v,x]}};{rcases S with S|S;{rcases k0 with k0|k0;{linarith only[A,E,E5,F,G,I,U,Xh,a5,b2,c,c2,c3,d9,gradezero,k0,n,r,targetBad,v,x]};{rcases a8 with a8|a8;{rcases J with J|J;{rcases d6 with d6|d6;{linarith only[J,L5,a5,c,d6,r]};{linarith only[A,E,E5,G,I,K,N,S,U,a1,a8,d6,d9,e7,h,k0,n,q,r,targetBad,v]}};{linarith only[A,E,E5,G,I,J,K,L,N,S,U,a1,a8,d9,e7,h,n,q,r,targetBad,v]}};{rcases D with D|D;{linarith only[D,E,E5,F,G,L,L5,N,S,U,Xh,a1,a8,d9,h,n,p,q,r,targetBad,v]};{rcases J with J|J;{rcases d6 with d6|d6;{linarith only[F,J,L5,N,a1,a8,d6,h]};{linarith only[D,E,E5,F,G,K,N,S,U,a1,a8,c,d6,h,h3,k0,n,p,r,targetBad,v,x]}};{rcases g4 with g4|g4;{rcases B with B|B|B;{linarith only[B,D,E,E5,G,J,K,L,N,S,U,a1,a8,c,g4,h3,n,p,q,r,targetBad,v,x]};{linarith only[B,D,E,E5,G,J,K,L,N,S,U,a1,a8,c2,g4,h,h3,n,p,q,r,targetBad,v]};{linarith only[B,D,E,E5,G,J,K,L,S,U,c,c2,h,h3,n,r,targetBad,v,x]}};{linarith only[A,D,E,E5,G,I,K,N,S,U,a1,a5,a8,c,g4,h,n,q,r,targetBad,v,x]}}}}}};{rcases b0 with b0|b0;{rcases a8 with a8|a8;{linarith only[A,E5,I,K,L5,M,N,S,Xh,a1,a5,a8,b0,c,c3,c8,gradezero,h,h3,r,targetBad]};{rcases c0 with c0|c0;{rcases f7 with f7|f7;{rcases q2 with q2|q2;{linarith only[F,L5,N,a1,a8,c2,q2]};{linarith only[E,E5,G,K,S,U,a9,b0,c,c0,d9,f7,h,n,p,q2,r,targetBad,v]}};{linarith only[A,E,E5,G,I,K,S,U,a9,b0,c,c0,d9,e7,f7,h,n,r,targetBad,v]}};{rcases B with B|B|B;{rcases J with J|J;{linarith only[B,F,J,L5,a5,c,r]};{rcases f5 with f5|f5;{rcases D with D|D;{linarith only[D,E,E5,F,G,J,L,N,S,U,Xh,a1,a8,a9,c,c0,d9,f5,n,q,r,targetBad,v]};{linarith only[B,D,E,E5,G,J,K,L,S,U,Xh,a9,b0,c,c0,c8,d9,f5,n,r,targetBad,v]}};{linarith only[E,E5,F,G,J,K,L,S,U,a9,b0,b2,c,c0,d9,f5,h,n,p,q,r,targetBad,v]}}};{rcases D with D|D;{linarith only[B,D,E5,F,K,L5,N,S,Xh,a1,a8,c0,d4,d9,gradezero,h,q,r,targetBad]};{rcases d0 with d0|d0;{linarith only[B,E5,F,K,L5,N,S,Xh,a1,a8,c0,d0,d4,d9,gradezero,h,q,r,targetBad]};{linarith only[B,D,E,E5,G,K,L,N,S,U,a1,a8,b0,c0,c3,d0,d4,d9,gradezero,h,n,r,targetBad,v]}}};{linarith only[A,B,E,E5,F,G,I,K,S,U,Xh,a9,b0,b2,c,c0,c2,d9,n,r,targetBad,v]}}}};{rcases c0 with c0|c0;{rcases f7 with f7|f7;{rcases p1 with p1|p1;{rcases a8 with a8|a8;{linarith only[A,E5,K,L5,N,S,a1,a8,b0,c3,c8,d9,f7,gradezero,h,h3,p1,r,targetBad,x]};{rcases B with B|B|B;{linarith only[A,B,E5,F,K,L5,N,S,a1,a8,b0,c,c0,d4,d9,f7,gradezero,p1,r,targetBad,x]};{rcases q2 with q2|q2;{linarith only[F,L5,N,a1,a8,c2,q2]};{linarith only[A,B,E5,K,L5,M,N,S,a1,a8,b0,c0,d4,f7,gradezero,h,h3,p,p1,q2,r,targetBad]}};{linarith only[B,f7,p1,x]}}};{linarith only[E,E5,G,K,L,S,U,a5,b0,c,c0,c8,e7,f7,h,h3,h9,n,p1,r,targetBad,v]}};{linarith only[A,E,E5,G,I,K,L,S,U,Xh,a9,b0,c,c0,d9,f7,h,h3,n,r,targetBad,v]}};{rcases a8 with a8|a8;{rcases d6 with d6|d6;{linarith only[A,E5,I,K,L5,M,N,S,Xh,a1,a5,a8,b0,c,c8,d6,h,h3,r,targetBad]};{linarith only[E5,F,K,M,N,S,Xh,a1,a8,c3,d3,d6,e2,gradezero,h,h3,r,targetBad,x]}};{rcases D with D|D;{rcases J with J|J;{rcases d6 with d6|d6;{linarith only[F,J,L5,N,a1,a8,d6,h]};{linarith only[D,E,E5,F,G,L5,N,S,U,Xh,a1,a8,a9,b0,d6,d9,h,h9,n,p,r,targetBad,v]}};{linarith only[D,E,E5,F,G,J,K,L,N,S,U,a1,a8,a9,b0,c,c0,d9,h9,n,r,targetBad,v]}};{rcases g4 with g4|g4;{rcases f7 with f7|f7;{rcases B with B|B|B;{rcases p1 with p1|p1;{linarith only[A,B,D,E5,F,K,L5,N,S,a1,a8,b0,c,d4,d9,f7,gradezero,p1,r,targetBad,x]};{rcases d0 with d0|d0;{linarith only[E,E5,F,G,K,L,N,S,U,Xh,a1,a8,b0,d0,d9,f7,h,h9,n,p1,r,targetBad,v]};{linarith only[D,E,E5,G,K,L,N,S,U,a1,a8,b0,c,c0,d0,e7,g4,h,h3,h9,n,p1,r,targetBad,v]}}};{rcases d0 with d0|d0;{linarith only[B,E5,F,K,L5,N,S,Xh,a1,a8,c0,d0,d4,d9,gradezero,h,q,r,targetBad]};{rcases k2 with k2|k2;{linarith only[B,D,E5,K,L,N,a1,a8,d0,d4,g4,gradezero,h,h3,k2,q,r,targetBad]};{linarith only[A,B,D,E,E5,G,I,K,N,S,U,a1,a8,c0,d9,h,k2,n,p,q,r,targetBad,v,x]}}};{linarith only[B,D,E,E5,G,K,L,S,U,b0,c,c2,d9,f7,h,h3,h9,n,r,targetBad,v,x]}};{linarith only[A,D,E,E5,G,I,K,S,U,Xh,a9,b0,c,c0,c2,d9,f7,n,p,r,targetBad,v]}};{linarith only[A,D,E,E5,F,G,I,K,N,S,U,a0,a1,a8,b0,c,c0,g4,h,n,r,targetBad,v,x]}}}}}}}};{exact branch62q_7 A B D E E5 F G I J K K1 L L5 N S U Xh a5 a8 a9 b0 b2 b8 c c0 c2 c3 c7 c8 d4 d6 d9 e2 e7 f5 f7 gradezero h h3 h9 j9 k0 n p p1 q q2 r t targetBad u v x}

private theorem branch62q_9 {k l s a d o z i b yy R H T w g e m π₀ yr zz y g₁ zd P rC:ℤ}
 (A:0≤ -a+2*o+i+y) (B:0≤ -e∨0≤ -g₁∧0≤ 2*d-o∨0≤ -1+g₁∧0≤ -1-2*d+o) (D:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (E:0≤ a-o-yy+R-g+zz) (E5:0≤ i-b) (F:0≤ -i+e)
 (G:0≤ yy) (I:0≤ 1-y) (J:0≤ -k∨0≤ -2+k)
 (K:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m) (K1:0≤ -l+o∨0≤ -2+l-o) (L:0≤ i)
 (L5:0≤ -1+s) (M:0≤ 1+w) (N:0≤ -s∨0≤ -4*s+π₀-4*zd∨0≤ -4*s+2*d-o-4*T)
 (S:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m) (U:0≤ 1-rC) (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (a0:0≤ z) (a1:0≤ zd) (a4:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g)
 (a5:0≤ g₁) (a8:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀) (a9:0≤ 2*o+4*g-m)
 (b0:0≤ i+R-g+P∨0≤ 2+2*a-2*o+2*i+4*R-m-2*y+4*P) (b2:0≤ a) (b8:0≤ 1+4*T+π₀)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁) (c0:0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁) (c1:0≤ 2*a+2*i+4*R+m)
 (c2:0≤ 1-e) (c3:0≤ 1-i-H) (c7:0≤ -1-d∨0≤ d)
 (c8:0≤ g) (d0:0≤ -g∨0≤ -1+g) (d3:0≤ 1+4*R-e+π₀)
 (d4:0≤ -H+e) (d6:0≤ -i∨0≤ -1+i) (d9:0≤ a-z)
 (e2:0≤ m) (e7:0≤ 1+2*d-o) (f5:0≤ -d∨0≤ -1+d)
 (f7:0≤ d-P∨0≤ -2-d+P) (g4:0≤ -a+z∨0≤ -2+a-z) (gradezero:0≤ 7*k-3*l-6*s-d+2*o+24*i-2*R+2*H+2*w+3*P)
 (h:0≤ k+2*i-m) (h3:0≤ 1-z) (h9:0≤ y)
 (j9:0≤ 2*d-o∨0≤ -1-2*d+o) (k0:0≤ -2-k∨0≤ k) (k2:0≤ -e∨0≤ -1+e)
 (l0:0≤ -k+R-T∨0≤ -2+k-R+T) (n:0≤ -l-2*a+o-4*R+2*g-2*yr) (p:0≤ -2*d+o)
 (p1:0≤ -o∨0≤ -1+o) (q:0≤ -d+P) (q2:0≤ -m∨0≤ -1+m)
 (r:0≤ k+3*i+T) (t:0≤ -2*l+4*i+3*m) (targetBad:12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w≤ -1)
 (u:0≤ -e∨0≤ -g∧0≤ -y∨0≤ -1+g∧0≤ -1+y) (v:0≤ w+yr-zz+rC) (x:0≤ d+P):False:=by
 rcases c with c|c|c;{linarith only[L5,c]};{rcases g4 with g4|g4;{linarith only[A,E,E5,F,G,I,L5,U,Xh,a1,c,c1,c2,c3,g4,gradezero,h,h3,n,r,targetBad,v,x]};{rcases b0 with b0|b0;{rcases a8 with a8|a8;{rcases f5 with f5|f5;{rcases a4 with a4|a4;{rcases q2 with q2|q2;{rcases d6 with d6|d6;{linarith only[A,E,E5,G,I,L5,U,a1,a4,a8,b0,b8,c,c8,d3,d4,d6,e7,f5,h3,n,q2,t,targetBad,v]};{linarith only[A,E,E5,F,G,I,U,a0,a1,a4,a8,b8,c,c3,d3,d6,g4,n,q2,t,targetBad,v,x]}};{linarith only[A,E5,F,I,L,M,Xh,a1,a8,b0,c,c8,d3,f5,g4,h,q2,r,t,targetBad]}};{rcases d6 with d6|d6;{rcases q2 with q2|q2;{linarith only[A,E5,I,L5,M,a1,a4,a8,c,c8,d3,d4,d6,e7,f5,h3,q,q2,r,t,targetBad]};{linarith only[A,E5,F,I,L,M,Xh,a1,a8,b0,c,c8,d3,f5,g4,h,q2,r,t,targetBad]}};{linarith only[A,E5,F,I,L,M,Xh,a1,a4,a8,b0,c,c3,c8,d3,d6,f5,g4,gradezero,h,h3,r,t,targetBad]}}};{linarith only[E5,F,L,M,a1,a8,b0,c,c8,d3,e2,f5,h,h3,r,t,targetBad]}};{linarith only[A,E5,F,I,L,L5,M,Xh,a0,a1,a8,b0,c,c8,d3,g4,h,r,t,targetBad]}};{rcases N with N|N|N;{linarith only[L5,N]};{rcases a8 with a8|a8;{rcases J with J|J;{rcases a4 with a4|a4;{rcases f5 with f5|f5;{rcases d6 with d6|d6;{linarith only[A,I,J,L5,N,a1,a8,d6,e7,f5,h]};{linarith only[A,E5,F,I,M,Xh,a1,a4,a8,c,c3,d3,d6,g4,gradezero,h,h3,q,r,targetBad]}};{linarith only[E,E5,F,G,J,U,a1,a4,a8,c,c3,d3,d4,f5,gradezero,h,h3,n,q,r,t,targetBad,v]}};{rcases d6 with d6|d6;{rcases f5 with f5|f5;{linarith only[A,I,J,L5,N,a1,a8,d6,e7,f5,h]};{rcases l0 with l0|l0;{linarith only[E5,M,N,a1,a8,c,d6,e2,f5,h,h3,l0,q,r,t,targetBad]};{rcases u with u|u|u;{linarith only[A,I,J,a0,a4,c8,d4,d6,g4,h,t,u]};{linarith only[A,E,E5,G,L,M,N,U,a1,a8,e2,e7,f5,h,h3,l0,n,q,t,targetBad,u,v]};{linarith only[A,E5,I,J,M,a1,a4,a8,c,c2,d3,d4,d6,f5,h,h3,l0,q,t,targetBad,u]}}}};{linarith only[A,E5,F,I,Xh,a1,a4,a8,c,c3,c8,d3,d6,e7,gradezero,h,h3,r,targetBad]}}};{linarith only[A,E,E5,F,G,I,J,L,U,a1,a8,b0,c,d3,e7,h,h3,n,r,t,targetBad,v]}};{linarith only[A,E,E5,F,G,I,L,L5,N,U,Xh,a0,a1,a8,b0,c,g4,h,n,r,t,targetBad,v]}};{linarith only[A,E,E5,G,I,L5,N,U,Xh,a0,a1,b0,c,c3,g4,gradezero,h,n,r,t,targetBad,v]}}}};{exact branch62q_8 A B D E E5 F G I J K K1 L L5 M N S U Xh a0 a1 a5 a8 a9 b0 b2 b8 c c0 c2 c3 c7 c8 d0 d3 d4 d6 d9 e2 e7 f5 f7 g4 gradezero h h3 h9 j9 k0 k2 n p p1 q q2 r t targetBad u v x}

private theorem branch62q_10 {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rC:ℤ}
 (A:0≤ -a+2*o+i+y) (B:0≤ -e∨0≤ -g₁∧0≤ 2*d-o∨0≤ -1+g₁∧0≤ -1-2*d+o) (C:0≤ yr-uu∨0≤ yr-zz)
 (D:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁) (E:0≤ a-o-yy+R-g+zz) (E5:0≤ i-b)
 (F:0≤ -i+e) (G:0≤ yy) (I:0≤ 1-y)
 (J:0≤ -k∨0≤ -2+k) (K:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m) (K1:0≤ -l+o∨0≤ -2+l-o)
 (L:0≤ i) (L5:0≤ -s∨0≤ -1+s) (M:0≤ 1+w)
 (N:0≤ -s∨0≤ -4*s+π₀-4*zd∨0≤ -4*s+2*d-o-4*T) (S:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m) (U:0≤ 1-rC)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P) (a0:0≤ z) (a1:0≤ zd)
 (a4:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g) (a5:0≤ g₁) (a8:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (a9:0≤ 2*o+4*g-m) (b0:0≤ i+R-g+P∨0≤ 2+2*a-2*o+2*i+4*R-m-2*y+4*P) (b1:0≤ -k+2*a+4*R-4*H+2*xr)
 (b2:0≤ a) (b3:0≤ a-o+2*R-T-2*g+uu) (b8:0≤ 1+4*T+π₀)
 (b9:0≤ -xr+yr∨0≤ yr) (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁) (c0:0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (c1:0≤ 2*a+2*i+4*R+m) (c2:0≤ 1-e) (c3:0≤ 1-i-H)
 (c6:0≤ w+rA) (c7:0≤ -1-d∨0≤ d) (c8:0≤ g)
 (d0:0≤ -g∨0≤ -1+g) (d2:0≤ 1-rA) (d3:0≤ 1+4*R-e+π₀)
 (d4:0≤ -H+e) (d6:0≤ -i∨0≤ -1+i) (d9:0≤ a-z)
 (e2:0≤ m) (e7:0≤ 1+2*d-o) (f5:0≤ -d∨0≤ -1+d)
 (f7:0≤ d-P∨0≤ -2-d+P) (g4:0≤ -a+z∨0≤ -2+a-z) (gradezero:0≤ 7*k-3*l-6*s-d+2*o+24*i-2*R+2*H+2*w+3*P)
 (h:0≤ k+2*i-m) (h3:0≤ 1-z) (h9:0≤ y)
 (j9:0≤ 2*d-o∨0≤ -1-2*d+o) (k0:0≤ -2-k∨0≤ k) (k2:0≤ -e∨0≤ -1+e)
 (l0:0≤ -k+R-T∨0≤ -2+k-R+T) (l8:0≤ -4-k-2*o-2*R+2*rA∨0≤ k+2*o+2*R-2*rA) (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (p:0≤ -2*d+o) (p1:0≤ -o∨0≤ -1+o) (q:0≤ -d+P)
 (q2:0≤ -m∨0≤ -1+m) (r:0≤ k+3*i+T) (t:0≤ -2*l+4*i+3*m)
 (targetBad:12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w≤ -1) (u:0≤ -e∨0≤ -g∧0≤ -y∨0≤ -1+g∧0≤ -1+y) (v:0≤ w+yr-zz+rC)
 (x:0≤ d+P):False:=by
 rcases L5 with L5|L5;{rcases b9 with b9|b9;{rcases c7 with c7|c7;{linarith only[A,E,E5,G,I,L5,U,Xh,b2,c7,e2,e7,h,h3,n,r,targetBad,v,x]};{rcases C with C|C;{linarith only[C,E,E5,G,L,L5,U,Xh,b1,b3,b9,c7,d9,e2,gradezero,h,n,q,r,targetBad,v]};{rcases l8 with l8|l8;{linarith only[A,E5,I,L5,Xh,c1,c3,c7,d2,e2,gradezero,h,h3,l8,p,q,r,targetBad]};{linarith only[C,E,E5,G,L,L5,c6,d9,e2,h,l8,n,r,t,targetBad,x]}}}};{rcases d6 with d6|d6;{rcases C with C|C;{rcases l8 with l8|l8;{linarith only[A,I,c1,d2,d6,e2,h,l8]};{linarith only[C,E5,L,L5,b2,b3,b9,c6,c8,d9,e2,h,l8,n,r,targetBad,x]}};{rcases l8 with l8|l8;{linarith only[A,I,c1,d2,d6,e2,h,l8]};{linarith only[C,E,E5,G,L,L5,c6,d9,e2,h,l8,n,r,t,targetBad,x]}}};{linarith only[A,E,E5,G,I,L5,U,b2,d6,d9,e2,h,n,r,t,targetBad,v,x]}}};{exact branch62q_9 A B D E E5 F G I J K K1 L L5 M N S U Xh a0 a1 a4 a5 a8 a9 b0 b2 b8 c c0 c1 c2 c3 c7 c8 d0 d3 d4 d6 d9 e2 e7 f5 f7 g4 gradezero h h3 h9 j9 k0 k2 l0 n p p1 q q2 r t targetBad u v x}

private theorem tree62q {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB rC rD rE:ℤ}
 (A:0≤ -a+2*o+i+y) (A7:0≤ -2-l-d+o+P∨0≤ l+d-o-P) (B:0≤ -e∨0≤ -g₁∧0≤ 2*d-o∨0≤ -1+g₁∧0≤ -1-2*d+o)
 (C:0≤ yr-uu∨0≤ yr-zz) (D:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁) (E:0≤ a-o-yy+R-g+zz)
 (E5:0≤ i-b) (F:0≤ -i+e) (G:0≤ yy)
 (I:0≤ 1-y) (J:0≤ -k∨0≤ -2+k) (K:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (K1:0≤ -l+o∨0≤ -2+l-o) (L:0≤ i) (L5:0≤ -s∨0≤ -1+s)
 (M:0≤ 1+w) (N:0≤ -s∨0≤ -4*s+π₀-4*zd∨0≤ -4*s+2*d-o-4*T) (P7:0≤ -k-2*d-R-T∨0≤ -2+k+2*d+R+T)
 (P9:0≤ 1-g∨0≤ -2+g) (Q9:0≤ -4-k+2*d-2*z+2*P+2*rB∨0≤ k-2*d+2*z-2*P-2*rB) (S:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (U:0≤ 1-rC) (W:0≤ 1-rB) (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (a0:0≤ z) (a1:0≤ zd) (a4:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g)
 (a5:0≤ g₁) (a7:0≤ k-2*a-4*R+4*H-2*xr) (a8:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (a9:0≤ 2*o+4*g-m) (b0:0≤ i+R-g+P∨0≤ 2+2*a-2*o+2*i+4*R-m-2*y+4*P) (b1:0≤ -k+2*a+4*R-4*H+2*xr)
 (b2:0≤ a) (b3:0≤ a-o+2*R-T-2*g+uu) (b8:0≤ 1+4*T+π₀)
 (b9:0≤ -xr+yr∨0≤ yr) (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁) (c0:0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (c1:0≤ 2*a+2*i+4*R+m) (c2:0≤ 1-e) (c3:0≤ 1-i-H)
 (c6:0≤ w+rA) (c7:0≤ -1-d∨0≤ d) (c8:0≤ g)
 (d0:0≤ -g∨0≤ -1+g) (d2:0≤ 1-rA) (d3:0≤ 1+4*R-e+π₀)
 (d4:0≤ -H+e) (d6:0≤ -i∨0≤ -1+i) (d9:0≤ a-z)
 (e2:0≤ m) (e5:0≤ rB) (e7:0≤ 1+2*d-o)
 (f5:0≤ -d∨0≤ -1+d) (f7:0≤ d-P∨0≤ -2-d+P) (g4:0≤ -a+z∨0≤ -2+a-z)
 (g8:0≤ -1-R∨0≤ R) (gradezero:0≤ 7*k-3*l-6*s-d+2*o+24*i-2*R+2*H+2*w+3*P) (h:0≤ k+2*i-m)
 (h3:0≤ 1-z) (h9:0≤ y) (j4:0≤ -g₁∨0≤ -1+g₁)
 (j9:0≤ 2*d-o∨0≤ -1-2*d+o) (k0:0≤ -2-k∨0≤ k) (k2:0≤ -e∨0≤ -1+e)
 (k4:0≤ rA) (l0:0≤ -k+R-T∨0≤ -2+k-R+T) (l8:0≤ -4-k-2*o-2*R+2*rA∨0≤ k+2*o+2*R-2*rA)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr) (p:0≤ -2*d+o) (p0:0≤ -R-g₁∨0≤ -1+R+g₁)
 (p1:0≤ -o∨0≤ -1+o) (p9:0≤ -R∨0≤ -1+R) (q:0≤ -d+P)
 (q2:0≤ -m∨0≤ -1+m) (r:0≤ k+3*i+T) (t:0≤ -2*l+4*i+3*m)
 (t7:0≤ -g+g₁∨0≤ -1+g-g₁) (u:0≤ -e∨0≤ -g∧0≤ -y∨0≤ -1+g∧0≤ -1+y) (u5:0≤ -2-d-2*R-P∨0≤ d+2*R+P)
 (v:0≤ w+yr+rB∨0≤ w+yr-zz+rC) (w6:0≤ -d+2*g₁-P∨0≤ -2+d-2*g₁+P) (x:0≤ d+P):0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w:=by
 by_contra! bad
 have targetBad:12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w≤ -1:=by clear * - bad;omega
 rcases v with v|v;{exact branch62q_6 A A7 B C D E E5 F G I J K K1 L L5 M P7 P9 Q9 S W Xh a0 a1 a4 a5 a7 a8 a9 b0 b1 b2 b3 b8 c c0 c1 c2 c3 c6 c7 c8 d0 d2 d3 d4 d6 d9 e2 e5 e7 f5 f7 g4 g8 gradezero h h3 h9 j4 j9 k0 k2 k4 l8 n p p0 p1 p9 q q2 r t t7 targetBad u u5 v w6 x};{exact branch62q_10 A B C D E E5 F G I J K K1 L L5 M N S U Xh a0 a1 a4 a5 a8 a9 b0 b1 b2 b3 b8 b9 c c0 c1 c2 c3 c6 c7 c8 d0 d2 d3 d4 d6 d9 e2 e7 f5 f7 g4 gradezero h h3 h9 j9 k0 k2 l0 l8 n p p1 q q2 r t targetBad u v x}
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
 refine tree62q (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (y:=y) (g₁:=g₁) (zd:=zd) (P:=P) (rA:=((xr+uu)%2)) (rB:=((xr)%2)) (rC:=((-yy+g)%2)) (rD:=((yr)%2)) (rE:=((-yy+g+xr+yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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

private theorem branch62r_0 {k l s a d o z i b yy R H T v g e m π₀ xr yr zz y g₁ zd P rA rB rC:ℤ}
 (E:0≤ -e∨0≤ -g₁∧0≤ 2*d-o∨0≤ -1+g₁∧0≤ -1-2*d+o) (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P) (K:0≤ 1+yy+v-g+zz)
 (L:0≤ 1+4*T+π₀) (M:0≤ i) (N:0≤ 1-z)
 (Q:0≤ k+2*i-m) (S:0≤ -g∧0≤ -y) (U:0≤ -i+e)
 (W:0≤ 1-i-H) (a0:0≤ a) (a1:0≤ zd)
 (a3:0≤ -2*l+4*i+3*m) (a5:0≤ -b∨0≤ -a∨0≤ -2+a∨0≤ 1+k∨0≤ R) (a7:0≤ k+2*i)
 (a9:0≤ 2*o+4*g-m) (b0:0≤ g₁) (b1:0≤ -a+2*o+i+y)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr) (b3:0≤ g) (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b8:0≤ 2*a+2*i+4*R+m) (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁) (c0:0≤ 1+yy+v-g+xr-yr+zz)
 (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m) (c2:0≤ -d) (c3:0≤ -g)
 (c9:0≤ yy+v-g+zz+rB) (d0:0≤ 1-e) (d2:0≤ yy+v-g+rA)
 (d4:0≤ m) (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀) (d9:0≤ -H+e)
 (e0:0≤ 1-rB) (e1:0≤ d) (e2:0≤ 1+2*d-o)
 (e5:0≤ -m∨0≤ -1+m) (e9:0≤ yy+g-rA) (f6:0≤ -k-2*i∨0≤ -2+k+2*i)
 (gradeone:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*v+4*yy) (gradezero:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+4*yy-R+2*v+P) (h:0≤ i-b)
 (h0:0≤ yy+v-g+xr-yr+zz+rC) (h1:0≤ rB) (h3:0≤ -4-k+2*o+2*R∨0≤ k-2*o-2*R)
 (j:0≤ a-z) (j1:0≤ -i∨0≤ -1+i) (k6:0≤ -yr-rC)
 (l0:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g) (n:0≤ yy) (n4:0≤ -k-2*a+4*d-2*rB∨0≤ -4+k+2*a-4*d+2*rB)
 (p:0≤ k+3*i+T) (p7:0≤ rC) (q:0≤ 1+yy+v-g)
 (r:0≤ -a+o+yy-R+g-zz) (s3:0≤ 1+4*R-e+π₀) (t:0≤ -k+2*o+2*R)
 (targetBad:83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v≤ -1) (u:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m) (w:0≤ -2*d+o)
 (x:0≤ -d+P):False:=by
 rcases d6 with d6|d6;{rcases u with u|u;{rcases j1 with j1|j1;{rcases h3 with h3|h3;{rcases c with c|c|c;{rcases n4 with n4|n4;{linarith only[F,M,Q,a0,a3,c,c2,c9,d2,d4,e9,h,h3,j,j1,n4,p,r,targetBad]};{linarith only[F,K,M,Q,a3,c,d2,d4,e0,e1,e9,h,h3,j,j1,n4,p,r,targetBad]}};{linarith only[F,M,Q,a1,a3,c,c2,d2,d4,e1,e2,e9,h,h3,j,j1,p,targetBad]};{rcases n4 with n4|n4;{linarith only[F,Q,a0,a3,a9,b0,c,c2,c3,c9,d2,e9,h,h1,j,j1,n4,p,r,targetBad]};{rcases e5 with e5|e5;{linarith only[F,K,L,M,a3,b0,c,d2,d6,e0,e1,e5,e9,h,h3,j,j1,n4,p,r,targetBad]};{linarith only[c2,c3,e2,e5,u]}}}};{rcases c with c|c|c;{linarith only[L,M,Q,S,a0,a3,b1,c,d2,d4,d6,e1,e9,gradezero,h,h3,j,j1,targetBad]};{rcases f6 with f6|f6;{linarith only[F,M,Q,S,a1,a3,b1,b2,b3,c,d2,e1,e9,f6,h,h3,j,j1,k6,p,p7,targetBad]};{linarith only[F,M,N,S,a1,a3,b1,b2,b3,c,c2,c3,d2,e1,e2,e9,f6,h,h3,j1,k6,p,p7,targetBad,u]}};{rcases f6 with f6|f6;{linarith only[M,Q,a3,a9,b0,c,c3,d2,e1,e9,f6,h,h3,j,j1,p,targetBad,x]};{linarith only[L,M,N,S,a3,b0,b1,c,c2,c3,d2,d6,e2,e9,f6,h,h3,j1,targetBad,u,x]}}}};{rcases e5 with e5|e5;{rcases l0 with l0|l0;{rcases c with c|c|c;{linarith only[Q,W,a0,a3,a9,c,c3,d2,d4,e1,e9,gradeone,h,j,j1,l0,p,targetBad]};{rcases a5 with a5|a5|a5|a5|a5;{linarith only[N,Q,U,a1,a3,a5,a9,c,c3,d2,d4,d6,e1,e9,j,j1,p,s3,targetBad,x]};{linarith only[Q,a1,a3,a5,a9,b8,c,c3,d2,d4,e1,e9,h,j,j1,p,targetBad,x]};{linarith only[L,N,U,W,a1,a3,a5,c,d2,d6,e1,e5,e9,h,j1,l0,s3,t,targetBad,x]};{linarith only[L,N,U,a0,a1,a3,a5,c,d2,d6,e1,e5,e9,h,j1,s3,t,targetBad,x]};{linarith only[L,N,Q,a1,a3,a5,a9,c,c3,d2,d4,d6,e1,e9,h,j,j1,targetBad,x]}};{rcases c1 with c1|c1|c1;{linarith only[L,W,a0,a3,b0,c,c1,d2,d6,e1,e5,e9,j,j1,l0,p,t,targetBad,x]};{rcases a5 with a5|a5|a5|a5|a5;{linarith only[L,N,W,a3,a5,a9,b0,c,c1,c3,d2,d6,e1,e5,e9,j1,l0,p,targetBad,x]};{linarith only[a5,c1]};{linarith only[L,N,S,U,W,a3,a5,b0,b1,c,d2,d6,e1,e5,e9,h,j1,l0,s3,targetBad,x]};{linarith only[L,N,S,W,a3,a5,b0,b1,c,c1,d2,d6,e1,e5,e9,h,j1,l0,targetBad,x]};{linarith only[L,N,S,W,a3,a5,b0,b1,c,c1,d2,d6,e1,e5,e9,h,j1,l0,targetBad,x]}};{linarith only[L,N,S,U,W,a0,a3,b0,b1,c,c1,d0,d2,d4,d6,e1,e9,h,l0,targetBad,x]}}};{rcases c with c|c|c;{linarith only[K,L,N,Q,a0,a3,b3,c,d4,d6,e1,gradeone,h,j1,n,q,r,targetBad]};{rcases a5 with a5|a5|a5|a5|a5;{linarith only[N,Q,U,a1,a3,a5,a9,c,c3,d2,d4,d6,e1,e9,j,j1,p,s3,targetBad,x]};{linarith only[Q,a1,a3,a5,a9,b8,c,c3,d2,d4,e1,e9,h,j,j1,p,targetBad,x]};{linarith only[N,S,U,W,a1,a3,a5,b1,b3,c,d2,d6,e1,e5,e9,h,j1,l0,p,s3,targetBad,x]};{linarith only[N,S,U,a0,a1,a3,a5,b1,c,d2,d6,e1,e5,e9,h,j1,p,s3,targetBad,x]};{linarith only[Q,a1,a3,a5,a9,c,c3,d2,d4,e1,e9,h,j,j1,p,targetBad,x]}};{rcases c1 with c1|c1|c1;{linarith only[K,L,a0,a3,a9,b0,c,c1,c3,d2,d6,e1,e5,e9,j,j1,p,r,targetBad,x]};{rcases f6 with f6|f6;{rcases n4 with n4|n4;{rcases a5 with a5|a5|a5|a5|a5;{linarith only[N,U,W,a3,a5,b0,b3,c,c1,c2,c9,d6,e5,f6,j1,l0,n4,p,r,s3,targetBad,x]};{linarith only[a5,c1]};{linarith only[N,U,W,a3,a5,b0,b3,c,c2,c9,d0,d6,e5,f6,h,l0,n4,p,r,s3,targetBad,x]};{linarith only[a5,f6,j1]};{rcases h3 with h3|h3;{linarith only[N,W,a3,b0,b3,c,c1,c2,c9,e5,f6,h,h3,j1,l0,n4,p,r,targetBad,x]};{linarith only[S,a5,b1,c1,f6,h3,j1]}}};{linarith only[S,W,a3,b1,b3,e0,e1,e5,f6,j1,l0,n4]}};{linarith only[K,L,N,U,a3,b0,b3,c,c1,d0,d6,e1,e5,f6,gradeone,h,n,q,r,targetBad]}};{linarith only[K,L,N,U,a3,b0,b3,c,c1,d0,d4,d6,e1,gradeone,h,j,n,q,r,targetBad]}}}};{linarith only[c2,c3,e2,e5,u]}}};{rcases E with E|E|E;{rcases c with c|c|c;{linarith only[F,M,Q,a0,a3,a9,c,c3,d2,d4,e1,e9,h,j,p,targetBad,u]};{rcases l0 with l0|l0;{linarith only[E,F,Q,S,U,a1,a3,b1,b3,c,d2,d9,e1,e9,h,j,l0,p,t,targetBad,u]};{rcases f6 with f6|f6;{linarith only[E,F,Q,S,U,a1,a3,b1,b3,c,d2,d9,e1,e9,f6,h,j,l0,p,targetBad,u]};{linarith only[E,F,N,Q,S,U,a1,a3,a9,b1,b3,c,d2,e1,e9,f6,h,p,targetBad,u]}}};{rcases f6 with f6|f6;{linarith only[E,L,M,Q,U,a0,a3,a7,b0,c,c3,d2,d6,e1,e9,f6,h,j,p,t,targetBad,u,x]};{linarith only[E,L,U,a0,a3,b0,c,c2,c3,d2,d6,e2,e9,f6,h,j,t,targetBad,u,x]}}};{rcases c with c|c|c;{linarith only[E,M,a0,a3,a7,a9,c,c2,c3,d2,e9,gradeone,h,j,p,targetBad,u]};{rcases j1 with j1|j1;{linarith only[E,S,a1,a3,a7,a9,b1,c,c2,c3,d2,e9,gradeone,h,j,j1,p,targetBad,u]};{rcases a5 with a5|a5|a5|a5|a5;{linarith only[N,Q,S,a1,a3,a5,b1,b3,c,d2,d4,e1,e9,j1,p,targetBad,u,w,x]};{linarith only[E,a1,a3,a5,a7,a9,c,c2,c3,d2,e9,gradeone,h,j,j1,p,targetBad,u]};{linarith only[E,S,U,a5,b1,c2,d0]};{linarith only[E,N,S,U,a1,a3,a5,a9,b1,c,c2,c3,d0,d2,e9,h,j1,p,targetBad,u,x]};{linarith only[E,Q,a1,a3,a5,a7,a9,c,c2,c3,d2,d4,e1,e9,gradeone,h,j,j1,p,targetBad,u,w,x]}}};{rcases c1 with c1|c1|c1;{linarith only[E,a0,a3,a9,b0,c,c1,c2,c3,d2,e9,h,j,p,t,targetBad,u,x]};{rcases a5 with a5|a5|a5|a5|a5;{linarith only[E,L,N,S,a3,a5,a9,b0,b1,c,c1,c2,c3,d2,d6,e9,p,targetBad,u,x]};{linarith only[a5,c1]};{linarith only[E,S,U,a5,b1,c2,d0]};{linarith only[E,L,N,S,a3,a5,a9,b0,b1,c,c1,c2,c3,d2,d6,e9,h,targetBad,u,x]};{linarith only[E,S,a5,b1,c1,c2,c3,d4,u]}};{linarith only[L,N,U,a0,a3,b0,c,c1,c3,d0,d2,d4,d6,e1,e9,h,targetBad,u,w,x]}}};{rcases c with c|c|c;{linarith only[E,F,L,M,Q,a0,a3,c,c3,d2,d4,d6,e1,e9,h,j,targetBad,u]};{rcases j1 with j1|j1;{linarith only[E,F,N,Q,S,a1,a3,b1,b3,c,d2,d4,e1,e9,h,j1,p,targetBad,u]};{rcases e5 with e5|e5;{linarith only[E,F,N,Q,S,W,a1,a3,b1,b2,b3,b7,c,e1,e5,h,h0,j1,k6,p,r,targetBad,u]};{linarith only[E,N,Q,S,U,a1,a3,b1,b3,c,d0,d2,e1,e5,e9,h,p,targetBad,u,x]}}};{linarith only[E,L,U,a0,a3,a9,c,c2,c3,d0,d2,d6,e2,e9,h,j,p,targetBad,u,x]}}}};{rcases n4 with n4|n4;{rcases c with c|c|c;{linarith only[L,M,Q,U,a0,a3,a9,c,c3,c9,d2,d4,d6,e1,e9,h,j,n4,r,targetBad,x]};{rcases j1 with j1|j1;{linarith only[F,Q,S,a1,a3,b1,b2,b3,c,c2,c9,d2,d4,e9,h,j,j1,k6,n4,p,p7,r,targetBad]};{rcases a5 with a5|a5|a5|a5|a5;{linarith only[Q,U,a1,a3,a5,b8,c,c2,c9,d4,d6,e2,j,j1,n4,p,r,s3,targetBad,x]};{linarith only[Q,a1,a3,a5,a9,b2,c,c3,d2,d4,e1,e9,h,j,j1,k6,p,p7,targetBad,x]};{linarith only[Q,U,a5,c2,d0,d4,h1,n4]};{linarith only[L,Q,U,a1,a3,a5,a9,b2,c,c2,c3,d2,d6,e9,h,h1,j,j1,k6,n4,p7,targetBad,x]};{linarith only[L,Q,U,a1,a3,a5,a9,c,c3,d2,d4,d6,e1,e9,h,j,j1,targetBad,x]}}};{rcases c1 with c1|c1|c1;{rcases E with E|E|E;{linarith only[E,Q,U,a0,a3,b0,c,c1,c2,c9,d2,e9,gradezero,h1,j,n4,p,r,targetBad]};{linarith only[E,L,U,a0,a3,a9,b0,c,c1,c2,c3,c9,d2,d6,e9,gradezero,h1,j,n4,p,r,targetBad]};{linarith only[E,U,a0,a3,a9,c,c1,c2,c3,c9,d0,d2,e2,e9,gradezero,h1,j,n4,p,r,targetBad]}};{rcases l0 with l0|l0;{linarith only[Q,U,W,c1,c2,d0,d6,h1,l0,n4,s3]};{rcases h3 with h3|h3;{linarith only[L,Q,U,W,a3,b0,b3,c,c1,c2,c9,d0,d6,h,h1,h3,j,l0,n4,r,targetBad,x]};{linarith only[Q,U,a9,c1,c2,c3,d0,d6,h1,h3,n4,s3]}}};{linarith only[F,L,U,a0,a3,a9,b0,c,c1,c2,c3,c9,d0,d2,d6,e9,h,h1,j,n4,r,targetBad]}}};{rcases c with c|c|c;{linarith only[F,K,M,N,Q,S,a3,b1,c,d2,d4,e0,e1,e9,h,n4,p,r,targetBad]};{rcases j1 with j1|j1;{rcases l0 with l0|l0;{rcases e5 with e5|e5;{linarith only[M,Q,S,a1,a3,b1,c,d2,d6,d9,e0,e1,e5,e9,h,j,j1,l0,n4,p,s3,targetBad,x]};{linarith only[F,M,N,Q,a1,a3,b2,b3,c,c2,d2,e2,e5,e9,h,j1,k6,p,p7,t,targetBad]}};{rcases e5 with e5|e5;{rcases E with E|E|E;{linarith only[E,F,L,M,N,Q,S,a0,a1,a3,b1,b3,c,c3,d2,d6,d9,e0,e1,e5,e9,h,j,j1,l0,n4,p,s3,targetBad,x]};{linarith only[E,F,L,M,N,Q,S,a1,a3,b1,b3,c,c2,c3,d2,d4,d6,d9,e0,e1,e5,e9,h,j,j1,l0,n4,p,s3,targetBad,x]};{linarith only[E,F,M,N,Q,a1,a3,b3,c,c3,d2,d4,d6,d9,e0,e1,e5,e9,h,j1,l0,n4,p,s3,targetBad,x]}};{linarith only[F,M,N,Q,a0,a1,a3,c,c2,d2,e2,e5,e9,h,j1,p,t,targetBad]}}};{linarith only[F,N,Q,U,a1,a3,b2,b3,c,d2,d6,e0,e1,e9,h,j1,k6,n4,p,p7,s3,t,targetBad]}};{rcases E with E|E|E;{rcases u with u|u;{rcases e5 with e5|e5;{linarith only[E,L,S,U,a3,b0,b1,b2,b3,b7,c,c0,d2,d6,d9,e0,e1,e5,e9,h,j,n4,p,r,targetBad,x]};{linarith only[c2,c3,e2,e5,u]}};{rcases f6 with f6|f6;{linarith only[E,Q,U,a0,a3,a9,b0,c,c3,d2,e1,e9,f6,h,j,p,targetBad,u,x]};{linarith only[E,L,N,U,a0,a3,b0,c,c2,c3,d2,d6,e2,e9,f6,h,t,targetBad,u,x]}}};{linarith only[E,K,L,S,U,a3,a9,b0,b1,c,c2,c3,d0,d2,d6,e0,e9,h,j,n4,r,targetBad,x]};{linarith only[E,F,K,L,N,Q,U,a3,a9,c,c2,c3,d2,d6,e0,e2,e9,h,j,n4,r,targetBad]}}}}

private theorem branch62r_1 {k l s a d o z i b yy R H T v g e m π₀ xr yr zz y g₁ zd P rA rB rC:ℤ}
 (E:0≤ -e∨0≤ -g₁∧0≤ 2*d-o∨0≤ -1+g₁∧0≤ -1-2*d+o) (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P) (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (K:0≤ 1+yy+v-g+zz) (L:0≤ 1+4*T+π₀) (M:0≤ i)
 (N:0≤ 1-z) (Q:0≤ k+2*i-m) (S:0≤ -g∧0≤ -y)
 (U:0≤ -i+e) (V:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m) (W:0≤ 1-i-H)
 (a0:0≤ a) (a1:0≤ zd) (a3:0≤ -2*l+4*i+3*m)
 (a5:0≤ -b∨0≤ -a∨0≤ -2+a∨0≤ 1+k∨0≤ R) (a7:0≤ k+2*i) (a9:0≤ 2*o+4*g-m)
 (b0:0≤ g₁) (b1:0≤ -a+2*o+i+y) (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (b3:0≤ g) (b4:0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁) (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b8:0≤ 2*a+2*i+4*R+m) (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁) (c0:0≤ 1+yy+v-g+xr-yr+zz)
 (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m) (c2:0≤ -d∨0≤ -1+d) (c3:0≤ -g)
 (c9:0≤ yy+v-g+zz+rB) (d0:0≤ 1-e) (d2:0≤ yy+v-g+rA)
 (d4:0≤ m) (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀) (d9:0≤ -H+e)
 (e0:0≤ 1-rB) (e1:0≤ d) (e2:0≤ 1+2*d-o)
 (e5:0≤ -m∨0≤ -1+m) (e9:0≤ yy+g-rA) (f6:0≤ -k-2*i∨0≤ -2+k+2*i)
 (gradeone:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*v+4*yy) (gradezero:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+4*yy-R+2*v+P) (h:0≤ i-b)
 (h0:0≤ yy+v-g+xr-yr+zz+rC) (h1:0≤ rB) (h3:0≤ -4-k+2*o+2*R∨0≤ k-2*o-2*R)
 (j:0≤ a-z) (j1:0≤ -i∨0≤ -1+i) (k6:0≤ -yr-rC)
 (l0:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g) (n:0≤ yy) (n4:0≤ -k-2*a+4*d-2*rB∨0≤ -4+k+2*a-4*d+2*rB)
 (p:0≤ k+3*i+T) (p7:0≤ rC) (q:0≤ 1+yy+v-g)
 (r:0≤ -a+o+yy-R+g-zz) (s3:0≤ 1+4*R-e+π₀) (t:0≤ -k+2*o+2*R)
 (targetBad:83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v≤ -1) (u:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m) (w:0≤ -2*d+o)
 (x:0≤ -d+P):False:=by
 rcases c2 with c2|c2;{exact branch62r_0 E F K L M N Q S U W a0 a1 a3 a5 a7 a9 b0 b1 b2 b3 b7 b8 c c0 c1 c2 c3 c9 d0 d2 d4 d6 d9 e0 e1 e2 e5 e9 f6 gradeone gradezero h h0 h1 h3 j j1 k6 l0 n n4 p p7 q r s3 t targetBad u w x};{rcases u with u|u;{rcases c with c|c|c;{linarith only[K,M,Q,a0,a3,c,c2,d2,d4,e9,gradezero,h,j,p,r,targetBad]};{rcases d6 with d6|d6;{linarith only[M,N,Q,U,a1,a3,c,c2,d2,d4,d6,e9,h,j,p,s3,targetBad,w,x]};{linarith only[M,N,Q,U,a1,a3,b8,c,c2,d2,d6,e9,h,j,p,s3,targetBad,w,x]}};{rcases f6 with f6|f6;{linarith only[Q,U,W,a0,a3,b0,b2,b3,b7,c,c0,c2,d0,d2,e9,f6,h,j,p,r,targetBad,w,x]};{rcases d6 with d6|d6;{linarith only[K,L,N,Q,U,a3,b0,c,c2,d0,d2,d6,e9,f6,gradeone,h,j,r,targetBad]};{rcases I with I|I|I;{rcases V with V|V;{linarith only[I,K,L,M,U,V,a0,b0,c,c2,c3,d2,d6,e2,e9,j,p,r,targetBad,u,x]};{linarith only[I,K,L,M,U,V,a0,b0,c,c2,c3,d2,d6,e2,e9,j,p,r,targetBad,u,x]}};{linarith only[I,K,L,N,Q,U,a0,a3,b0,c,c2,d0,d2,d6,e9,f6,gradeone,h,j,r,targetBad]};{rcases V with V|V;{linarith only[I,K,L,U,V,a0,a3,b0,c,c3,d0,d2,d6,e2,e9,h,j,r,targetBad,u,x]};{linarith only[I,K,L,U,V,a0,b0,c,c2,c3,d0,d2,d6,e2,e9,h,j,r,targetBad,u,x]}}}}}};{rcases c with c|c|c;{linarith only[M,N,Q,a0,a3,c,c2,c3,d2,d4,e9,h,p,targetBad,u,w,x]};{linarith only[N,Q,S,U,a1,a3,b1,b3,c,c2,d0,d2,d4,e9,h,p,targetBad,u,w,x]};{rcases d6 with d6|d6;{linarith only[L,N,Q,U,a3,b0,c,c2,c3,d0,d2,d6,e9,h,j,p,targetBad,u,w,x]};{rcases V with V|V;{linarith only[L,Q,U,V,a0,b0,b2,c,c2,c3,d0,d2,d6,e9,h,j,k6,p7,targetBad,u,w,x]};{rcases f6 with f6|f6;{linarith only[Q,U,V,a0,b0,b3,c,c2,d0,d2,e9,f6,h,j,p,targetBad,u,w,x]};{rcases b4 with b4|b4;{linarith only[L,N,U,V,b3,b4,c,c2,d0,d2,d6,e9,h,j,p,t,targetBad,u,w,x]};{rcases I with I|I|I;{linarith only[I,L,U,V,a0,b4,c,c2,c3,d2,d6,e9,h,j,p,t,targetBad,u,w,x]};{linarith only[I,L,U,V,a0,b4,c,c2,c3,d2,d6,e9,f6,h,j,p,targetBad,u,w,x]};{linarith only[I,L,M,U,V,a0,a9,b4,c,c2,c3,d2,d6,e9,h,j,targetBad,u,w,x]}}}}}}}}

private theorem branch62r_2 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (E:0≤ -e∨0≤ -g₁∧0≤ 2*d-o∨0≤ -1+g₁∧0≤ -1-2*d+o) (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P) (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (K:0≤ 1+yy+v-g+zz) (L:0≤ 1+4*T+π₀) (M:0≤ i)
 (N:0≤ 1-z) (Q:0≤ k+2*i-m) (S:0≤ -e∨0≤ -g∧0≤ -y∨0≤ -1+g∧0≤ -1+y)
 (U:0≤ -i+e) (V:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m) (W:0≤ 1-i-H)
 (a0:0≤ a) (a1:0≤ zd) (a2:0≤ uu-zz∨0≤ -yr+uu)
 (a3:0≤ -2*l+4*i+3*m) (a5:0≤ -b∨0≤ -a∨0≤ -2+a∨0≤ 1+k∨0≤ R) (a7:0≤ k+2*i)
 (a8:0≤ -a+o-2*R+T+2*g-uu) (a9:0≤ 2*o+4*g-m) (b0:0≤ g₁)
 (b1:0≤ -a+2*o+i+y) (b2:0≤ l+2*a-o+4*R-2*g+2*yr) (b3:0≤ g)
 (b4:0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁) (b7:0≤ k-2*a-4*R+4*H-2*xr) (b8:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁) (c0:0≤ 1+yy+v-g+xr-yr+zz) (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m)
 (c2:0≤ -d∨0≤ -1+d) (c3:0≤ -g) (c8:0≤ a-o-yy+R-g+zz)
 (c9:0≤ yy+v-g+zz+rB) (d0:0≤ 1-e) (d2:0≤ yy+v-g+rA)
 (d4:0≤ m) (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀) (d9:0≤ -H+e)
 (e0:0≤ 1-rB) (e1:0≤ d) (e2:0≤ 1+2*d-o)
 (e5:0≤ -m∨0≤ -1+m) (e9:0≤ yy+g-rA) (f6:0≤ -k-2*i∨0≤ -2+k+2*i)
 (gradeone:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*v+4*yy) (gradezero:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+4*yy-R+2*v+P) (h:0≤ i-b)
 (h0:0≤ yy+v-g+xr-yr+zz+rC) (h1:0≤ rB) (h3:0≤ -4-k+2*o+2*R∨0≤ k-2*o-2*R)
 (j:0≤ a-z) (j1:0≤ -i∨0≤ -1+i) (k6:0≤ -yr-rC)
 (l0:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g) (n:0≤ yy) (n4:0≤ -k-2*a+4*d-2*rB∨0≤ -4+k+2*a-4*d+2*rB)
 (p:0≤ k+3*i+T) (p7:0≤ rC) (q:0≤ 1+yy+v-g)
 (r:0≤ -a+o+yy-R+g-zz) (s3:0≤ 1+4*R-e+π₀) (t:0≤ -k+2*o+2*R)
 (targetBad:83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v≤ -1) (u:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m) (w:0≤ -2*d+o)
 (x:0≤ -d+P):False:=by
 rcases S with S|S|S;{rcases a2 with a2|a2;{rcases c with c|c|c;{rcases h3 with h3|h3;{linarith only[F,M,Q,S,a0,a2,a3,a8,b2,b3,b7,c,c0,d2,d4,d9,e2,e9,h,h3,j,n,r,targetBad]};{linarith only[F,M,Q,a2,a3,a8,a9,c,c3,c8,d2,d4,e1,e9,h,h3,j,n,targetBad]}};{rcases l0 with l0|l0;{rcases V with V|V;{linarith only[F,Q,S,U,V,a1,b2,b3,b7,c,d4,d9,e1,h,h0,j,k6,l0,p,p7,r,t,targetBad]};{linarith only[F,Q,S,U,V,a1,b2,b3,b7,c,d4,d9,e1,h,h0,j,k6,l0,p,p7,r,t,targetBad]}};{rcases V with V|V;{linarith only[F,Q,S,U,V,a1,a3,b2,b3,b7,c,d9,e1,h,h0,j,k6,l0,p,r,t,targetBad]};{linarith only[F,Q,S,U,V,a1,a3,a9,b2,b3,b7,c,d9,e1,h,h0,j,k6,l0,p,r,t,targetBad]}}};{linarith only[F,Q,S,U,a2,a3,a8,b0,c,c3,c8,d2,e1,e9,h,j,n,p,t,targetBad,x]}};{rcases c with c|c|c;{rcases h3 with h3|h3;{linarith only[F,M,Q,S,a0,a3,a7,b2,b3,b7,c,c0,d2,d9,e2,e9,h,h3,j,p,r,targetBad]};{linarith only[F,M,a3,a7,a9,c,c3,d2,d4,e1,e9,h,h3,j,p,targetBad]}};{rcases l0 with l0|l0;{rcases V with V|V;{linarith only[F,Q,S,U,V,a1,b2,b3,b7,c,d4,d9,e1,h,h0,j,k6,l0,p,p7,r,t,targetBad]};{linarith only[F,Q,S,U,V,a1,b2,b3,b7,c,d4,d9,e1,h,h0,j,k6,l0,p,p7,r,t,targetBad]}};{rcases V with V|V;{linarith only[F,Q,S,U,V,a1,a3,b2,b3,b7,c,d9,e1,h,h0,j,k6,l0,p,r,t,targetBad]};{linarith only[F,Q,S,U,V,a1,a3,a9,b2,b3,b7,c,d9,e1,h,h0,j,k6,l0,p,r,t,targetBad]}}};{rcases u with u|u;{rcases V with V|V;{rcases h3 with h3|h3;{rcases l0 with l0|l0;{linarith only[S,U,V,a0,a2,a8,b0,b2,c,c3,d2,d9,e2,e9,h,h3,j,l0,p,targetBad,x]};{linarith only[K,S,U,V,a0,a2,a8,b0,b2,b3,c,d9,e1,h,h3,j,l0,p,r,targetBad,x]}};{linarith only[S,U,V,a2,a8,a9,b0,b2,c,c3,d2,d4,e1,e9,h,h3,j,p,targetBad,x]}};{rcases h3 with h3|h3;{rcases e5 with e5|e5;{linarith only[F,K,Q,S,U,V,a0,a2,a8,b0,b2,b3,b7,c,c0,d9,e1,e5,h,h3,j,r,targetBad]};{rcases c2 with c2|c2;{linarith only[c2,c3,e2,e5,u]};{linarith only[K,Q,S,U,V,a0,a2,a8,b0,b2,c,c2,c3,d2,e2,e9,h,j,r,targetBad,u,x]}}};{linarith only[Q,S,U,V,a2,a8,b0,b2,c,c3,d2,d4,e1,e9,h,h3,j,targetBad,u,x]}}};{rcases V with V|V;{linarith only[S,U,V,a0,a2,a8,a9,b0,b2,c,c3,d2,d4,e1,e9,h,j,p,targetBad,u,x]};{rcases f6 with f6|f6;{linarith only[Q,S,U,V,a0,b0,b3,c,d2,e1,e9,f6,gradezero,h,j,p,t,targetBad,u]};{rcases b4 with b4|b4;{linarith only[N,Q,S,U,V,a2,a8,b2,b4,c,c3,d2,e9,f6,h,j,t,targetBad,u,w,x]};{rcases c2 with c2|c2;{linarith only[S,U,V,a0,a2,a8,b0,b2,c,c2,c3,d2,e2,e9,f6,h,j,t,targetBad,u,x]};{linarith only[M,S,U,V,a0,a2,a8,b2,b4,c,c2,c3,d2,e9,h,j,p,t,targetBad,u,w,x]}}}}}}}};{exact branch62r_1 E F I K L M N Q S U V W a0 a1 a3 a5 a7 a9 b0 b1 b2 b3 b4 b7 b8 c c0 c1 c2 c3 c9 d0 d2 d4 d6 d9 e0 e1 e2 e5 e9 f6 gradeone gradezero h h0 h1 h3 j j1 k6 l0 n n4 p p7 q r s3 t targetBad u w x};{linarith only[S,c3]}

private theorem branch62r_3 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (E:0≤ -e∨0≤ -g₁∧0≤ 2*d-o∨0≤ -1+g₁∧0≤ -1-2*d+o) (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P) (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (K:0≤ 1+yy+v-g+zz) (L:0≤ 1+4*T+π₀) (M:0≤ i)
 (N:0≤ 1-z) (Q:0≤ k+2*i-m) (S:0≤ -e∨0≤ -g∧0≤ -y∨0≤ -1+g∧0≤ -1+y)
 (U:0≤ -i+e) (V:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m) (W:0≤ 1-i-H)
 (a0:0≤ a) (a1:0≤ zd) (a2:0≤ uu-zz∨0≤ -yr+uu)
 (a3:0≤ -2*l+4*i+3*m) (a5:0≤ -b∨0≤ -a∨0≤ -2+a∨0≤ 1+k∨0≤ R) (a7:0≤ k+2*i)
 (a8:0≤ -a+o-2*R+T+2*g-uu) (a9:0≤ 2*o+4*g-m) (b0:0≤ g₁)
 (b1:0≤ -a+2*o+i+y) (b2:0≤ l+2*a-o+4*R-2*g+2*yr) (b3:0≤ g)
 (b4:0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁) (b7:0≤ k-2*a-4*R+4*H-2*xr) (b8:0≤ 2*a+2*i+4*R+m)
 (b9:0≤ 1-y) (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁) (c0:0≤ 1+yy+v-g+xr-yr+zz)
 (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m) (c2:0≤ -d∨0≤ -1+d) (c3:0≤ -g)
 (c8:0≤ a-o-yy+R-g+zz) (c9:0≤ yy+v-g+zz+rB) (d0:0≤ 1-e)
 (d2:0≤ yy+v-g+rA) (d4:0≤ m) (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (d9:0≤ -H+e) (e0:0≤ 1-rB) (e1:0≤ d)
 (e2:0≤ 1+2*d-o) (e5:0≤ -m∨0≤ -1+m) (e9:0≤ yy+g-rA)
 (f6:0≤ -k-2*i∨0≤ -2+k+2*i) (gradeone:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*v+4*yy) (gradezero:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+4*yy-R+2*v+P)
 (h:0≤ i-b) (h0:0≤ yy+v-g+xr-yr+zz+rC) (h1:0≤ rB)
 (h3:0≤ -4-k+2*o+2*R∨0≤ k-2*o-2*R) (j:0≤ a-z) (j1:0≤ -i∨0≤ -1+i)
 (k6:0≤ -yr-rC) (l0:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g) (n:0≤ yy)
 (n4:0≤ -k-2*a+4*d-2*rB∨0≤ -4+k+2*a-4*d+2*rB) (p:0≤ k+3*i+T) (p7:0≤ rC)
 (q:0≤ 1+yy+v-g) (r:0≤ -a+o+yy-R+g-zz) (s3:0≤ 1+4*R-e+π₀)
 (t:0≤ -k+2*o+2*R∨0≤ -4+k-2*o-2*R) (targetBad:83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v≤ -1) (u:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (w:0≤ -2*d+o) (x:0≤ -d+P):False:=by
 rcases t with t|t;{exact branch62r_2 E F I K L M N Q S U V W a0 a1 a2 a3 a5 a7 a8 a9 b0 b1 b2 b3 b4 b7 b8 c c0 c1 c2 c3 c8 c9 d0 d2 d4 d6 d9 e0 e1 e2 e5 e9 f6 gradeone gradezero h h0 h1 h3 j j1 k6 l0 n n4 p p7 q r s3 t targetBad u w x};{rcases c with c|c|c;{linarith only[M,N,Q,a3,a9,b2,c,c3,d2,d4,e1,e9,h,k6,p,p7,t,targetBad,x]};{linarith only[F,N,Q,U,a1,a3,a9,b1,b2,b3,b9,c,d0,d2,e1,e9,h,k6,p,p7,t,targetBad]};{rcases d6 with d6|d6;{linarith only[L,N,Q,U,a3,a9,b0,b1,b9,c,c3,d0,d2,d6,e1,e9,h,s3,t,targetBad,x]};{rcases c2 with c2|c2;{linarith only[F,L,N,U,a3,a9,b0,b2,c,c2,c3,d0,d2,d6,e2,e9,h,k6,p,p7,t,targetBad]};{rcases b4 with b4|b4;{rcases u with u|u;{linarith only[L,N,U,a3,b0,b4,c,c2,c3,d0,d2,d6,e9,h,p,t,targetBad,u,w,x]};{linarith only[L,N,U,a3,a9,b4,c,c2,c3,d0,d2,d6,e9,h,p,t,targetBad,u,w,x]}};{rcases u with u|u;{linarith only[L,M,N,Q,U,a3,a9,b0,b4,c,c3,d2,d6,e9,gradezero,h,j,t,targetBad,u]};{linarith only[L,M,N,U,a3,a9,b4,c,c3,d2,d6,e9,h,j,p,t,targetBad,u,w,x]}}}}}}

private theorem branch62r_4 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (E:0≤ -e∨0≤ -g₁∧0≤ 2*d-o∨0≤ -1+g₁∧0≤ -1-2*d+o) (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P) (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (K:0≤ 1+yy+v-g+zz) (L:0≤ 1+4*T+π₀) (M:0≤ i)
 (N:0≤ 1-z) (Q:0≤ k+2*i-m) (S:0≤ -e∨0≤ -g∧0≤ -y∨0≤ -1+g∧0≤ -1+y)
 (U:0≤ -i+e) (V:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m) (W:0≤ 1-i-H)
 (a0:0≤ a) (a1:0≤ zd) (a2:0≤ uu-zz∨0≤ -yr+uu)
 (a3:0≤ -2*l+4*i+3*m) (a5:0≤ -b∨0≤ -a∨0≤ -2+a∨0≤ 1+k∨0≤ R) (a7:0≤ k+2*i)
 (a8:0≤ -a+o-2*R+T+2*g-uu) (a9:0≤ 2*o+4*g-m) (b0:0≤ g₁)
 (b1:0≤ -a+2*o+i+y) (b2:0≤ l+2*a-o+4*R-2*g+2*yr) (b3:0≤ g)
 (b4:0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁) (b7:0≤ k-2*a-4*R+4*H-2*xr) (b8:0≤ 2*a+2*i+4*R+m)
 (b9:0≤ 1-y) (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁) (c0:0≤ 1+yy+v-g+xr-yr+zz)
 (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m) (c2:0≤ -d∨0≤ -1+d) (c3:0≤ -g)
 (c8:0≤ a-o-yy+R-g+zz) (c9:0≤ yy+v-g+zz+rB) (d0:0≤ 1-e)
 (d2:0≤ yy+v-g+rA) (d4:0≤ m) (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (d9:0≤ -H+e) (e0:0≤ 1-rB) (e1:0≤ -1-d∨0≤ d)
 (e2:0≤ 1+2*d-o) (e5:0≤ -m∨0≤ -1+m) (e9:0≤ yy+g-rA)
 (f6:0≤ -k-2*i∨0≤ -2+k+2*i) (gradeone:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*v+4*yy) (gradezero:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+4*yy-R+2*v+P)
 (h:0≤ i-b) (h0:0≤ yy+v-g+xr-yr+zz+rC) (h1:0≤ rB)
 (h3:0≤ -4-k+2*o+2*R∨0≤ k-2*o-2*R) (j:0≤ a-z) (j1:0≤ -i∨0≤ -1+i)
 (k6:0≤ -yr-rC) (l0:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g) (n:0≤ yy)
 (n4:0≤ -k-2*a+4*d-2*rB∨0≤ -4+k+2*a-4*d+2*rB) (p:0≤ k+3*i+T) (p7:0≤ rC)
 (q:0≤ 1+yy+v-g) (r:0≤ -a+o+yy-R+g-zz) (s3:0≤ 1+4*R-e+π₀)
 (t:0≤ -k+2*o+2*R∨0≤ -4+k-2*o-2*R) (targetBad:83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v≤ -1) (u:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (w:0≤ -2*d+o) (x:0≤ -d+P):False:=by
 rcases e1 with e1|e1;{linarith only[a9,c3,d4,e1,e2]};{exact branch62r_3 E F I K L M N Q S U V W a0 a1 a2 a3 a5 a7 a8 a9 b0 b1 b2 b3 b4 b7 b8 b9 c c0 c1 c2 c3 c8 c9 d0 d2 d4 d6 d9 e0 e1 e2 e5 e9 f6 gradeone gradezero h h0 h1 h3 j j1 k6 l0 n n4 p p7 q r s3 t targetBad u w x}

private theorem branch62r_5 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (E:0≤ -e∨0≤ -g₁∧0≤ 2*d-o∨0≤ -1+g₁∧0≤ -1-2*d+o) (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P) (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (K:0≤ 1+yy+v-g+zz) (L:0≤ 1+4*T+π₀) (M:0≤ i)
 (N:0≤ 1-z) (Q:0≤ k+2*i-m) (S:0≤ -e∨0≤ -g∧0≤ -y∨0≤ -1+g∧0≤ -1+y)
 (U:0≤ -i+e) (V:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m) (W:0≤ 1-i-H)
 (a0:0≤ a) (a1:0≤ zd) (a2:0≤ uu-zz∨0≤ -yr+uu)
 (a3:0≤ -2*l+4*i+3*m) (a5:0≤ -b∨0≤ -a∨0≤ -2+a∨0≤ 1+k∨0≤ R) (a7:0≤ k+2*i)
 (a8:0≤ -a+o-2*R+T+2*g-uu) (a9:0≤ 2*o+4*g-m) (b0:0≤ g₁)
 (b1:0≤ -a+2*o+i+y) (b2:0≤ l+2*a-o+4*R-2*g+2*yr) (b3:0≤ g)
 (b4:0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁) (b7:0≤ k-2*a-4*R+4*H-2*xr) (b8:0≤ 2*a+2*i+4*R+m)
 (b9:0≤ 1-y) (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁) (c0:0≤ 1+yy+v-g+xr-yr+zz)
 (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m) (c2:0≤ -d∨0≤ -1+d) (c3:0≤ -g)
 (c8:0≤ a-o-yy+R-g+zz) (c9:0≤ yy+v-g+zz+rB) (d0:0≤ 1-e)
 (d2:0≤ yy+v-g+rA) (d4:0≤ m) (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (d7:0≤ 1-rA) (d9:0≤ -H+e) (e0:0≤ 1-rB)
 (e1:0≤ -1-d∨0≤ d) (e2:0≤ 1+2*d-o) (e5:0≤ -m∨0≤ -1+m)
 (e9:0≤ yy+g-rA∨0≤ -2-yy-g+rA) (f6:0≤ -k-2*i∨0≤ -2+k+2*i) (gradeone:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*v+4*yy)
 (gradezero:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+4*yy-R+2*v+P) (h:0≤ i-b) (h0:0≤ yy+v-g+xr-yr+zz+rC)
 (h1:0≤ rB) (h3:0≤ -4-k+2*o+2*R∨0≤ k-2*o-2*R) (j:0≤ a-z)
 (j1:0≤ -i∨0≤ -1+i) (k6:0≤ -yr-rC) (l0:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g)
 (n:0≤ yy) (n4:0≤ -k-2*a+4*d-2*rB∨0≤ -4+k+2*a-4*d+2*rB) (p:0≤ k+3*i+T)
 (p7:0≤ rC) (q:0≤ 1+yy+v-g) (r:0≤ -a+o+yy-R+g-zz)
 (s3:0≤ 1+4*R-e+π₀) (t:0≤ -k+2*o+2*R∨0≤ -4+k-2*o-2*R) (targetBad:83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v≤ -1)
 (u:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m) (w:0≤ -2*d+o) (x:0≤ -d+P):False:=by
 rcases e9 with e9|e9;{exact branch62r_4 E F I K L M N Q S U V W a0 a1 a2 a3 a5 a7 a8 a9 b0 b1 b2 b3 b4 b7 b8 b9 c c0 c1 c2 c3 c8 c9 d0 d2 d4 d6 d9 e0 e1 e2 e5 e9 f6 gradeone gradezero h h0 h1 h3 j j1 k6 l0 n n4 p p7 q r s3 t targetBad u w x};{linarith only[b3,d7,e9,n]}

private theorem branch62r_6 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (A:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁) (B:0≤ -l-2*a+o-4*R+2*g-2*yr) (C:0≤ yr-uu∨0≤ yr-zz)
 (E:0≤ -e∨0≤ -g₁∧0≤ 2*d-o∨0≤ -1+g₁∧0≤ -1-2*d+o) (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P) (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (J:0≤ a-o+2*R-T-2*g+uu) (K:0≤ 1+yy+v-g+zz) (L:0≤ 1+4*T+π₀)
 (M:0≤ i) (N:0≤ 1-z) (Q:0≤ k+2*i-m)
 (U:0≤ -i+e) (V:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m) (W:0≤ 1-i-H)
 (a0:0≤ a) (a1:0≤ zd) (a2:0≤ uu-zz∨0≤ -yr+uu)
 (a3:0≤ -2*l+4*i+3*m) (a4:0≤ H) (a7:0≤ k+2*i)
 (a8:0≤ -a+o-2*R+T+2*g-uu) (a9:0≤ 2*o+4*g-m) (b0:0≤ g₁)
 (b1:0≤ -a+2*o+i+y) (b2:0≤ l+2*a-o+4*R-2*g+2*yr) (b3:0≤ g)
 (b4:0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁) (b7:0≤ k-2*a-4*R+4*H-2*xr) (b8:0≤ 2*a+2*i+4*R+m)
 (b9:0≤ 1-y) (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁) (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m)
 (c2:0≤ -d∨0≤ -1+d) (c3:0≤ -yy) (c4:0≤ -xr+yr∨0≤ yr)
 (c5:0≤ i+R-g+P) (c7:0≤ -k+2*a+4*R-4*H+2*xr) (c8:0≤ a-o-yy+R-g+zz)
 (c9:0≤ yy+v-g+zz+rB) (d0:0≤ 1-e) (d1:0≤ z)
 (d2:0≤ yy+v-g+rA) (d4:0≤ m) (d6:0≤ 4*i-e+4*m-π₀)
 (d9:0≤ -H+e) (e0:0≤ 1-rB) (e1:0≤ d)
 (e2:0≤ 1+2*d-o) (e5:0≤ -m∨0≤ -1+m) (e9:0≤ yy+g-rA)
 (f4:0≤ -2-uu+rB∨0≤ uu-rB) (f6:0≤ -k-2*i∨0≤ -2+k+2*i) (gradeone:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*v+4*yy)
 (gradezero:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+4*yy-R+2*v+P) (h:0≤ i-b) (h0:0≤ yy+v-g+xr-yr+zz+rC)
 (h1:0≤ rB) (j:0≤ a-z) (j1:0≤ -i∨0≤ -1+i)
 (j8:0≤ -g∨0≤ -1+g) (k6:0≤ -yr-rC) (l0:0≤ k-2*a-4*R+4*H)
 (n:0≤ yy) (n8:0≤ -a-z∨0≤ -2+a+z) (p:0≤ k+3*i+T)
 (p0:0≤ -e∨0≤ -1+e) (p7:0≤ rC) (q:0≤ 1+yy+v-g)
 (r:0≤ -a+o+yy-R+g-zz) (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁) (s3:0≤ 1+4*R-e+π₀)
 (t:0≤ -k+2*o+2*R) (targetBad:83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v≤ -1) (w:0≤ -2*d+o)
 (x:0≤ -d+P):False:=by
 rcases n8 with n8|n8;{rcases b4 with b4|b4;{rcases c with c|c|c;{rcases c4 with c4|c4;{linarith only[M,Q,a0,a3,c,c4,c7,d2,d4,e1,e9,gradezero,h,h0,k6,l0,n8,p,r,targetBad]};{rcases C with C|C;{linarith only[B,C,J,M,Q,a0,a3,c,c4,d2,d4,e1,e9,gradezero,h,n8,p,targetBad,w]};{linarith only[B,C,M,Q,a0,a3,c,c8,d2,d4,e1,e9,gradezero,h,n,n8,p,targetBad,w]}}};{linarith only[M,Q,a0,a1,a3,b2,b3,c,d2,d4,e1,e9,gradezero,h,k6,n8,p,p7,targetBad,w]};{rcases c4 with c4|c4;{rcases c1 with c1|c1|c1;{linarith only[B,Q,a0,a4,a9,b0,b4,c,c1,c4,c7,d4,h,h0,k6,l0,n8,p,r,t,targetBad,x]};{linarith only[c1,d1,n8]};{linarith only[B,L,U,a0,a4,a9,b0,b4,c,c1,c4,c7,d0,d4,d6,h,h0,k6,l0,n8,r,t,targetBad,x]}};{rcases c1 with c1|c1|c1;{linarith only[B,M,a0,b0,b4,c,c1,c4,c5,d2,e1,e9,n8,p,t,targetBad,w]};{linarith only[c1,d1,n8]};{linarith only[B,L,M,U,a0,a3,a9,b4,b7,c,c1,c4,c5,d6,d9,e1,h,h0,k6,n,n8,q,r,targetBad,w]}}}};{rcases c with c|c|c;{rcases c4 with c4|c4;{linarith only[B,M,Q,a0,a3,a7,c,c4,c5,c7,d2,e1,e9,h,h0,j,k6,l0,p,r,targetBad,w]};{rcases C with C|C;{linarith only[B,C,J,M,Q,a0,a3,a7,c,c4,c5,d2,e1,e9,h,j,p,targetBad,w]};{linarith only[B,C,M,Q,a0,a3,a7,c,c4,c5,c8,d2,e1,e9,h,j,n,p,targetBad,w]}}};{linarith only[M,Q,a1,a3,a7,b2,b3,c,c5,d1,d2,e1,e9,h,j,k6,n8,p,p7,targetBad,w]};{rcases c4 with c4|c4;{rcases c1 with c1|c1|c1;{rcases A with A|A;{linarith only[A,B,F,M,a0,a4,b0,c,c1,c4,c7,d2,e1,e9,j,l0,p,targetBad,x]};{rcases j8 with j8|j8;{linarith only[B,F,M,a0,a4,b0,c,c1,c4,c7,d2,e1,e9,j,j8,l0,p,targetBad,x]};{rcases r7 with r7|r7;{rcases e5 with e5|e5;{linarith only[L,M,U,a0,a3,b0,c,c1,c4,c5,c7,d2,d6,e1,e5,e9,h0,j,j8,k6,l0,p,r,targetBad]};{rcases p0 with p0|p0;{linarith only[A,L,U,d1,d6,d9,e5,l0,n8,p,p0,r7,t,w]};{rcases c2 with c2|c2;{rcases f6 with f6|f6;{linarith only[Q,e5,f6]};{rcases E with E|E|E;{linarith only[E,p0]};{linarith only[A,B,E,L,M,a3,c,c1,c2,c4,c5,c7,d0,d1,d6,f6,h0,j,k6,l0,n8,r,t,targetBad]};{linarith only[A,B,E,L,M,Q,a3,a4,c,c1,c4,c7,d1,d6,e1,j,l0,n,n8,p0,q,targetBad,x]}}};{linarith only[A,B,L,Q,a0,a3,a4,b0,c,c1,c2,c4,c5,c7,d6,j,l0,n,p0,q,r7,targetBad,w]}}}};{linarith only[B,M,Q,a0,a3,a4,b0,c,c1,c4,c7,e2,j,j8,l0,n,p,q,r7,targetBad,x]}}}};{linarith only[c1,d1,n8]};{linarith only[B,L,U,a0,a3,a4,b0,c,c1,c4,c5,c7,d0,d6,e2,h,j,l0,n,q,t,targetBad,x]}};{rcases V with V|V;{rcases c1 with c1|c1|c1;{rcases C with C|C;{rcases a2 with a2|a2;{linarith only[B,C,M,V,a2,a8,b0,c,c1,c8,d1,d2,e1,e9,gradezero,j,k6,n,n8,p,p7,targetBad,w]};{rcases j8 with j8|j8;{linarith only[M,V,a0,a2,a8,a9,b0,b2,c,c1,c4,d2,d4,e1,e9,j,j8,p,targetBad,x]};{rcases A with A|A;{linarith only[A,j8]};{rcases f6 with f6|f6;{linarith only[B,C,J,M,a0,b0,c,c1,c4,c5,d2,e1,e9,f6,j,j8,p,targetBad,w]};{linarith only[A,L,M,Q,U,V,a2,a8,b0,b2,c,c1,c4,d1,d6,f6,j,n,n8,q,targetBad,w,x]}}}}};{linarith only[B,C,M,a0,b0,c,c1,c4,c5,c8,d2,e1,e9,j,n,p,t,targetBad,w]}};{linarith only[c1,d1,n8]};{linarith only[B,L,U,V,a0,a9,b0,c,c1,c4,c5,d0,d6,e2,h,j,n,q,t,targetBad,x]}};{rcases a2 with a2|a2;{linarith only[M,Q,V,a2,a8,b0,b2,b3,c,c8,d1,d2,d4,e1,e9,gradeone,h,j,k6,n,n8,p7,targetBad,w]};{rcases r7 with r7|r7;{rcases A with A|A;{rcases c1 with c1|c1|c1;{rcases f6 with f6|f6;{linarith only[A,M,Q,V,a0,a2,a8,a9,b0,b2,c,c1,c4,d2,e1,e9,f6,j,targetBad,x]};{linarith only[A,Q,U,V,a0,a2,a8,b2,b4,c,c1,c4,d2,e9,f6,j,r7,t,targetBad,w,x]}};{linarith only[c1,d1,n8]};{linarith only[A,U,V,a0,a2,a8,b2,b4,c,c1,c4,d0,d2,d4,e9,h,j,t,targetBad,w,x]}};{rcases c1 with c1|c1|c1;{rcases p0 with p0|p0;{linarith only[A,M,Q,V,a2,a8,a9,b2,c,c1,c4,c5,d1,d2,e9,j,n8,p0,r7,t,targetBad,w]};{rcases c2 with c2|c2;{rcases f6 with f6|f6;{linarith only[M,Q,V,a0,a2,a8,b0,b2,c,c1,c4,d2,d6,e1,e9,f6,j,p0,s3,targetBad,w,x]};{rcases E with E|E|E;{linarith only[E,p0]};{linarith only[A,E,M,U,V,a2,a8,b2,b4,c,c2,c4,d0,d1,d2,e1,e9,f6,gradeone,h,j,n,n8,q,targetBad,w]};{linarith only[B,E,F,L,Q,V,a0,a9,b4,c,c1,c2,c4,c5,d6,e1,e2,j,n,p,p0,q,t,targetBad,x]}}};{linarith only[A,B,L,Q,V,a0,b4,c,c1,c2,c4,c5,d6,j,n,p0,q,r7,targetBad,w,x]}}};{linarith only[c1,d1,n8]};{linarith only[A,U,V,a2,a8,b2,b4,c,c1,c4,d0,d1,d2,e1,e9,gradeone,h,j,n,n8,q,targetBad,w]}}};{linarith only[B,M,U,V,a0,a2,a8,b4,c,c4,c5,d2,e9,h,j,n,p,q,r7,t,targetBad,x]}}}}}}};{rcases f4 with f4|f4;{rcases c with c|c|c;{linarith only[F,K,M,N,Q,a3,c,d2,d4,e1,e9,h,j,n8,p,r,targetBad,w]};{rcases c4 with c4|c4;{linarith only[B,J,N,Q,U,a1,a9,c,c4,c7,d2,d4,d6,d9,e0,e1,e9,f4,gradeone,h,l0,p,s3,targetBad,w]};{linarith only[B,J,N,Q,U,a1,a9,c,c4,d2,d4,d6,d9,e0,e1,e9,f4,gradeone,h,l0,p,s3,targetBad,w]}};{rcases c4 with c4|c4;{rcases a2 with a2|a2;{linarith only[B,L,M,N,Q,U,a2,a8,b0,c,c4,c7,c8,d6,e0,e1,f4,h,h0,k6,l0,n,s3,t,targetBad,w,x]};{linarith only[a2,c4,c7,e0,f4,l0]}};{rcases a2 with a2|a2;{linarith only[B,N,Q,U,a2,a8,a9,b0,b1,b7,b9,c,c4,c8,d0,d6,d9,e0,e2,f4,h,h0,j,k6,n,n8,s3,targetBad,x]};{linarith only[a2,c4,e0,f4]}}}};{rcases V with V|V;{rcases c with c|c|c;{linarith only[K,M,N,Q,V,c,d2,d4,e1,e9,h,j,n8,p,r,targetBad,w,x]};{rcases e5 with e5|e5;{rcases j1 with j1|j1;{linarith only[F,N,V,a1,a7,c,d2,d6,d9,e1,e5,e9,h,j,j1,l0,n8,p,s3,targetBad,w]};{linarith only[L,N,U,V,W,a1,c,d2,d6,e1,e5,e9,h,j,j1,l0,n8,s3,targetBad,w,x]}};{linarith only[L,M,N,Q,U,V,a1,a9,b8,c,c5,d2,d6,e1,e5,e9,h,s3,targetBad,w]}};{rcases j1 with j1|j1;{linarith only[N,V,a8,b0,b2,c,c5,c9,d2,e1,e2,e9,f4,h,j,j1,k6,n,n8,p,p7,q,r,targetBad]};{rcases e5 with e5|e5;{linarith only[L,N,U,V,W,b0,c,d2,d6,e1,e5,e9,h,j,j1,l0,n8,s3,targetBad,w,x]};{linarith only[N,Q,V,W,a8,b0,b2,c,c5,d2,e1,e5,e9,f4,h,h1,j,j1,k6,l0,n8,p7,t,targetBad]}}}};{rcases c with c|c|c;{linarith only[M,N,Q,V,a8,a9,c,c9,d0,d2,d4,d9,e1,e9,f4,h,j,l0,n8,r,targetBad,w,x]};{rcases e5 with e5|e5;{rcases j1 with j1|j1;{linarith only[N,Q,a1,a3,a8,a9,c,c5,c9,d2,d6,d9,e1,e5,e9,f4,h,j,j1,l0,n8,r,s3,targetBad,w]};{linarith only[N,U,W,a1,a3,a8,c,c5,c9,d2,d6,e1,e5,e9,f4,h,j,j1,l0,n8,r,s3,targetBad,w,x]}};{linarith only[N,Q,U,V,a1,b2,b3,c,c5,d0,d2,e1,e5,e9,h,j,k6,n8,p,p7,t,targetBad]}};{rcases b4 with b4|b4;{rcases I with I|I|I;{linarith only[I,M,N,Q,V,a8,b0,b4,c,c5,d2,e1,e9,f4,h1,j,n8,p,t,targetBad,w]};{rcases j1 with j1|j1;{linarith only[I,N,Q,U,V,a8,b0,b2,c,c5,d2,d6,e1,e9,f4,h,h1,j,j1,k6,n8,p7,s3,targetBad,w]};{linarith only[I,N,U,V,W,a8,b0,b2,b3,c,c9,d6,e1,f4,h,h1,j,j1,k6,l0,n8,p7,r,s3,targetBad,x]}};{linarith only[B,I,L,N,U,V,a8,a9,b0,b2,b4,c,c5,c9,d0,d2,d6,e1,e9,f4,h,h1,j,n,n8,q,r,t,targetBad,w,x]}};{rcases I with I|I|I;{rcases c2 with c2|c2;{rcases A with A|A;{linarith only[A,I,M,N,Q,U,V,a8,b0,b4,c,c3,c5,d2,e1,e9,f4,h1,j,n,n8,p,t,targetBad]};{rcases f6 with f6|f6;{linarith only[I,N,Q,U,V,a7,a8,b0,b2,b3,c,c5,c9,d0,d6,e1,f4,f6,j,k6,n8,p,p7,r,s3,targetBad]};{rcases p0 with p0|p0;{linarith only[A,I,M,N,Q,V,a8,c,c2,c5,e2,f4,f6,h1,j,n,n8,p,p0,q,t,targetBad]};{linarith only[A,I,M,N,Q,V,a8,b4,c,c2,c5,c9,f4,h1,j,n,n8,p,p0,q,r,t,targetBad]}}}};{rcases p0 with p0|p0;{rcases r7 with r7|r7;{rcases A with A|A;{linarith only[A,U,a8,b0,c2,f4,h1,j,n8,p,p0,r7,t,w]};{linarith only[A,I,L,N,U,V,a8,b0,b4,c,c2,c5,d6,f4,h1,n,p,p0,q,r7,targetBad,w]}};{linarith only[I,M,N,Q,U,V,a8,b4,c,c3,c5,d2,e9,f4,h1,j,n,n8,p,q,r7,t,targetBad,x]}};{linarith only[I,M,N,Q,V,a8,b0,b4,c,c2,c5,f4,h1,j,n,n8,p,p0,q,targetBad,w]}}};{rcases j1 with j1|j1;{linarith only[I,N,U,V,a7,a8,b0,b2,b3,c,c5,c9,d0,d6,e1,f4,h,j,j1,k6,n8,p,p7,r,s3,targetBad]};{linarith only[I,N,U,V,W,a8,b0,b2,c,c3,c9,d2,d6,e1,e9,f4,h,h1,j,j1,k6,l0,n,n8,p7,r,s3,targetBad,x]}};{linarith only[I,N,U,V,a8,b0,b2,b4,c,c5,d0,e1,f4,h,h1,j,k6,n,n8,p7,q,targetBad,w]}}}}}}

private theorem branch62r_7 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (A:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁) (B:0≤ -l-2*a+o-4*R+2*g-2*yr) (C:0≤ yr-uu∨0≤ yr-zz)
 (E:0≤ -e∨0≤ -g₁∧0≤ 2*d-o∨0≤ -1+g₁∧0≤ -1-2*d+o) (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P) (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (J:0≤ a-o+2*R-T-2*g+uu) (K:0≤ 1+yy+v-g+zz) (L:0≤ 1+4*T+π₀)
 (M:0≤ i) (N:0≤ 1-z) (Q:0≤ k+2*i-m)
 (U:0≤ -i+e) (V:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m) (W:0≤ 1-i-H)
 (a0:0≤ a) (a1:0≤ zd) (a2:0≤ uu-zz∨0≤ -yr+uu)
 (a3:0≤ -2*l+4*i+3*m) (a4:0≤ H) (a7:0≤ k+2*i)
 (a8:0≤ -a+o-2*R+T+2*g-uu) (a9:0≤ 2*o+4*g-m) (b0:0≤ g₁)
 (b1:0≤ -a+2*o+i+y) (b2:0≤ l+2*a-o+4*R-2*g+2*yr) (b3:0≤ g)
 (b4:0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁) (b7:0≤ k-2*a-4*R+4*H-2*xr) (b8:0≤ 2*a+2*i+4*R+m)
 (b9:0≤ 1-y) (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁) (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m)
 (c2:0≤ -d∨0≤ -1+d) (c3:0≤ -yy) (c4:0≤ -xr+yr∨0≤ yr)
 (c5:0≤ i+R-g+P) (c7:0≤ -k+2*a+4*R-4*H+2*xr) (c8:0≤ a-o-yy+R-g+zz)
 (c9:0≤ yy+v-g+zz+rB) (d0:0≤ 1-e) (d1:0≤ z)
 (d2:0≤ yy+v-g+rA) (d4:0≤ m) (d6:0≤ 4*i-e+4*m-π₀)
 (d9:0≤ -H+e) (e0:0≤ 1-rB) (e1:0≤ -1-d∨0≤ d)
 (e2:0≤ 1+2*d-o) (e5:0≤ -m∨0≤ -1+m) (e9:0≤ yy+g-rA)
 (f4:0≤ -2-uu+rB∨0≤ uu-rB) (f6:0≤ -k-2*i∨0≤ -2+k+2*i) (gradeone:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*v+4*yy)
 (gradezero:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+4*yy-R+2*v+P) (h:0≤ i-b) (h0:0≤ yy+v-g+xr-yr+zz+rC)
 (h1:0≤ rB) (j:0≤ a-z) (j1:0≤ -i∨0≤ -1+i)
 (j8:0≤ -g∨0≤ -1+g) (k6:0≤ -yr-rC) (l0:0≤ k-2*a-4*R+4*H)
 (n:0≤ yy) (n8:0≤ -a-z∨0≤ -2+a+z) (p:0≤ k+3*i+T)
 (p0:0≤ -e∨0≤ -1+e) (p7:0≤ rC) (q:0≤ 1+yy+v-g)
 (r:0≤ -a+o+yy-R+g-zz) (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁) (s3:0≤ 1+4*R-e+π₀)
 (t:0≤ -k+2*o+2*R) (targetBad:83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v≤ -1) (w:0≤ -2*d+o)
 (x:0≤ -d+P):False:=by
 rcases e1 with e1|e1;{linarith only[Q,W,a0,b1,b9,d4,e1,e2,l0,t]};{exact branch62r_6 A B C E F I J K L M N Q U V W a0 a1 a2 a3 a4 a7 a8 a9 b0 b1 b2 b3 b4 b7 b8 b9 c c1 c2 c3 c4 c5 c7 c8 c9 d0 d1 d2 d4 d6 d9 e0 e1 e2 e5 e9 f4 f6 gradeone gradezero h h0 h1 j j1 j8 k6 l0 n n8 p p0 p7 q r r7 s3 t targetBad w x}

private theorem branch62r_8 {k l s a d o z i b yy R H T v g e m π₀ xr yr zz y g₁ P rA rB rC:ℤ}
 (A:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁) (B:0≤ -l-2*a+o-4*R+2*g-2*yr) (E:0≤ -e∨0≤ -g₁∧0≤ 2*d-o∨0≤ -1+g₁∧0≤ -1-2*d+o)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P) (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m) (K:0≤ 1+yy+v-g+zz)
 (L:0≤ 1+4*T+π₀) (M:0≤ i) (N:0≤ 1-z)
 (Q:0≤ k+2*i-m) (U:0≤ -i+e) (V:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (W:0≤ 1-i-H) (hx62:0≤ d+P) (a0:0≤ a)
 (a3:0≤ -2*l+4*i+3*m) (a4:0≤ H) (a7:0≤ k+2*i)
 (a9:0≤ 2*o+4*g-m) (b0:0≤ g₁) (b1:0≤ -a+2*o+i+y)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr) (b3:0≤ g) (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b9:0≤ 1-y) (c:0≤ -s-T-g₁) (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m)
 (c2:0≤ -d∨0≤ -1+d) (c3:0≤ -yy) (c4:0≤ -xr+yr)
 (c5:0≤ i+R-g+P) (c7:0≤ -k+2*a+4*R-4*H+2*xr) (c9:0≤ yy+v-g+zz+rB)
 (d0:0≤ 1-e) (d1:0≤ z) (d2:0≤ yy+v-g+rA)
 (d4:0≤ m) (d6:0≤ 4*i-e+4*m-π₀) (d7:0≤ 1-rA)
 (d9:0≤ -H+e) (e0:0≤ 1-rB) (e1:0≤ -1-d∨0≤ d)
 (e2:0≤ 1+2*d-o) (e5:0≤ -m∨0≤ -1+m) (e6:0≤ -k+3*yy+g+rA∨0≤ -2+k-3*yy-g-rA)
 (e9:0≤ yy+g-rA) (f0:0≤ -1-d+2*g∨0≤ d-2*g) (f6:0≤ -k-2*i∨0≤ -2+k+2*i)
 (g1:0≤ -g₁∨0≤ -1+g₁) (gradeone:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*v+4*yy) (gradezero:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+4*yy-R+2*v+P)
 (h:0≤ i-b) (h0:0≤ yy+v-g+xr-yr+zz+rC) (h1:0≤ rB)
 (h3:0≤ -4-k+2*o+2*R∨0≤ k-2*o-2*R) (j:0≤ a-z) (j1:0≤ -i∨0≤ -1+i)
 (j5:0≤ -xr) (j8:0≤ -g∨0≤ -1+g) (k6:0≤ -yr-rC)
 (l0:0≤ k+l-o+4*H-2*g) (m4:0≤ -a-o-T-4*g₁-rB∨0≤ -2+a+o+T+4*g₁+rB) (m6:0≤ -4-k+2*z+2*rB∨0≤ k-2*z-2*rB)
 (n:0≤ yy) (n9:0≤ -H∨0≤ -1+H) (p:0≤ k+3*i+T)
 (q:0≤ 1+yy+v-g) (r:0≤ -a+o+yy-R+g-zz) (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁)
 (s3:0≤ 1+4*R-e+π₀) (t:0≤ -k+2*o+2*R) (targetBad:83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v≤ -1)
 (u:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m) (w:0≤ -2*d+o) (x:0≤ -d+P):False:=by
 rcases V with V|V;{rcases e1 with e1|e1;{rcases u with u|u;{rcases j8 with j8|j8;{linarith only[a9,d4,e1,e2,j8]};{rcases A with A|A;{linarith only[A,a9,d4,e1,e2]};{linarith only[A,B,K,L,U,V,W,a0,b1,b2,b7,b9,c,c7,d6,e1,e2,gradeone,h,j,j8,l0,r,t,targetBad,u]}}};{linarith only[B,V,W,a0,b1,b2,b7,b9,c7,d4,e1,e2,l0,t,u]}};{rcases A with A|A;{rcases g1 with g1|g1;{rcases E with E|E|E;{rcases h3 with h3|h3;{rcases u with u|u;{rcases f6 with f6|f6;{linarith only[B,E,K,U,V,a0,b0,b2,b3,b7,c,c7,d9,e1,f6,gradezero,h,h3,j,l0,p,r,targetBad]};{linarith only[B,E,K,L,U,V,a0,b0,b2,b3,b7,c,c7,d6,d9,e2,f6,gradezero,h,h3,j,l0,r,targetBad,u]}};{linarith only[B,E,L,U,V,a0,b0,b2,b3,b7,c,c3,c7,d2,d6,d9,e2,e9,h,h3,j,j5,l0,n,targetBad,u,x]}};{linarith only[A,B,E,U,a4,a9,b0,c,c3,c4,c7,d2,d4,e1,e9,h,h3,j,n,p,targetBad,x]}};{rcases h3 with h3|h3;{rcases m4 with m4|m4;{rcases c1 with c1|c1|c1;{linarith only[A,B,E,K,M,V,a0,a4,b0,c,c1,c3,c4,c7,d2,e9,gradeone,h3,j,n,p,r,targetBad]};{rcases u with u|u;{linarith only[A,B,E,L,U,V,W,b0,b2,b7,c,c1,c7,c9,d0,d6,h,h3,j,l0,m4,p,r,targetBad,u,x]};{linarith only[A,B,E,K,L,M,U,V,W,a0,a4,b0,b2,b7,c,c1,c3,c4,c7,d2,d6,e9,gradeone,h,h1,h3,j,j5,l0,m4,n,p,r,targetBad,u]}};{linarith only[A,B,E,K,L,Q,U,V,a0,a4,a9,b0,c,c1,c4,c7,d0,d6,h,j,j5,n,q,r,targetBad,x]}};{rcases n9 with n9|n9;{linarith only[B,E,K,N,V,W,b2,b3,b7,c,c3,c7,d2,e0,e9,g1,h,h3,l0,m4,n,n9,p,r,targetBad,x]};{linarith only[A,B,E,K,M,V,W,a0,a4,b0,c,c3,c4,c7,d2,e9,gradeone,h,h3,j,n,n9,p,r,targetBad]}}};{rcases j1 with j1|j1;{linarith only[A,B,E,M,Q,a4,a9,b0,c,c3,c4,c7,d2,d4,e9,gradeone,h,h3,j,j1,n,p,targetBad]};{rcases u with u|u;{linarith only[A,B,E,L,U,a4,b0,c,c3,c4,c5,c7,d2,d4,d6,e9,h,h3,j,j1,n,s3,targetBad,u]};{linarith only[A,B,E,L,Q,U,a4,a9,b0,c,c3,c4,c7,d2,d6,e9,h,h3,j,j1,j5,n,s3,targetBad,u,x]}}}};{linarith only[E,g1]}};{linarith only[A,B,K,L,Q,U,V,a0,a4,c,c3,c4,c7,d0,d2,d6,e1,e2,e9,g1,h,j,n,r,targetBad,x]}};{rcases g1 with g1|g1;{rcases E with E|E|E;{rcases j8 with j8|j8;{rcases u with u|u;{rcases h3 with h3|h3;{rcases f6 with f6|f6;{linarith only[A,B,E,K,L,U,V,a0,b0,b2,b3,b7,c,c7,d6,d9,f6,gradezero,h,h3,j,l0,p,r,targetBad]};{linarith only[B,E,K,L,U,V,a0,b0,b2,b7,c,c3,c7,d2,d6,d9,e2,e9,f6,h,j,j8,l0,n,r,targetBad,u,x]}};{linarith only[B,E,L,U,a4,a9,b0,c,c3,c4,c5,c7,d2,d4,d6,e1,e9,h,h3,j,j8,n,p,targetBad]}};{linarith only[B,E,L,U,V,a0,a4,b0,c,c3,c4,c7,d2,d4,d6,e1,e9,h,j,j8,n,p,targetBad,u,x]}};{linarith only[A,B,E,K,L,N,U,V,b2,b7,c,c7,d6,d9,g1,h,j5,j8,l0,n,p,q,r,targetBad,w,x]}};{rcases j8 with j8|j8;{rcases j1 with j1|j1;{rcases h3 with h3|h3;{linarith only[B,E,K,V,a0,a4,b0,c,c3,c4,c7,d2,e9,gradezero,h,h3,j,j1,j8,n,p,r,targetBad]};{linarith only[B,E,Q,a4,a9,b0,c,c3,c4,c7,d2,d4,e9,gradezero,h,h3,j,j1,j8,n,p,targetBad]}};{rcases c1 with c1|c1|c1;{linarith only[A,B,E,K,L,Q,U,a0,a4,b0,c,c1,c3,c4,c7,d2,d4,d6,e9,gradeone,j,j1,j8,n,r,targetBad]};{rcases h3 with h3|h3;{rcases m4 with m4|m4;{rcases u with u|u;{linarith only[B,E,L,U,V,W,a7,b0,b2,b7,c,c1,c7,c9,d0,d6,gradeone,h,h3,j,j1,j8,l0,m4,r,targetBad,u]};{linarith only[B,E,L,N,U,V,W,b0,b2,b3,b7,c,c1,c3,c7,d2,d6,e9,h,h3,j1,l0,n,p,targetBad,u,x]}};{linarith only[B,E,K,L,N,Q,U,V,W,b2,b3,b7,c,c3,c7,d2,d6,e0,e9,g1,h,h3,j1,l0,m4,n,r,targetBad,x]}};{rcases u with u|u;{linarith only[B,E,L,N,U,a4,a9,b0,c,c1,c3,c4,c7,d2,d6,e9,h,h3,j1,j8,n,s3,targetBad,u,x]};{linarith only[U,a4,c7,d6,h3,j1,j5,j8,s3,u]}}};{linarith only[B,E,K,L,U,a0,a4,a9,b0,c,c1,c3,c4,c7,d0,d2,d4,d6,e9,h,j,j8,n,r,targetBad,x]}}};{rcases u with u|u;{rcases n9 with n9|n9;{linarith only[A,B,K,L,N,V,W,b2,b7,c,c7,d0,d6,e1,g1,gradeone,h,j8,l0,n,n9,q,r,targetBad,u,w]};{linarith only[A,B,E,K,L,Q,V,W,a0,b0,c,c4,c7,d6,d9,e1,h,j,n,n9,q,r,targetBad,x]}};{rcases n9 with n9|n9;{linarith only[A,B,L,V,W,b2,b7,c,c7,d0,d6,g1,gradeone,h,h0,j,j5,j8,k6,l0,n9,r,t,targetBad,u,w]};{linarith only[A,B,E,K,L,Q,V,W,a0,b0,c,c4,c7,d6,d9,e1,h,j,n,n9,q,r,targetBad,x]}}}};{linarith only[E,g1]}};{linarith only[A,B,K,L,Q,U,V,W,a0,a4,c,c4,c7,d6,e1,e2,g1,h,j,n,q,r,targetBad,x]}}}};{rcases m6 with m6|m6;{rcases E with E|E|E;{rcases e1 with e1|e1;{linarith only[E,U,a0,b1,b9,e1,e2]};{linarith only[B,E,F,K,N,Q,U,V,a4,b0,b3,c,c4,c7,e0,e1,h,h0,j,k6,m6,p,r,targetBad]}};{rcases e1 with e1|e1;{linarith only[E,U,a0,b1,b9,d0,e1]};{rcases I with I|I|I;{rcases A with A|A;{linarith only[A,B,E,I,K,M,Q,a4,b0,c,c3,c4,c7,d2,d4,e0,e1,e9,gradezero,j,m6,n,p,r,targetBad]};{rcases j8 with j8|j8;{linarith only[B,E,I,K,M,Q,a4,a9,b0,c,c3,c4,c7,d2,d4,e0,e9,j,j8,m6,n,p,r,targetBad,x]};{rcases c2 with c2|c2;{rcases f6 with f6|f6;{linarith only[B,K,L,N,Q,V,W,b0,b2,b7,c,c3,c4,c7,d2,d6,d9,e0,e1,e9,f6,h,j,j8,l0,m6,n,r,targetBad,w,x]};{linarith only[A,B,E,I,L,M,N,Q,V,a4,c,c2,c4,c5,c7,c9,d0,d6,e0,f6,m6,r,t,targetBad]}};{linarith only[B,N,Q,U,V,W,b2,b7,c2,c7,d0,e0,j8,l0,m6,w]}}}};{rcases j1 with j1|j1;{linarith only[B,I,K,V,a4,a7,b0,c,c3,c4,c7,d2,e0,e1,e9,gradeone,h,j,j1,m6,n,p,r,targetBad]};{rcases h3 with h3|h3;{rcases m4 with m4|m4;{rcases c1 with c1|c1|c1;{linarith only[B,I,L,U,W,a0,a3,b0,b2,b3,b7,c,c1,c7,c9,d6,e1,h3,j,j1,l0,m4,r,targetBad,w,x]};{linarith only[B,I,L,U,W,a3,b0,b2,b3,b7,c,c1,c7,c9,d6,e1,h,h3,j,j1,l0,m4,r,targetBad,w,x]};{linarith only[E,I,L,U,a0,a3,b0,c,c1,c9,d0,d6,e1,h,h3,j,m4,r,targetBad,x]}};{linarith only[B,E,I,K,N,V,W,b1,b2,b3,b7,b9,c,c7,e0,h,h3,j1,l0,m4,p,r,targetBad,x]}};{linarith only[B,I,L,U,V,a4,b0,c,c3,c4,c7,d2,d6,e1,e9,h,h3,j,j1,n,s3,targetBad,w,x]}}};{linarith only[B,E,I,K,L,N,U,V,a4,b0,c,c4,c7,d0,d6,e0,e1,h,j,m6,n,q,r,targetBad,x]}}};{linarith only[B,E,K,L,Q,U,V,a0,a4,b1,b9,c,c4,c7,d0,d6,e0,e2,h,j,m6,n,q,r,targetBad,x]}};{rcases A with A|A;{rcases e1 with e1|e1;{linarith only[A,a9,d4,e1,e2]};{rcases E with E|E|E;{rcases f6 with f6|f6;{linarith only[B,E,Q,U,V,a0,a4,b0,c,c3,c4,c7,c9,d2,e1,e9,f6,gradezero,h,j,m6,n,p,r,targetBad]};{rcases u with u|u;{linarith only[A,B,E,K,L,U,a0,a4,b0,c,c3,c4,c7,d2,d6,e2,e9,f6,h,j,n,p,r,targetBad,u,x]};{linarith only[A,B,E,L,U,a0,a4,a9,b0,c,c3,c4,c7,d2,d6,e2,e9,f6,h,j,n,p,targetBad,u,x]}}};{rcases j1 with j1|j1;{linarith only[A,B,E,a0,a4,a9,b0,c,c3,c4,c7,c9,d2,d4,e9,gradeone,h,h1,j,j1,m6,n,p,r,targetBad]};{rcases I with I|I|I;{linarith only[A,B,E,I,L,Q,U,a0,a4,a9,b0,c,c3,c4,c7,c9,d2,d6,e9,h1,j,j1,m6,n,r,targetBad,x]};{linarith only[A,B,E,I,L,U,a0,a4,a9,b0,c,c3,c4,c7,c9,d1,d2,d6,e9,h,h1,j1,m6,n,r,targetBad,x]};{linarith only[A,B,E,I,L,N,U,a0,a4,a9,b0,c,c3,c4,c7,c9,d0,d2,d6,e9,h,h1,m6,n,r,targetBad,x]}}};{linarith only[A,B,E,L,Q,U,a0,a4,a9,c,c3,c4,c7,c9,d0,d2,d6,e2,e9,h,h1,j,m6,n,r,targetBad,x]}}};{rcases g1 with g1|g1;{rcases E with E|E|E;{rcases f0 with f0|f0;{rcases r7 with r7|r7;{rcases c2 with c2|c2;{linarith only[A,B,E,L,U,V,a4,c,c2,c4,c5,c7,c9,d1,d6,f0,g1,h,m6,p,r,r7,t,targetBad]};{linarith only[A,B,E,K,L,N,U,V,a4,b0,c,c2,c4,c7,d6,h,n,p,q,r,r7,targetBad,w,x]}};{linarith only[A,B,E,K,L,M,N,V,a4,c,c4,c7,d6,f0,g1,h,j,n,p,q,r,r7,targetBad,x]}};{rcases j8 with j8|j8;{rcases e5 with e5|e5;{linarith only[A,B,E,L,U,V,hx62,a4,b0,c,c3,c4,c7,c9,d2,d6,e5,e9,gradezero,h,j,j8,m6,n,p,r,targetBad]};{linarith only[A,B,E,L,U,V,a4,b0,c,c3,c4,c7,c9,d2,d6,e5,e9,h,j,j8,m6,n,p,r,targetBad,x]}};{linarith only[A,B,E,K,U,V,a4,b0,c,c3,c4,c7,d2,e2,e9,f0,h,j,j8,n,p,r,targetBad,x]}}};{rcases f0 with f0|f0;{rcases I with I|I|I;{rcases j8 with j8|j8;{linarith only[E,a9,d4,f0,j8]};{rcases r7 with r7|r7;{rcases f6 with f6|f6;{linarith only[E,I,M,N,Q,V,hx62,a0,b0,b1,b2,b9,c,c4,c9,f6,h0,j8,k6,m6,p,r,targetBad]};{rcases c2 with c2|c2;{linarith only[A,B,E,I,K,L,M,Q,V,a4,c,c2,c4,c5,c7,c9,d0,d6,f6,g1,m6,r,t,targetBad]};{rcases u with u|u;{rcases j1 with j1|j1;{rcases e6 with e6|e6;{linarith only[A,I,K,N,V,b0,c,c2,c3,d0,d7,e6,j1,p,q,r,r7,targetBad,w,x]};{linarith only[A,B,I,K,L,N,Q,a4,b0,c,c2,c4,c7,d2,d6,e6,h,j,j1,n,p,r,r7,targetBad,u,w,x]}};{linarith only[A,B,I,K,L,N,Q,V,a4,c,c4,c7,d0,d6,f0,g1,h1,j1,m6,n,q,r,targetBad,w,x]}};{linarith only[A,B,I,L,V,a0,a4,b0,c,c2,c4,c5,c7,d0,d6,j,n,p,q,r7,targetBad,u,w]}}}};{linarith only[B,E,I,K,M,Q,V,a0,a4,b0,c,c4,c7,j,n,p,q,r,r7,targetBad,x]}}};{linarith only[A,B,E,I,L,V,hx62,a0,b0,b1,b2,b9,c,c7,c9,d1,d6,f0,h,h1,j5,l0,m6,p,r,targetBad]};{linarith only[A,B,E,I,K,L,N,U,V,a4,b0,c,c4,c7,d0,d4,d6,h,j,n,q,r,targetBad,x]}};{rcases I with I|I|I;{rcases r7 with r7|r7;{linarith only[B,E,I,M,a0,a4,b0,c,c3,c4,c7,c9,d2,e9,f0,gradezero,j,m6,n,p,r,r7,targetBad,x]};{linarith only[B,E,I,K,M,Q,V,a0,a4,b0,c,c4,c7,j,n,p,q,r,r7,targetBad,x]}};{rcases j1 with j1|j1;{linarith only[B,E,I,V,a0,a3,a4,b0,c,c3,c4,c7,c9,d2,e9,f0,gradeone,h,j,j1,m6,n,p,r,targetBad]};{linarith only[B,E,I,K,L,N,U,V,a0,a4,b0,c,c3,c4,c7,d0,d1,d2,d6,e9,f0,h,h1,j1,m6,n,r,targetBad,x]}};{linarith only[B,E,I,K,L,N,U,V,a0,a4,b0,c,c3,c4,c7,d0,d2,d6,e9,f0,h,h1,m6,n,r,targetBad,x]}}};{linarith only[E,g1]}};{linarith only[A,B,K,L,Q,U,V,a0,a4,b1,b9,c,c4,c7,d0,d6,e2,g1,gradeone,h,j,n,q,r,targetBad]}}}}

private theorem branch62r_9 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ P rA rB rC:ℤ}
 (A:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁) (B:0≤ -l-2*a+o-4*R+2*g-2*yr) (C:0≤ yr-uu)
 (E:0≤ -e∨0≤ -g₁∧0≤ 2*d-o∨0≤ -1+g₁∧0≤ -1-2*d+o) (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P) (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (J:0≤ a-o+2*R-T-2*g+uu) (K:0≤ 1+yy+v-g+zz) (L:0≤ 1+4*T+π₀)
 (M:0≤ i) (N:0≤ 1-z) (Q:0≤ k+2*i-m)
 (U:0≤ -i+e) (V:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m) (W:0≤ 1-i-H)
 (hx62:0≤ d+P) (a0:0≤ a) (a3:0≤ -2*l+4*i+3*m)
 (a4:0≤ H) (a7:0≤ k+2*i) (a9:0≤ 2*o+4*g-m)
 (b0:0≤ g₁) (b1:0≤ -a+2*o+i+y) (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (b3:0≤ g) (b7:0≤ k-2*a-4*R+4*H-2*xr) (b9:0≤ 1-y)
 (c:0≤ -s-T-g₁) (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m) (c2:0≤ -d∨0≤ -1+d)
 (c3:0≤ -yy) (c4:0≤ -xr+yr∨0≤ yr) (c5:0≤ i+R-g+P)
 (c7:0≤ -k+2*a+4*R-4*H+2*xr) (c9:0≤ yy+v-g+zz+rB) (d0:0≤ 1-e)
 (d1:0≤ z) (d2:0≤ yy+v-g+rA) (d4:0≤ m)
 (d6:0≤ 4*i-e+4*m-π₀) (d7:0≤ 1-rA) (d9:0≤ -H+e)
 (e0:0≤ 1-rB) (e1:0≤ -1-d∨0≤ d) (e2:0≤ 1+2*d-o)
 (e5:0≤ -m∨0≤ -1+m) (e6:0≤ -k+3*yy+g+rA∨0≤ -2+k-3*yy-g-rA) (e9:0≤ yy+g-rA)
 (f0:0≤ -1-d+2*g∨0≤ d-2*g) (f6:0≤ -k-2*i∨0≤ -2+k+2*i) (g1:0≤ -g₁∨0≤ -1+g₁)
 (gradeone:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*v+4*yy) (gradezero:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+4*yy-R+2*v+P) (h:0≤ i-b)
 (h0:0≤ yy+v-g+xr-yr+zz+rC) (h1:0≤ rB) (h3:0≤ -4-k+2*o+2*R∨0≤ k-2*o-2*R)
 (j:0≤ a-z) (j1:0≤ -i∨0≤ -1+i) (j5:0≤ -xr)
 (j8:0≤ -g∨0≤ -1+g) (k6:0≤ -yr-rC) (l0:0≤ k+l-o+4*H-2*g)
 (m4:0≤ -a-o-T-4*g₁-rB∨0≤ -2+a+o+T+4*g₁+rB) (m6:0≤ -4-k+2*z+2*rB∨0≤ k-2*z-2*rB) (n:0≤ yy)
 (n9:0≤ -H∨0≤ -1+H) (p:0≤ k+3*i+T) (p7:0≤ rC)
 (q:0≤ 1+yy+v-g) (r:0≤ -a+o+yy-R+g-zz) (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁)
 (s3:0≤ 1+4*R-e+π₀) (t:0≤ -k+2*o+2*R) (targetBad:83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v≤ -1)
 (u:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m) (w:0≤ -2*d+o) (x:0≤ -d+P):False:=by
 rcases c4 with c4|c4;{exact branch62r_8 A B E F I K L M N Q U V W hx62 a0 a3 a4 a7 a9 b0 b1 b2 b3 b7 b9 c c1 c2 c3 c4 c5 c7 c9 d0 d1 d2 d4 d6 d7 d9 e0 e1 e2 e5 e6 e9 f0 f6 g1 gradeone gradezero h h0 h1 h3 j j1 j5 j8 k6 l0 m4 m6 n n9 p q r r7 s3 t targetBad u w x};{rcases e1 with e1|e1;{linarith only[B,C,J,W,a0,a9,b1,b9,c4,d4,e1,e2,l0,p,t]};{rcases c1 with c1|c1|c1;{rcases A with A|A;{linarith only[A,B,F,M,a0,a4,b0,c,c1,c3,c4,c7,d2,e1,e9,j,j5,n,p,targetBad,x]};{rcases j8 with j8|j8;{linarith only[B,F,M,a0,a4,b0,c,c1,c3,c4,c7,d2,e1,e9,j,j5,j8,n,p,targetBad,x]};{rcases n9 with n9|n9;{rcases E with E|E|E;{rcases V with V|V;{linarith only[A,B,E,L,M,N,V,c,c1,c4,c5,d6,e1,j,j8,l0,n,n9,p,q,targetBad,w]};{rcases c2 with c2|c2;{linarith only[A,B,E,L,M,N,V,a4,c,c1,c2,c4,c5,c7,d6,e2,h0,j,j5,j8,k6,p,r,targetBad]};{linarith only[A,B,L,M,Q,U,V,a0,a4,b0,c,c1,c2,c4,c7,d6,j,j5,n,p,q,targetBad,w,x]}}};{rcases c2 with c2|c2;{linarith only[A,B,C,E,J,L,c2,c4,d0,d6,j8,l0,n9,t]};{linarith only[A,B,C,J,L,M,Q,U,a0,a4,b0,c,c1,c2,c4,c7,d6,j,j5,n,p,q,targetBad,w,x]}};{linarith only[B,C,E,J,M,a0,a4,c,c1,c4,c5,c7,e1,e2,j,j5,n,p,q,targetBad]}};{linarith only[A,B,C,J,L,M,b0,c,c1,c4,c7,d0,d4,d6,e1,j,j5,n,n9,p,q,targetBad,w,x]}}}};{rcases n9 with n9|n9;{rcases I with I|I|I;{rcases j8 with j8|j8;{linarith only[B,I,M,N,Q,a4,b0,c,c1,c3,c4,c5,c7,d2,d4,e1,e2,e9,j5,j8,n,p,targetBad]};{rcases A with A|A;{linarith only[A,j8]};{rcases E with E|E|E;{rcases V with V|V;{linarith only[A,B,I,L,M,N,Q,U,V,b2,b7,c,c1,c4,c5,c7,d6,h0,j8,k6,l0,n,n9,q,r,targetBad,w]};{rcases c2 with c2|c2;{linarith only[A,B,E,I,L,M,N,V,a4,c,c1,c2,c4,c5,c7,d6,e2,h0,j5,j8,k6,p,r,targetBad]};{linarith only[B,I,M,N,Q,V,a4,b0,c,c1,c2,c4,c5,c7,e2,j5,n,p,q,targetBad]}}};{rcases c2 with c2|c2;{linarith only[B,C,E,J,U,b7,c1,c2,c4,c7,d0,j8,k6,l0,n9,p,p7,t]};{linarith only[B,C,E,I,J,M,N,a4,b0,c,c1,c2,c4,c5,c7,j5,n,p,q,targetBad]}};{linarith only[B,C,E,I,J,M,N,a4,c,c1,c4,c5,c7,e1,e2,j5,n,p,q,targetBad]}}}};{linarith only[B,I,L,N,U,a3,b0,b7,c,c1,c4,c5,c7,d0,d6,e2,h,h0,k6,l0,n9,r,s3,targetBad]};{linarith only[B,C,I,J,L,N,U,a4,b0,c,c1,c4,c5,c7,d0,d6,e1,e2,h,j5,n,q,targetBad]}};{linarith only[B,C,J,L,N,Q,W,b0,c,c1,c4,c5,c7,d6,d9,e1,e2,h,j5,n,n9,q,targetBad]}};{linarith only[B,C,J,L,N,U,a0,a4,b0,c,c1,c4,c5,c7,d0,d6,e1,e2,h,j5,n,q,targetBad]}}}

private theorem branch62r_10 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (A:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁) (B:0≤ -l-2*a+o-4*R+2*g-2*yr) (C:0≤ yr-uu)
 (E:0≤ -e∨0≤ -g₁∧0≤ 2*d-o∨0≤ -1+g₁∧0≤ -1-2*d+o) (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P) (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (J:0≤ a-o+2*R-T-2*g+uu) (K:0≤ 1+yy+v-g+zz) (L:0≤ 1+4*T+π₀)
 (M:0≤ i) (N:0≤ 1-z) (Q:0≤ k+2*i-m)
 (U:0≤ -i+e) (V:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m) (W:0≤ 1-i-H)
 (hx62:0≤ d+P) (a0:0≤ a) (a1:0≤ zd)
 (a3:0≤ -2*l+4*i+3*m) (a4:0≤ H) (a7:0≤ k+2*i)
 (a9:0≤ 2*o+4*g-m) (b0:0≤ g₁) (b1:0≤ -a+2*o+i+y)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr) (b3:0≤ g) (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b9:0≤ 1-y) (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁) (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m)
 (c2:0≤ -d∨0≤ -1+d) (c3:0≤ -yy) (c4:0≤ -xr+yr∨0≤ yr)
 (c5:0≤ i+R-g+P) (c7:0≤ -k+2*a+4*R-4*H+2*xr) (c9:0≤ yy+v-g+zz+rB)
 (d0:0≤ 1-e) (d1:0≤ z) (d2:0≤ yy+v-g+rA)
 (d4:0≤ m) (d6:0≤ 4*i-e+4*m-π₀) (d7:0≤ 1-rA)
 (d9:0≤ -H+e) (e0:0≤ 1-rB) (e1:0≤ -1-d∨0≤ d)
 (e2:0≤ 1+2*d-o) (e5:0≤ -m∨0≤ -1+m) (e6:0≤ -k+3*yy+g+rA∨0≤ -2+k-3*yy-g-rA)
 (e9:0≤ yy+g-rA) (f0:0≤ -1-d+2*g∨0≤ d-2*g) (f6:0≤ -k-2*i∨0≤ -2+k+2*i)
 (g1:0≤ -g₁∨0≤ -1+g₁) (gradeone:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*v+4*yy) (gradezero:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+4*yy-R+2*v+P)
 (h:0≤ i-b) (h0:0≤ yy+v-g+xr-yr+zz+rC) (h1:0≤ rB)
 (h3:0≤ -4-k+2*o+2*R∨0≤ k-2*o-2*R) (j:0≤ a-z) (j1:0≤ -i∨0≤ -1+i)
 (j5:0≤ -xr) (j8:0≤ -g∨0≤ -1+g) (k6:0≤ -yr-rC)
 (l0:0≤ k+l-o+4*H-2*g) (m4:0≤ -a-o-T-4*g₁-rB∨0≤ -2+a+o+T+4*g₁+rB) (m6:0≤ -4-k+2*z+2*rB∨0≤ k-2*z-2*rB)
 (n:0≤ yy) (n9:0≤ -H∨0≤ -1+H) (p:0≤ k+3*i+T)
 (p7:0≤ rC) (q:0≤ 1+yy+v-g) (r:0≤ -a+o+yy-R+g-zz)
 (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁) (s3:0≤ 1+4*R-e+π₀) (t:0≤ -k+2*o+2*R)
 (targetBad:83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v≤ -1) (u:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m) (w:0≤ -2*d+o)
 (x:0≤ -d+P):False:=by
 rcases c with c|c|c;{rcases e1 with e1|e1;{linarith only[K,Q,a0,a3,b1,b9,c,c3,d2,d4,e1,e2,e9,gradezero,h,j,n,p,r,targetBad]};{rcases h3 with h3|h3;{linarith only[B,C,J,K,M,Q,a0,b3,c,c3,d2,d4,e1,e9,h,h3,j,n,p,r,targetBad,x]};{linarith only[B,C,J,M,Q,a9,c,c3,d2,d4,e1,e9,h,h3,j,n,p,targetBad,w,x]}}};{rcases e1 with e1|e1;{linarith only[Q,U,a1,a3,a9,c,d0,d4,e1,e2,gradeone,h,j,n,p,q,t,targetBad]};{rcases h3 with h3|h3;{linarith only[B,C,J,N,Q,U,a1,b3,b7,c,d0,d4,d9,e1,gradeone,h,h0,h3,j,j5,k6,p,r,targetBad]};{rcases n9 with n9|n9;{rcases j1 with j1|j1;{linarith only[B,C,F,J,M,Q,a1,b3,c,c3,d2,d4,e1,e9,h,j,j1,l0,n,n9,p,t,targetBad]};{rcases f6 with f6|f6;{linarith only[Q,U,d6,e1,f6,h3,j1,s3,w]};{linarith only[B,C,J,L,Q,U,a1,b3,c,c3,c5,d0,d2,d6,e2,e9,f6,h,j,n,s3,t,targetBad]}}};{linarith only[B,C,J,L,Q,W,a1,a9,c,c3,c5,d2,d4,d6,d9,e2,e9,h,j,n,n9,s3,t,targetBad]}}}};{exact branch62r_9 A B C E F I J K L M N Q U V W hx62 a0 a3 a4 a7 a9 b0 b1 b2 b3 b7 b9 c c1 c2 c3 c4 c5 c7 c9 d0 d1 d2 d4 d6 d7 d9 e0 e1 e2 e5 e6 e9 f0 f6 g1 gradeone gradezero h h0 h1 h3 j j1 j5 j8 k6 l0 m4 m6 n n9 p p7 q r r7 s3 t targetBad u w x}

private theorem branch62r_11 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (A:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁) (B:0≤ -l-2*a+o-4*R+2*g-2*yr) (C:0≤ yr-uu∨0≤ yr-zz)
 (E:0≤ -e∨0≤ -g₁∧0≤ 2*d-o∨0≤ -1+g₁∧0≤ -1-2*d+o) (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P) (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (J:0≤ a-o+2*R-T-2*g+uu) (K:0≤ 1+yy+v-g+zz) (L:0≤ 1+4*T+π₀)
 (M:0≤ i) (N:0≤ 1-z) (Q:0≤ k+2*i-m)
 (U:0≤ -i+e) (V:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m) (W:0≤ 1-i-H)
 (hx62:0≤ d+P) (a0:0≤ a) (a1:0≤ zd)
 (a3:0≤ -2*l+4*i+3*m) (a4:0≤ H) (a7:0≤ k+2*i)
 (a9:0≤ 2*o+4*g-m) (b0:0≤ g₁) (b1:0≤ -a+2*o+i+y)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr) (b3:0≤ g) (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b9:0≤ 1-y) (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁) (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m)
 (c2:0≤ -d∨0≤ -1+d) (c3:0≤ -yy) (c4:0≤ -xr+yr∨0≤ yr)
 (c5:0≤ i+R-g+P) (c7:0≤ -k+2*a+4*R-4*H+2*xr) (c8:0≤ a-o-yy+R-g+zz)
 (c9:0≤ yy+v-g+zz+rB) (d0:0≤ 1-e) (d1:0≤ z)
 (d2:0≤ yy+v-g+rA) (d4:0≤ m) (d6:0≤ 4*i-e+4*m-π₀)
 (d7:0≤ 1-rA) (d9:0≤ -H+e) (e0:0≤ 1-rB)
 (e1:0≤ -1-d∨0≤ d) (e2:0≤ 1+2*d-o) (e5:0≤ -m∨0≤ -1+m)
 (e6:0≤ -k+3*yy+g+rA∨0≤ -2+k-3*yy-g-rA) (e9:0≤ yy+g-rA) (f0:0≤ -1-d+2*g∨0≤ d-2*g)
 (f6:0≤ -k-2*i∨0≤ -2+k+2*i) (g1:0≤ -g₁∨0≤ -1+g₁) (gradeone:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*v+4*yy)
 (gradezero:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+4*yy-R+2*v+P) (h:0≤ i-b) (h0:0≤ yy+v-g+xr-yr+zz+rC)
 (h1:0≤ rB) (h3:0≤ -4-k+2*o+2*R∨0≤ k-2*o-2*R) (j:0≤ a-z)
 (j1:0≤ -i∨0≤ -1+i) (j5:0≤ -xr) (j8:0≤ -g∨0≤ -1+g)
 (k6:0≤ -yr-rC) (l0:0≤ k+l-o+4*H-2*g) (m4:0≤ -a-o-T-4*g₁-rB∨0≤ -2+a+o+T+4*g₁+rB)
 (m6:0≤ -4-k+2*z+2*rB∨0≤ k-2*z-2*rB) (n:0≤ yy) (n9:0≤ -H∨0≤ -1+H)
 (p:0≤ k+3*i+T) (p7:0≤ rC) (q:0≤ 1+yy+v-g)
 (r:0≤ -a+o+yy-R+g-zz) (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁) (s2:0≤ s)
 (s3:0≤ 1+4*R-e+π₀) (t:0≤ -k+2*o+2*R) (targetBad:83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v≤ -1)
 (u:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m) (w:0≤ -2*d+o) (x:0≤ -d+P):False:=by
 rcases C with C|C;{exact branch62r_10 A B C E F I J K L M N Q U V W hx62 a0 a1 a3 a4 a7 a9 b0 b1 b2 b3 b7 b9 c c1 c2 c3 c4 c5 c7 c9 d0 d1 d2 d4 d6 d7 d9 e0 e1 e2 e5 e6 e9 f0 f6 g1 gradeone gradezero h h0 h1 h3 j j1 j5 j8 k6 l0 m4 m6 n n9 p p7 q r r7 s3 t targetBad u w x};{rcases c with c|c|c;{rcases e1 with e1|e1;{linarith only[B,C,W,a0,a9,b1,b9,c8,d4,e1,e2,l0,n,t]};{linarith only[B,C,M,Q,a3,c,c3,c8,d2,d4,e1,e9,h,j,n,p,targetBad,w,x]}};{rcases j1 with j1|j1;{rcases e1 with e1|e1;{linarith only[Q,U,a1,c,d6,e1,e2,j1,s2,s3,t]};{rcases n9 with n9|n9;{rcases V with V|V;{linarith only[F,Q,V,a1,a3,b3,c,c3,d2,e1,e9,h,j,j1,l0,n,n9,p,t,targetBad]};{linarith only[F,Q,V,a1,a3,b3,c,c3,d2,e1,e9,h,j,j1,l0,n,n9,p,t,targetBad]}};{linarith only[N,Q,a1,a3,a4,a9,c,c3,c5,c7,d2,d6,d9,e1,e9,h,j,j1,j5,n,n9,p,s3,targetBad,w]}}};{rcases u with u|u;{linarith only[B,C,L,U,W,hx62,a1,a9,b7,c,c8,d6,e2,h,h0,j,j1,k6,l0,n,s3,t,targetBad,u]};{linarith only[B,C,U,W,c7,c8,d6,j1,j5,l0,n,s3,t,u]}}};{rcases e1 with e1|e1;{linarith only[B,C,W,a0,a9,b1,b9,c8,d4,e1,e2,l0,n,t]};{rcases j1 with j1|j1;{linarith only[B,C,M,b0,c,c3,c8,d2,e1,e9,h,j,j1,n,p,t,targetBad,w,x]};{rcases u with u|u;{linarith only[B,C,L,U,W,a9,b0,c,c8,d2,d6,e1,e9,h,j,j1,l0,n,s3,t,targetBad,u,x]};{linarith only[B,C,U,W,c7,c8,d6,j1,j5,l0,n,s3,t,u]}}}}}

private theorem branch62r_12 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (A:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁) (B:0≤ -l-2*a+o-4*R+2*g-2*yr) (C:0≤ yr-uu∨0≤ yr-zz)
 (E:0≤ -e∨0≤ -g₁∧0≤ 2*d-o∨0≤ -1+g₁∧0≤ -1-2*d+o) (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P) (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (J:0≤ a-o+2*R-T-2*g+uu) (K:0≤ 1+yy+v-g+zz) (L:0≤ 1+4*T+π₀)
 (M:0≤ i) (N:0≤ 1-z) (Q:0≤ k+2*i-m)
 (U:0≤ -i+e) (V:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m) (W:0≤ 1-i-H)
 (hx62:0≤ d+P) (a0:0≤ a) (a1:0≤ zd)
 (a2:0≤ uu-zz∨0≤ -yr+uu) (a3:0≤ -2*l+4*i+3*m) (a4:0≤ H)
 (a7:0≤ k+2*i) (a8:0≤ -a+o-2*R+T+2*g-uu) (a9:0≤ 2*o+4*g-m)
 (b0:0≤ g₁) (b1:0≤ -a+2*o+i+y) (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (b3:0≤ g) (b4:0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁) (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b8:0≤ 2*a+2*i+4*R+m) (b9:0≤ 1-y) (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m) (c2:0≤ -d∨0≤ -1+d) (c3:0≤ -yy)
 (c4:0≤ -xr+yr∨0≤ yr) (c5:0≤ i+R-g+P) (c7:0≤ -k+2*a+4*R-4*H+2*xr)
 (c8:0≤ a-o-yy+R-g+zz) (c9:0≤ yy+v-g+zz+rB) (d0:0≤ 1-e)
 (d1:0≤ z) (d2:0≤ yy+v-g+rA) (d4:0≤ m)
 (d6:0≤ 4*i-e+4*m-π₀) (d7:0≤ 1-rA) (d9:0≤ -H+e)
 (e0:0≤ 1-rB) (e1:0≤ -1-d∨0≤ d) (e2:0≤ 1+2*d-o)
 (e5:0≤ -m∨0≤ -1+m) (e6:0≤ -k+3*yy+g+rA∨0≤ -2+k-3*yy-g-rA) (e9:0≤ yy+g-rA)
 (f0:0≤ -1-d+2*g∨0≤ d-2*g) (f4:0≤ -2-uu+rB∨0≤ uu-rB) (f6:0≤ -k-2*i∨0≤ -2+k+2*i)
 (g1:0≤ -g₁∨0≤ -1+g₁) (gradeone:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*v+4*yy) (gradezero:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+4*yy-R+2*v+P)
 (h:0≤ i-b) (h0:0≤ yy+v-g+xr-yr+zz+rC) (h1:0≤ rB)
 (h3:0≤ -4-k+2*o+2*R∨0≤ k-2*o-2*R) (j:0≤ a-z) (j1:0≤ -i∨0≤ -1+i)
 (j5:0≤ -xr∨0≤ -1+xr) (j8:0≤ -g∨0≤ -1+g) (k6:0≤ -yr-rC)
 (l0:0≤ k+l-o+4*H-2*g) (m4:0≤ -a-o-T-4*g₁-rB∨0≤ -2+a+o+T+4*g₁+rB) (m6:0≤ -4-k+2*z+2*rB∨0≤ k-2*z-2*rB)
 (n:0≤ yy) (n9:0≤ -H∨0≤ -1+H) (p:0≤ k+3*i+T)
 (p7:0≤ rC) (q:0≤ 1+yy+v-g) (r:0≤ -a+o+yy-R+g-zz)
 (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁) (s2:0≤ s) (s3:0≤ 1+4*R-e+π₀)
 (t:0≤ -k+2*o+2*R) (targetBad:83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v≤ -1) (u:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (w:0≤ -2*d+o) (x:0≤ -d+P):False:=by
 rcases j5 with j5|j5;{exact branch62r_11 A B C E F I J K L M N Q U V W hx62 a0 a1 a3 a4 a7 a9 b0 b1 b2 b3 b7 b9 c c1 c2 c3 c4 c5 c7 c8 c9 d0 d1 d2 d4 d6 d7 d9 e0 e1 e2 e5 e6 e9 f0 f6 g1 gradeone gradezero h h0 h1 h3 j j1 j5 j8 k6 l0 m4 m6 n n9 p p7 q r r7 s2 s3 t targetBad u w x};{rcases b4 with b4|b4;{rcases u with u|u;{rcases j1 with j1|j1;{rcases e1 with e1|e1;{linarith only[a0,b1,b9,e1,e2,j1]};{rcases c4 with c4|c4;{linarith only[c4,j5,k6,p7]};{rcases c with c|c|c;{rcases E with E|E|E;{linarith only[E,M,N,Q,a0,a3,b2,b7,c,c3,c5,d2,d9,e2,e9,h,j1,j5,k6,n,p,p7,t,targetBad,u]};{linarith only[B,E,M,Q,a0,a3,b4,c,c3,c4,c5,d2,d4,e1,e9,h,j,j1,n,p,targetBad,w]};{linarith only[B,E,M,Q,a0,a3,b7,c,c3,c4,c5,d0,d2,d4,d9,e1,e9,h,j,j1,j5,n,p,targetBad]}};{linarith only[F,M,Q,a0,a1,a3,b2,b3,b7,c,c3,d2,d6,d9,e1,e9,h,j,j1,j5,k6,n,p,p7,s3,t,targetBad]};{linarith only[B,M,b0,b4,c,c3,c4,d2,e1,e9,h,j,j1,n,p,t,targetBad,w,x]}}}};{rcases c with c|c|c;{linarith only[L,Q,U,W,a0,a3,b7,c,c3,c5,d2,d4,d6,e2,e9,h,j,j1,j5,n,t,targetBad,u]};{linarith only[N,Q,U,W,a1,a3,b3,b7,b8,c,c3,c5,d2,d6,e2,e9,h,j1,j5,n,p,s3,t,targetBad]};{linarith only[L,N,Q,U,W,a3,b4,b7,c,c3,c5,d2,d6,e9,h,j,j1,j5,n,q,t,targetBad,u,w]}}};{rcases e5 with e5|e5;{rcases e1 with e1|e1;{linarith only[Q,W,a0,b1,b7,b9,d4,e1,e2,j5,t]};{rcases c4 with c4|c4;{linarith only[c4,j5,k6,p7]};{rcases c with c|c|c;{linarith only[B,L,M,Q,U,a0,b3,c,c3,c4,c5,d2,d4,d6,e1,e9,h,j,n,targetBad,u,w]};{rcases j1 with j1|j1;{linarith only[B,M,Q,a1,b3,b7,c,c3,c4,d2,d6,d9,e1,e5,e9,gradeone,h,j,j1,j5,n,p,s3,targetBad,u,w]};{linarith only[B,N,W,a1,a9,b1,b3,b7,b9,c,c3,c4,d2,e1,e5,e9,gradeone,h,j1,j5,n,p,targetBad,u]}};{rcases j1 with j1|j1;{linarith only[B,M,b0,b4,c,c3,c4,d2,e1,e9,h,j,j1,n,p,t,targetBad,w,x]};{linarith only[B,L,U,W,a0,b3,b4,b7,c,c3,c4,d2,d6,e5,e9,h,j,j1,j5,n,t,targetBad,u,w,x]}}}}};{rcases e1 with e1|e1;{linarith only[M,Q,W,a0,b7,e1,e2,e5,j5,t]};{rcases c4 with c4|c4;{linarith only[c4,j5,k6,p7]};{rcases f6 with f6|f6;{linarith only[Q,e5,f6]};{rcases c with c|c|c;{linarith only[B,L,M,N,Q,U,a0,a9,c,c3,c4,d2,d6,e1,e9,f6,h,n,t,targetBad,u,x]};{linarith only[B,F,L,N,Q,U,a0,a1,b3,c,c3,c4,d0,d2,d6,e1,e9,f6,h,n,t,targetBad,u]};{rcases I with I|I|I;{linarith only[B,I,L,N,U,b4,c,c3,c4,c5,d2,d6,e1,e9,f6,h,j,n,p,t,targetBad,u,w]};{linarith only[I,e5]};{linarith only[B,I,L,N,U,b4,c,c3,c4,c5,d0,d2,d6,e1,e9,f6,h,j,n,t,targetBad,u,w]}}}}}}}};{rcases c2 with c2|c2;{rcases f4 with f4|f4;{rcases c with c|c|c;{rcases c4 with c4|c4;{linarith only[c4,j5,k6,p7]};{linarith only[B,J,M,Q,W,hx62,a0,b7,c,c3,c4,d2,d4,e0,e2,e9,f4,h,j,j5,n,p,t,targetBad]}};{linarith only[F,J,N,Q,W,a1,a3,a9,b1,b7,b9,c,c3,d2,d6,d9,e0,e2,e9,f4,h,j,j5,n,p,s3,targetBad]};{rcases c4 with c4|c4;{linarith only[c4,j5,k6,p7]};{rcases a2 with a2|a2;{linarith only[B,K,N,Q,U,hx62,a2,a8,b0,b1,b9,c,c4,c8,d0,d4,e0,e2,f4,h,n,p,t,targetBad]};{linarith only[a2,c4,e0,f4]}}}};{rcases e1 with e1|e1;{linarith only[Q,W,a0,a3,a9,b1,b2,b7,b9,e1,e2,j5,k6,p7,t]};{rcases C with C|C;{rcases j1 with j1|j1;{rcases c with c|c|c;{linarith only[B,C,F,J,M,Q,a0,a9,c,c3,d2,d4,e1,e9,f4,h,h1,j,j1,n,p,targetBad,w]};{linarith only[B,C,J,M,Q,a1,a9,b3,b7,c,c5,c9,d6,d9,e1,f4,h,j,j1,j5,k6,p,p7,r,s3,t,targetBad]};{rcases f6 with f6|f6;{linarith only[B,C,J,a0,a9,b0,b3,c,c5,c9,d4,e1,f4,f6,h,j,j1,k6,p,p7,r,targetBad]};{rcases E with E|E|E;{rcases A with A|A;{linarith only[A,B,C,M,a0,a8,b0,c,c2,c3,c5,d2,e2,e9,f4,f6,h,h1,j,j1,n,t,targetBad]};{linarith only[A,B,C,E,J,L,M,b7,c,c2,c3,c5,d2,d6,d9,e2,e9,f4,f6,h,h1,j,j1,j5,n,p,t,targetBad]}};{rcases A with A|A;{linarith only[A,B,C,E,L,M,U,a0,a3,a9,b0,b3,c,c2,c5,d6,e1,f4,f6,h,h1,j,j1,n,q,targetBad,w]};{linarith only[A,B,C,E,J,L,M,N,Q,c,c2,d0,d6,f4,f6,h,h1,j1,n,q,t,targetBad,x]}};{linarith only[B,C,E,J,a0,b7,c,c2,c3,c5,d0,d2,d9,e2,e9,f4,h,h1,j,j1,j5,n,p,t,targetBad]}}}};{rcases c with c|c|c;{linarith only[B,C,F,J,L,Q,U,W,a0,b7,c,c3,d2,d4,d6,e1,e9,f4,h,h1,j,j1,j5,n,t,targetBad]};{linarith only[B,C,J,L,Q,U,W,a1,a9,b3,b7,c,c3,d2,d6,e1,e9,h,j,j1,j5,k6,n,p7,t,targetBad,x]};{rcases E with E|E|E;{linarith only[E,U,j1]};{linarith only[C,E,J,W,a0,b3,b7,c2,j1,j5,k6,p,p7,t]};{linarith only[B,C,E,J,U,a0,c,c2,c3,d0,d2,e2,e9,f4,gradeone,h,h1,j,n,p,q,t,targetBad]}}}};{rcases c with c|c|c;{linarith only[B,C,M,Q,a3,c,c3,c8,d2,d4,e1,e9,gradeone,h,j,n,p,targetBad,w]};{rcases n9 with n9|n9;{linarith only[C,b3,b7,c8,j5,k6,n,n9,p7,t]};{linarith only[B,C,Q,W,a1,c,c3,c8,d2,d6,d9,e1,e9,h,j,n,n9,p,s2,s3,t,targetBad,x]}};{rcases n9 with n9|n9;{linarith only[C,b3,b7,c8,j5,k6,n,n9,p7,t]};{linarith only[B,C,Q,W,a8,b0,b4,c,c5,c8,c9,d6,d9,e1,f4,h,j,k6,n,n9,p,p7,s3,t,targetBad,w]}}}}}};{rcases c with c|c|c;{linarith only[M,Q,W,a0,a3,b7,c,c2,c3,d2,d4,e9,h,j,j5,n,p,targetBad,w,x]};{linarith only[M,N,Q,U,a1,a3,b3,b8,c,c2,c3,c5,d2,d6,e9,h,j,n,p,s3,targetBad,w]};{rcases c4 with c4|c4;{linarith only[c4,j5,k6,p7]};{rcases a2 with a2|a2;{linarith only[M,N,Q,W,a2,a3,a8,b2,b4,b7,c,c2,c5,c8,d9,h,j5,k6,n,p,p7,q,t,targetBad,w]};{rcases C with C|C;{rcases I with I|I|I;{rcases u with u|u;{rcases n9 with n9|n9;{linarith only[B,C,I,J,L,M,U,a0,b0,b7,c,c2,c5,d6,e2,j,j5,k6,n,n9,p7,q,targetBad,u]};{linarith only[B,C,I,J,L,M,a0,b0,b4,c,c2,c4,c5,d6,d9,j,n,n9,p,q,targetBad,w]}};{rcases A with A|A;{linarith only[A,B,I,M,Q,U,a0,a2,a8,a9,b4,c,c2,c3,c4,d2,e9,j,n,targetBad,u,w,x]};{rcases n9 with n9|n9;{rcases r7 with r7|r7;{rcases j1 with j1|j1;{linarith only[A,B,I,M,Q,a0,a2,a8,b4,b7,c,c2,c4,c5,j,j1,j5,n,n9,q,r7,t,targetBad,u,w,x]};{linarith only[A,B,I,M,Q,U,a0,a2,a8,b4,c,c2,c4,c5,j,j1,n,q,targetBad,u,w,x]}};{linarith only[A,B,I,M,Q,U,a0,a2,a8,b4,c,c3,c4,d2,e9,j,n,q,r7,t,targetBad,u,x]}};{linarith only[A,B,I,M,Q,a0,a2,a8,b4,c,c2,c4,c5,d9,j,n,n9,q,targetBad,u,w,x]}}}};{linarith only[B,C,I,J,L,U,a0,b0,b3,b7,c,c2,c3,d0,d2,d6,d9,e9,h,j,j5,k6,n,p7,targetBad,w,x]};{linarith only[B,C,I,J,L,M,U,a0,b0,b4,c,c2,c4,c5,d6,h,j,n,q,targetBad,w]}};{linarith only[B,C,N,Q,U,a2,a8,b0,b7,c,c2,c4,c8,d0,d2,d6,d9,e9,h,j5,k6,n,p7,s3,t,targetBad,w,x]}}}}}}}

private theorem branch62r_13 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (A:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁) (B:0≤ -l-2*a+o-4*R+2*g-2*yr) (C:0≤ yr-uu∨0≤ yr-zz)
 (E:0≤ -e∨0≤ -g₁∧0≤ 2*d-o∨0≤ -1+g₁∧0≤ -1-2*d+o) (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P) (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (J:0≤ a-o+2*R-T-2*g+uu) (K:0≤ 1+yy+v-g+zz) (L:0≤ 1+4*T+π₀)
 (M:0≤ i) (N:0≤ 1-z) (Q:0≤ k+2*i-m)
 (U:0≤ -i+e) (V:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m) (W:0≤ 1-i-H)
 (hx62:0≤ d+P) (a0:0≤ a) (a1:0≤ zd)
 (a2:0≤ uu-zz∨0≤ -yr+uu) (a3:0≤ -2*l+4*i+3*m) (a4:0≤ H)
 (a7:0≤ k+2*i) (a8:0≤ -a+o-2*R+T+2*g-uu) (a9:0≤ 2*o+4*g-m)
 (b0:0≤ g₁) (b1:0≤ -a+2*o+i+y) (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (b3:0≤ g) (b4:0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁) (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b8:0≤ 2*a+2*i+4*R+m) (b9:0≤ 1-y) (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m) (c2:0≤ -d∨0≤ -1+d) (c3:0≤ -yy)
 (c4:0≤ -xr+yr∨0≤ yr) (c5:0≤ i+R-g+P) (c7:0≤ -k+2*a+4*R-4*H+2*xr)
 (c8:0≤ a-o-yy+R-g+zz) (c9:0≤ yy+v-g+zz+rB) (d0:0≤ 1-e)
 (d1:0≤ z) (d2:0≤ yy+v-g+rA) (d4:0≤ m)
 (d6:0≤ 4*i-e+4*m-π₀) (d7:0≤ 1-rA) (d9:0≤ -H+e)
 (e0:0≤ 1-rB) (e1:0≤ -1-d∨0≤ d) (e2:0≤ 1+2*d-o)
 (e5:0≤ -m∨0≤ -1+m) (e6:0≤ -k+3*yy+g+rA∨0≤ -2+k-3*yy-g-rA) (e9:0≤ yy+g-rA)
 (f0:0≤ -1-d+2*g∨0≤ d-2*g) (f4:0≤ -2-uu+rB∨0≤ uu-rB) (f6:0≤ -k-2*i∨0≤ -2+k+2*i)
 (g1:0≤ -g₁∨0≤ -1+g₁) (gradeone:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*v+4*yy) (gradezero:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+4*yy-R+2*v+P)
 (h:0≤ i-b) (h0:0≤ yy+v-g+xr-yr+zz+rC) (h1:0≤ rB)
 (h3:0≤ -4-k+2*o+2*R∨0≤ k-2*o-2*R) (j:0≤ a-z) (j1:0≤ -i∨0≤ -1+i)
 (j5:0≤ -xr∨0≤ -1+xr) (j8:0≤ -g∨0≤ -1+g) (k6:0≤ -yr-rC)
 (l0:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g) (m4:0≤ -a-o-T-4*g₁-rB∨0≤ -2+a+o+T+4*g₁+rB) (m6:0≤ -4-k+2*z+2*rB∨0≤ k-2*z-2*rB)
 (n:0≤ yy) (n8:0≤ -a-z∨0≤ -2+a+z) (n9:0≤ -H∨0≤ -1+H)
 (p:0≤ k+3*i+T) (p0:0≤ -e∨0≤ -1+e) (p7:0≤ rC)
 (q:0≤ 1+yy+v-g) (r:0≤ -a+o+yy-R+g-zz) (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁)
 (s2:0≤ s) (s3:0≤ 1+4*R-e+π₀) (t:0≤ -k+2*o+2*R)
 (targetBad:83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v≤ -1) (u:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m) (w:0≤ -2*d+o)
 (x:0≤ -d+P):False:=by
 rcases l0 with l0|l0;{exact branch62r_7 A B C E F I J K L M N Q U V W a0 a1 a2 a3 a4 a7 a8 a9 b0 b1 b2 b3 b4 b7 b8 b9 c c1 c2 c3 c4 c5 c7 c8 c9 d0 d1 d2 d4 d6 d9 e0 e1 e2 e5 e9 f4 f6 gradeone gradezero h h0 h1 j j1 j8 k6 l0 n n8 p p0 p7 q r r7 s3 t targetBad w x};{exact branch62r_12 A B C E F I J K L M N Q U V W hx62 a0 a1 a2 a3 a4 a7 a8 a9 b0 b1 b2 b3 b4 b7 b8 b9 c c1 c2 c3 c4 c5 c7 c8 c9 d0 d1 d2 d4 d6 d7 d9 e0 e1 e2 e5 e6 e9 f0 f4 f6 g1 gradeone gradezero h h0 h1 h3 j j1 j5 j8 k6 l0 m4 m6 n n9 p p7 q r r7 s2 s3 t targetBad u w x}

private theorem branch62r_14 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (A:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁) (B:0≤ -l-2*a+o-4*R+2*g-2*yr) (C:0≤ yr-uu∨0≤ yr-zz)
 (E:0≤ -e∨0≤ -g₁∧0≤ 2*d-o∨0≤ -1+g₁∧0≤ -1-2*d+o) (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P) (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (J:0≤ a-o+2*R-T-2*g+uu) (K:0≤ 1+yy+v-g+zz) (L:0≤ 1+4*T+π₀)
 (M:0≤ i) (N:0≤ 1-z) (Q:0≤ k+2*i-m)
 (S:0≤ -e∨0≤ -g∧0≤ -y∨0≤ -1+g∧0≤ -1+y) (U:0≤ -i+e) (V:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (W:0≤ 1-i-H) (hx62:0≤ d+P) (a0:0≤ a)
 (a1:0≤ zd) (a2:0≤ uu-zz∨0≤ -yr+uu) (a3:0≤ -2*l+4*i+3*m)
 (a4:0≤ H) (a5:0≤ -b∨0≤ -a∨0≤ -2+a∨0≤ 1+k∨0≤ R) (a7:0≤ k+2*i)
 (a8:0≤ -a+o-2*R+T+2*g-uu) (a9:0≤ 2*o+4*g-m) (b0:0≤ g₁)
 (b1:0≤ -a+2*o+i+y) (b2:0≤ l+2*a-o+4*R-2*g+2*yr) (b3:0≤ g)
 (b4:0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁) (b7:0≤ k-2*a-4*R+4*H-2*xr) (b8:0≤ 2*a+2*i+4*R+m)
 (b9:0≤ 1-y) (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁) (c0:0≤ 1+yy+v-g+xr-yr+zz)
 (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m) (c2:0≤ -d∨0≤ -1+d) (c3:0≤ -yy)
 (c4:0≤ -xr+yr∨0≤ yr) (c5:0≤ i+R-g+P) (c7:0≤ -k+2*a+4*R-4*H+2*xr)
 (c8:0≤ a-o-yy+R-g+zz) (c9:0≤ yy+v-g+zz+rB) (d0:0≤ 1-e)
 (d1:0≤ z) (d2:0≤ yy+v-g+rA) (d4:0≤ m)
 (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀) (d7:0≤ 1-rA) (d9:0≤ -H+e)
 (e0:0≤ 1-rB) (e1:0≤ -1-d∨0≤ d) (e2:0≤ 1+2*d-o)
 (e5:0≤ -m∨0≤ -1+m) (e6:0≤ -k+3*yy+g+rA∨0≤ -2+k-3*yy-g-rA) (e9:0≤ yy+g-rA)
 (f0:0≤ -1-d+2*g∨0≤ d-2*g) (f4:0≤ -2-uu+rB∨0≤ uu-rB) (f6:0≤ -k-2*i∨0≤ -2+k+2*i)
 (g1:0≤ -g₁∨0≤ -1+g₁) (gradeone:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*v+4*yy) (gradezero:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+4*yy-R+2*v+P)
 (h:0≤ i-b) (h0:0≤ yy+v-g+xr-yr+zz+rC) (h1:0≤ rB)
 (h3:0≤ -4-k+2*o+2*R∨0≤ k-2*o-2*R) (h5:0≤ -a+z∨0≤ -2+a-z) (j:0≤ a-z)
 (j1:0≤ -i∨0≤ -1+i) (j5:0≤ -xr∨0≤ -1+xr) (j8:0≤ -g∨0≤ -1+g)
 (k6:0≤ -yr-rC) (l0:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g) (m4:0≤ -a-o-T-4*g₁-rB∨0≤ -2+a+o+T+4*g₁+rB)
 (m6:0≤ -4-k+2*z+2*rB∨0≤ k-2*z-2*rB) (n:0≤ yy) (n8:0≤ -a-z∨0≤ -2+a+z)
 (n9:0≤ -H∨0≤ -1+H) (p:0≤ k+3*i+T) (p0:0≤ -e∨0≤ -1+e)
 (p7:0≤ rC) (q:0≤ 1+yy+v-g) (r:0≤ -a+o+yy-R+g-zz)
 (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁) (s2:0≤ s) (s3:0≤ 1+4*R-e+π₀)
 (t:0≤ -k+2*o+2*R) (targetBad:83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v≤ -1) (u:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (w:0≤ -2*d+o) (x:0≤ -d+P):False:=by
 rcases d6 with d6|d6;{rcases e1 with e1|e1;{rcases l0 with l0|l0;{linarith only[Q,W,a0,b1,b9,d4,e1,e2,l0,t]};{rcases j8 with j8|j8;{linarith only[a9,d4,e1,e2,j8]};{rcases c with c|c|c;{linarith only[K,L,Q,W,a0,a3,b1,b9,c,d6,e1,e2,gradeone,h,j,j8,l0,r,t,targetBad]};{linarith only[K,L,Q,W,a0,a1,a3,b1,b9,c,d6,e1,e2,gradeone,h,j,j8,l0,r,t,targetBad]};{rcases E with E|E|E;{linarith only[E,U,a0,b1,b9,e1,e2]};{linarith only[E,U,a0,b1,b9,d0,e1]};{linarith only[E,K,L,Q,W,a0,a3,b1,b9,c,d6,e1,e2,gradeone,h,j,j8,l0,r,t,targetBad]}}}}};{rcases c with c|c|c;{rcases m6 with m6|m6;{linarith only[K,M,Q,a3,a7,c,d2,e0,e1,e9,gradeone,h,j,m6,p,r,targetBad]};{linarith only[M,Q,a0,a3,a7,c,c9,d2,e1,e9,gradeone,h,j,m6,p,r,targetBad]}};{rcases S with S|S|S;{rcases l0 with l0|l0;{rcases V with V|V;{linarith only[Q,S,U,V,a1,b2,b3,b7,c,c5,d4,d9,e1,h,h0,j,k6,l0,p,p7,r,t,targetBad]};{linarith only[Q,S,U,V,a1,b2,b3,b7,c,c5,d4,d9,e1,h,h0,j,k6,l0,p,p7,r,t,targetBad]}};{rcases V with V|V;{linarith only[F,Q,S,U,V,a1,a3,b2,b3,b7,c,d9,e1,h,h0,j,k6,l0,p,r,t,targetBad]};{linarith only[F,Q,S,U,V,a1,a3,b2,b3,b7,c,d9,e1,h,h0,j,k6,l0,p,r,t,targetBad]}}};{rcases e5 with e5|e5;{rcases a5 with a5|a5|a5|a5|a5;{rcases h3 with h3|h3;{linarith only[M,N,Q,U,a1,a3,a5,c,d2,d4,d6,e2,e5,e9,h3,j,p,s3,targetBad,x]};{rcases f6 with f6|f6;{linarith only[F,S,a1,a3,a5,b1,b2,b3,c,d2,e1,e5,e9,f6,h,h3,j,k6,p,p7,targetBad]};{linarith only[L,M,N,W,a1,a3,a5,b2,b3,b7,c,c5,d6,d9,e2,e5,f6,h0,j,k6,r,s3,t,targetBad]}}};{linarith only[M,Q,S,a1,a3,a5,a9,b8,c,c5,d2,d4,e1,e5,e9,h,j,p,targetBad]};{rcases h5 with h5|h5;{linarith only[N,a5,h5]};{rcases j1 with j1|j1;{linarith only[F,N,Q,S,a1,a3,b1,b2,b3,b7,c,d2,d4,d6,d9,e2,e5,e9,h,h0,h5,j1,k6,p,r,s3,targetBad]};{linarith only[F,N,Q,S,U,W,a1,a3,b1,b2,b3,b7,c,d4,d6,e1,e5,h,h0,h5,j1,k6,p,r,s3,targetBad]}}};{rcases j1 with j1|j1;{rcases h3 with h3|h3;{linarith only[N,Q,U,a1,a3,c,d2,d4,d6,e2,e5,e9,h,h3,j,j1,p,s3,targetBad,x]};{rcases f6 with f6|f6;{linarith only[F,S,a1,a3,b1,b2,b3,c,d2,e1,e5,e9,f6,h,h3,j,j1,k6,p,p7,targetBad]};{linarith only[L,N,U,a1,a3,b3,c,c5,d2,d6,e2,e5,e9,f6,h,j,j1,s3,t,targetBad]}}};{linarith only[L,N,U,a1,a3,a5,b3,c,c5,d2,d6,e2,e5,e9,h,j,j1,s3,t,targetBad]}};{linarith only[L,M,N,Q,S,a1,a3,a5,a9,c,c5,d2,d4,d6,e1,e5,e9,h,j,targetBad]}};{linarith only[N,Q,U,a1,a3,b3,c,c5,d0,d2,d6,e2,e5,e9,h,j,p,s3,t,targetBad]}};{linarith only[L,M,N,Q,S,W,a1,a3,b1,b2,b7,b9,c,c0,c5,d4,d6,e1,h,k6,n,p7,q,r,targetBad]}};{rcases C with C|C;{rcases c1 with c1|c1|c1;{rcases f6 with f6|f6;{rcases h3 with h3|h3;{linarith only[B,C,J,K,a0,a9,b0,b3,c,c1,d2,d4,e1,e9,f6,gradezero,h3,j,p,r,targetBad]};{linarith only[B,C,J,M,a9,b0,c,c1,d2,d4,e1,e9,f6,gradezero,h3,j,p,targetBad,w]}};{linarith only[B,C,F,J,K,L,M,N,Q,a9,b0,c,c1,d2,d6,e1,e9,f6,j,r,t,targetBad]}};{rcases E with E|E|E;{rcases f6 with f6|f6;{linarith only[B,C,E,J,K,N,U,a9,b0,c,c1,d2,d4,e1,e9,f6,gradeone,h,p,r,targetBad]};{linarith only[B,C,E,J,K,L,N,Q,U,a9,b0,b3,c,d2,d6,e1,e9,f6,gradeone,h,r,t,targetBad]}};{rcases f6 with f6|f6;{rcases h5 with h5|h5;{rcases a5 with a5|a5|a5|a5|a5;{linarith only[B,C,J,K,M,N,a5,a9,b0,c,c1,d2,d4,e1,e9,f6,p,r,targetBad,w,x]};{linarith only[a5,c1]};{linarith only[N,a5,h5]};{rcases j1 with j1|j1;{linarith only[B,C,J,K,M,N,a9,b0,c,c1,d2,d4,e1,e9,f6,h,j1,p,r,targetBad,w,x]};{linarith only[a5,f6,j1]}};{rcases j1 with j1|j1;{linarith only[B,C,J,K,M,N,a9,b0,c,c1,d2,d4,e1,e9,f6,h,j1,p,r,targetBad,w,x]};{rcases h3 with h3|h3;{rcases m4 with m4|m4;{linarith only[B,C,E,J,U,a9,b0,c,c1,c9,d0,d4,e1,f6,gradeone,h,h3,j,m4,p,r,targetBad]};{linarith only[B,C,E,J,N,W,b3,b7,c,c0,e0,f6,h,h3,j,j1,m4,p,r,targetBad,x]}};{linarith only[a5,e1,f6,h3,j1,w]}}}};{linarith only[B,C,E,J,U,W,a9,b0,b7,c,c0,c5,d0,d1,d4,d6,f6,h,h5,p,r,s3,targetBad]}};{linarith only[B,C,E,J,K,L,N,Q,U,a9,b0,c,c1,d0,d2,d6,e9,f6,gradeone,h,r,t,targetBad]}};{linarith only[B,C,E,J,K,L,N,Q,U,a9,c,c1,d0,d6,e1,e2,h,n,p,q,r,targetBad,x]}};{linarith only[K,L,N,U,a3,a9,b0,b3,c,c1,d0,d4,d6,e1,h,j,n,q,r,targetBad,x]}};{rcases a5 with a5|a5|a5|a5|a5;{linarith only[B,C,Q,a5,b0,c,c8,d2,d4,e1,e9,gradeone,h,j,n,p,t,targetBad,x]};{rcases c1 with c1|c1|c1;{linarith only[B,C,b0,c,c1,c8,d2,e1,e9,h,j,n,p,t,targetBad,w,x]};{linarith only[a5,c1]};{linarith only[B,C,L,U,a5,b0,c,c1,c8,d0,d2,d4,d6,e1,e9,h,j,n,t,targetBad,w,x]}};{rcases h5 with h5|h5;{linarith only[N,a5,h5]};{linarith only[B,C,Q,U,b0,c,c8,d0,d2,d4,e1,e2,e9,gradeone,h,h5,n,p,t,targetBad]}};{rcases f6 with f6|f6;{rcases j1 with j1|j1;{linarith only[B,C,M,Q,a3,b0,c,c8,d2,e1,e9,f6,gradeone,h,j,j1,n,p,targetBad,w]};{linarith only[a5,f6,j1]}};{linarith only[B,C,L,N,Q,U,a9,b0,b1,b9,c,c5,c8,d0,d2,d6,e1,e9,f6,h,k6,n,p,p7,targetBad]}};{rcases j1 with j1|j1;{linarith only[B,C,a5,b0,c,c8,d2,e1,e9,gradeone,h,j,j1,n,p,t,targetBad,w]};{linarith only[B,C,L,N,W,a5,a9,b0,b7,c,c0,c8,d6,e1,h,h0,j,j1,k6,n,p,targetBad,w,x]}}}}}};{exact branch62r_13 A B C E F I J K L M N Q U V W hx62 a0 a1 a2 a3 a4 a7 a8 a9 b0 b1 b2 b3 b4 b7 b8 b9 c c1 c2 c3 c4 c5 c7 c8 c9 d0 d1 d2 d4 d6 d7 d9 e0 e1 e2 e5 e6 e9 f0 f4 f6 g1 gradeone gradezero h h0 h1 h3 j j1 j5 j8 k6 l0 m4 m6 n n8 n9 p p0 p7 q r r7 s2 s3 t targetBad u w x}

private theorem branch62r_15 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (A:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁) (B:0≤ -l-2*a+o-4*R+2*g-2*yr) (C:0≤ yr-uu∨0≤ yr-zz)
 (E:0≤ -e∨0≤ -g₁∧0≤ 2*d-o∨0≤ -1+g₁∧0≤ -1-2*d+o) (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P) (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (J:0≤ a-o+2*R-T-2*g+uu) (K:0≤ 1+yy+v-g+zz) (L:0≤ 1+4*T+π₀)
 (M:0≤ i) (N:0≤ 1-z) (Q:0≤ k+2*i-m)
 (S:0≤ -e∨0≤ -g∧0≤ -y∨0≤ -1+g∧0≤ -1+y) (U:0≤ -i+e) (V:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (W:0≤ 1-i-H) (hx62:0≤ d+P) (a0:0≤ a)
 (a1:0≤ zd) (a2:0≤ uu-zz∨0≤ -yr+uu) (a3:0≤ -2*l+4*i+3*m)
 (a4:0≤ H) (a5:0≤ -b∨0≤ -a∨0≤ -2+a∨0≤ 1+k∨0≤ R) (a7:0≤ k+2*i)
 (a8:0≤ -a+o-2*R+T+2*g-uu) (a9:0≤ 2*o+4*g-m) (b0:0≤ g₁)
 (b1:0≤ -a+2*o+i+y) (b2:0≤ l+2*a-o+4*R-2*g+2*yr) (b3:0≤ g)
 (b4:0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁) (b7:0≤ k-2*a-4*R+4*H-2*xr) (b8:0≤ 2*a+2*i+4*R+m)
 (b9:0≤ 1-y) (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁) (c0:0≤ 1+yy+v-g+xr-yr+zz)
 (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m) (c2:0≤ -d∨0≤ -1+d) (c3:0≤ -yy)
 (c4:0≤ -xr+yr∨0≤ yr) (c5:0≤ i+R-g+P) (c7:0≤ -k+2*a+4*R-4*H+2*xr)
 (c8:0≤ a-o-yy+R-g+zz) (c9:0≤ yy+v-g+zz+rB) (d0:0≤ 1-e)
 (d1:0≤ z) (d2:0≤ yy+v-g+rA) (d4:0≤ m)
 (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀) (d7:0≤ 1-rA) (d9:0≤ -H+e)
 (e0:0≤ 1-rB) (e1:0≤ -1-d∨0≤ d) (e2:0≤ 1+2*d-o)
 (e5:0≤ -m∨0≤ -1+m) (e6:0≤ -k+3*yy+g+rA∨0≤ -2+k-3*yy-g-rA) (e9:0≤ yy+g-rA∨0≤ -2-yy-g+rA)
 (f0:0≤ -1-d+2*g∨0≤ d-2*g) (f4:0≤ -2-uu+rB∨0≤ uu-rB) (f6:0≤ -k-2*i∨0≤ -2+k+2*i)
 (g1:0≤ -g₁∨0≤ -1+g₁) (gradeone:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*v+4*yy) (gradezero:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+4*yy-R+2*v+P)
 (h:0≤ i-b) (h0:0≤ yy+v-g+xr-yr+zz+rC) (h1:0≤ rB)
 (h3:0≤ -4-k+2*o+2*R∨0≤ k-2*o-2*R) (h5:0≤ -a+z∨0≤ -2+a-z) (j:0≤ a-z)
 (j1:0≤ -i∨0≤ -1+i) (j5:0≤ -xr∨0≤ -1+xr) (j8:0≤ -g∨0≤ -1+g)
 (k6:0≤ -yr-rC) (l0:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g) (m4:0≤ -a-o-T-4*g₁-rB∨0≤ -2+a+o+T+4*g₁+rB)
 (m6:0≤ -4-k+2*z+2*rB∨0≤ k-2*z-2*rB) (n:0≤ yy) (n8:0≤ -a-z∨0≤ -2+a+z)
 (n9:0≤ -H∨0≤ -1+H) (p:0≤ k+3*i+T) (p0:0≤ -e∨0≤ -1+e)
 (p7:0≤ rC) (q:0≤ 1+yy+v-g) (r:0≤ -a+o+yy-R+g-zz)
 (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁) (s2:0≤ s) (s3:0≤ 1+4*R-e+π₀)
 (t:0≤ -k+2*o+2*R) (targetBad:83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v≤ -1) (u:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (w:0≤ -2*d+o) (x:0≤ -d+P):False:=by
 rcases e9 with e9|e9;{exact branch62r_14 A B C E F I J K L M N Q S U V W hx62 a0 a1 a2 a3 a4 a5 a7 a8 a9 b0 b1 b2 b3 b4 b7 b8 b9 c c0 c1 c2 c3 c4 c5 c7 c8 c9 d0 d1 d2 d4 d6 d7 d9 e0 e1 e2 e5 e6 e9 f0 f4 f6 g1 gradeone gradezero h h0 h1 h3 h5 j j1 j5 j8 k6 l0 m4 m6 n n8 n9 p p0 p7 q r r7 s2 s3 t targetBad u w x};{linarith only[b3,d7,e9,n]}

private theorem branch62r_16 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (A:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁) (B:0≤ -l-2*a+o-4*R+2*g-2*yr) (C:0≤ yr-uu∨0≤ yr-zz)
 (E:0≤ -e∨0≤ -g₁∧0≤ 2*d-o∨0≤ -1+g₁∧0≤ -1-2*d+o) (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P) (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (J:0≤ a-o+2*R-T-2*g+uu) (K:0≤ 1+yy+v-g+zz) (L:0≤ 1+4*T+π₀)
 (M:0≤ i) (N:0≤ 1-z) (Q:0≤ k+2*i-m)
 (S:0≤ -e∨0≤ -g∧0≤ -y∨0≤ -1+g∧0≤ -1+y) (U:0≤ -i+e) (V:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (W:0≤ 1-i-H) (hx62:0≤ d+P) (a0:0≤ a)
 (a1:0≤ zd) (a2:0≤ uu-zz∨0≤ -yr+uu) (a3:0≤ -2*l+4*i+3*m)
 (a4:0≤ H) (a5:0≤ -b∨0≤ -a∨0≤ -2+a∨0≤ 1+k∨0≤ R) (a7:0≤ k+2*i)
 (a8:0≤ -a+o-2*R+T+2*g-uu) (a9:0≤ 2*o+4*g-m) (b0:0≤ g₁)
 (b1:0≤ -a+2*o+i+y) (b2:0≤ l+2*a-o+4*R-2*g+2*yr) (b3:0≤ g)
 (b4:0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁) (b7:0≤ k-2*a-4*R+4*H-2*xr) (b8:0≤ 2*a+2*i+4*R+m)
 (b9:0≤ 1-y) (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁) (c0:0≤ 1+yy+v-g+xr-yr+zz)
 (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m) (c2:0≤ -d∨0≤ -1+d) (c3:0≤ -yy)
 (c4:0≤ -xr+yr∨0≤ yr) (c5:0≤ i+R-g+P) (c7:0≤ -k+2*a+4*R-4*H+2*xr)
 (c8:0≤ a-o-yy+R-g+zz) (c9:0≤ yy+v-g+zz+rB) (d0:0≤ 1-e)
 (d1:0≤ z) (d2:0≤ yy+v-g+rA) (d4:0≤ m)
 (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀) (d7:0≤ 1-rA) (d9:0≤ -H+e)
 (e0:0≤ 1-rB) (e1:0≤ -1-d∨0≤ d) (e2:0≤ 1+2*d-o)
 (e5:0≤ -m∨0≤ -1+m) (e6:0≤ -k+3*yy+g+rA∨0≤ -2+k-3*yy-g-rA) (e9:0≤ yy+g-rA∨0≤ -2-yy-g+rA)
 (f0:0≤ -1-d+2*g∨0≤ d-2*g) (f4:0≤ -2-uu+rB∨0≤ uu-rB) (f6:0≤ -k-2*i∨0≤ -2+k+2*i)
 (g1:0≤ -g₁∨0≤ -1+g₁) (gradeone:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*v+4*yy) (gradezero:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+4*yy-R+2*v+P)
 (h:0≤ i-b) (h0:0≤ yy+v-g+xr-yr+zz+rC) (h1:0≤ rB)
 (h3:0≤ -4-k+2*o+2*R∨0≤ k-2*o-2*R) (h5:0≤ -a+z∨0≤ -2+a-z) (j:0≤ a-z)
 (j1:0≤ -i∨0≤ -1+i) (j5:0≤ -xr∨0≤ -1+xr) (j6:0≤ k-2*a-4*g₁-2*rB∨0≤ -4-k+2*a+4*g₁+2*rB)
 (j8:0≤ -g∨0≤ -1+g) (k6:0≤ -yr-rC) (l0:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g)
 (m4:0≤ -a-o-T-4*g₁-rB∨0≤ -2+a+o+T+4*g₁+rB) (m6:0≤ -4-k+2*z+2*rB∨0≤ k-2*z-2*rB) (n:0≤ yy)
 (n8:0≤ -a-z∨0≤ -2+a+z) (n9:0≤ -H∨0≤ -1+H) (p:0≤ k+3*i+T)
 (p0:0≤ -e∨0≤ -1+e) (p7:0≤ rC) (q:0≤ 1+yy+v-g)
 (q4:0≤ -4-k-2*o+2*yy-2*R+2*g+2*rA∨0≤ k+2*o-2*yy+2*R-2*g-2*rA) (r:0≤ -a+o+yy-R+g-zz) (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁)
 (r8:0≤ -d-2*R-2*T-2*xr-2*uu-P∨0≤ -2+d+2*R+2*T+2*xr+2*uu+P) (r9:0≤ -d+2*g₁-P∨0≤ -2+d-2*g₁+P) (s2:0≤ s)
 (s3:0≤ 1+4*R-e+π₀) (s4:0≤ rA) (t:0≤ -k+2*o+2*R∨0≤ -4+k-2*o-2*R)
 (targetBad:83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v≤ -1) (u:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m) (w:0≤ -2*d+o)
 (x:0≤ -d+P):False:=by
 rcases t with t|t;{exact branch62r_15 A B C E F I J K L M N Q S U V W hx62 a0 a1 a2 a3 a4 a5 a7 a8 a9 b0 b1 b2 b3 b4 b7 b8 b9 c c0 c1 c2 c3 c4 c5 c7 c8 c9 d0 d1 d2 d4 d6 d7 d9 e0 e1 e2 e5 e6 e9 f0 f4 f6 g1 gradeone gradezero h h0 h1 h3 h5 j j1 j5 j8 k6 l0 m4 m6 n n8 n9 p p0 p7 q r r7 s2 s3 t targetBad u w x};{rcases c with c|c|c;{linarith only[M,N,Q,a0,a3,a9,b1,b8,b9,c,c5,e2,h,n,p,q,t,targetBad]};{rcases e9 with e9|e9;{linarith only[N,Q,U,a1,a3,b1,b2,b3,b8,b9,c,c3,c5,d0,d2,e2,e9,h,k6,n,p,p7,t,targetBad]};{linarith only[b3,d7,e9,n]}};{rcases d6 with d6|d6;{rcases b4 with b4|b4;{rcases e9 with e9|e9;{linarith only[L,N,Q,U,a0,a3,a9,b0,b1,b4,b9,c,c3,c5,d0,d2,d6,e9,h,n,t,targetBad,w]};{linarith only[b3,d7,e9,n]}};{linarith only[F,L,M,N,Q,U,a3,a9,b1,b4,b9,c,d6,h,j,n,q,s3,t,targetBad,w]}};{rcases e9 with e9|e9;{rcases I with I|I|I;{rcases V with V|V;{rcases a2 with a2|a2;{linarith only[I,L,M,N,U,V,hx62,a2,a8,a9,b0,b1,b2,b9,c,c8,d6,e2,j,k6,n,p7,q,t,targetBad]};{linarith only[I,L,M,U,V,a0,a2,a8,a9,b0,b1,b2,b9,c,c5,d6,e2,j,k6,n,p7,q,t,targetBad]}};{rcases b4 with b4|b4;{rcases j8 with j8|j8;{rcases c4 with c4|c4;{linarith only[B,I,M,a4,a9,b0,c,c3,c4,c7,d2,d4,e2,e9,j,j8,n,p,t,targetBad,x]};{linarith only[B,I,L,M,N,U,V,a9,b0,b4,c,c3,c4,c5,d2,d6,e9,j8,n,p,t,targetBad,w]}};{rcases A with A|A;{linarith only[A,j8]};{rcases c4 with c4|c4;{linarith only[A,B,I,L,M,N,V,a4,b0,b1,b9,c,c4,c5,c7,d0,d6,k6,n,p,p7,q,t,targetBad,w]};{rcases a2 with a2|a2;{linarith only[I,M,N,Q,V,a2,a8,b1,b2,b4,b9,c,c5,c8,j,j8,k6,n,p7,q,t,targetBad,w]};{rcases f4 with f4|f4;{linarith only[a2,c4,e0,f4]};{rcases E with E|E|E;{rcases q4 with q4|q4;{linarith only[E,Q,U,V,a0,b1,b2,b9,c3,d7,k6,p7,q4]};{rcases c2 with c2|c2;{rcases j6 with j6|j6;{linarith only[F,I,M,Q,V,a2,a8,a9,b2,b4,c,c2,c4,d2,h1,j,j6,j8,n,q4,s4,targetBad]};{linarith only[E,F,I,N,Q,U,V,a8,a9,b0,b1,b2,b9,c,c2,d2,e2,f4,j6,k6,n,p,p7,q4,targetBad]}};{rcases j6 with j6|j6;{linarith only[B,I,M,V,a2,a8,a9,b4,c,c2,c4,c5,h1,j,j6,j8,n,p,q,targetBad,w]};{linarith only[B,I,M,N,Q,V,a8,a9,b4,c,c2,c4,c5,f4,j6,j8,n,p,q,targetBad,w]}}}};{linarith only[B,E,I,M,N,Q,V,a0,a8,b1,b4,b9,c,c4,c5,c9,f4,j8,p,r,targetBad,w]};{rcases e1 with e1|e1;{linarith only[B,I,L,U,V,a0,a9,b1,b4,b9,c,c4,c5,d6,e1,e2,j,n,p,q,s3,targetBad]};{rcases q4 with q4|q4;{linarith only[E,I,M,N,Q,V,a2,a8,a9,b2,b4,c,c4,c5,d7,e1,n,q,q4,targetBad]};{rcases j6 with j6|j6;{linarith only[B,E,F,I,M,Q,V,a0,a2,a8,a9,b2,b4,c,c4,c5,d2,h1,j,j6,j8,n,q,q4,s4,targetBad]};{linarith only[B,E,I,M,N,Q,V,a8,a9,b4,c,c4,c5,d2,f4,j6,j8,n,p,q,q4,targetBad]}}}}}}}}}};{rcases a2 with a2|a2;{linarith only[I,M,N,Q,U,V,a2,a8,a9,b1,b2,b4,b9,c,c5,c8,d2,e9,j,k6,n,p7,t,targetBad,w]};{rcases C with C|C;{rcases f4 with f4|f4;{rcases c4 with c4|c4;{rcases A with A|A;{linarith only[A,I,M,N,Q,V,a2,a4,a8,a9,b0,b1,b2,b9,c,c4,c5,c7,d4,e0,e2,f4,n,q,t,targetBad]};{linarith only[A,I,M,N,Q,V,a0,a2,a4,a8,b0,b1,b2,b9,c,c4,c5,c7,d0,e0,f4,n,q,t,targetBad]}};{linarith only[a2,c4,e0,f4]}};{rcases A with A|A;{linarith only[A,C,I,M,N,Q,U,V,a2,a8,a9,b2,b4,c,c3,c5,d2,e9,f4,h1,j,n,t,targetBad,w]};{rcases j8 with j8|j8;{linarith only[C,I,M,N,U,V,a0,a2,a8,a9,b2,b4,c,c3,c5,d2,e9,f4,h1,j8,n,p,t,targetBad,w]};{rcases e1 with e1|e1;{linarith only[A,C,I,Q,V,a0,a2,a8,a9,b1,b2,b9,c,c5,c9,d0,e1,e2,f4,h1,j,n,q,r,targetBad]};{rcases h5 with h5|h5;{rcases r9 with r9|r9;{rcases E with E|E|E;{rcases r7 with r7|r7;{linarith only[C,E,F,I,Q,U,V,a0,a2,a8,b2,c,c5,e1,f4,gradezero,h1,j,j8,r7,r9,targetBad]};{linarith only[C,E,F,I,Q,U,V,a0,a2,a8,a9,b2,c,c5,f4,h1,j,j8,n,q,r7,r9,targetBad]}};{linarith only[A,B,C,E,I,V,a0,a2,a8,b2,c,c5,c9,d0,e1,f4,h1,j,j8,r,r9,t,targetBad,w]};{rcases r7 with r7|r7;{rcases j1 with j1|j1;{linarith only[A,C,E,Q,V,a2,a8,b2,c5,d0,e1,f4,h1,j1,r7,r9]};{linarith only[C,E,I,Q,U,V,a0,a2,a8,b2,b4,c,c5,e1,f4,h1,j,j1,n,q,targetBad]}};{linarith only[C,E,F,I,Q,U,V,a0,a2,a8,b2,c,c5,d0,f4,h1,j,j8,n,q,r7,r9,targetBad]}}};{rcases c2 with c2|c2;{rcases r7 with r7|r7;{rcases g1 with g1|g1;{linarith only[A,B,C,I,J,L,M,N,U,b4,c,c5,d6,e1,f4,g1,h1,h5,n,q,t,targetBad,w]};{rcases j1 with j1|j1;{rcases q4 with q4|q4;{linarith only[N,Q,V,b2,c3,d7,e1,h5,j1,k6,p7,q4,w]};{rcases E with E|E|E;{rcases m4 with m4|m4;{linarith only[A,C,E,I,M,V,a0,a2,a8,a9,b2,c,c2,d2,f4,h1,j,j8,m4,n,q4,r9,s4,targetBad]};{linarith only[I,N,Q,U,V,a2,a8,a9,b2,c,d0,e1,f4,h5,j8,k6,m4,n,p7,q,r7,r9,targetBad]}};{linarith only[E,g1]};{linarith only[A,C,E,I,N,Q,V,a2,a8,b2,b4,c,c2,d2,f4,g1,h1,j,j1,n,q4,r7,r9,targetBad]}}};{linarith only[A,C,I,Q,U,V,a0,a2,a8,b2,b4,c,e1,f4,g1,h1,j,j1,n,q,r9,targetBad,w]}}};{linarith only[C,I,M,Q,V,a0,a2,a8,a9,b2,c,c2,e2,f4,h1,j,j8,n,q,r7,r9,targetBad]}};{rcases r8 with r8|r8;{rcases j6 with j6|j6;{rcases r7 with r7|r7;{rcases j1 with j1|j1;{linarith only[A,C,I,N,Q,V,a2,a8,b2,b4,c,c2,c5,d4,f4,h1,j,j1,n,q,r7,targetBad,w]};{linarith only[A,C,I,M,N,Q,U,V,a0,a2,a8,b2,b4,c,c2,c5,f4,h1,h5,j,j1,n,q,t,targetBad,w]}};{rcases m4 with m4|m4;{linarith only[B,C,I,M,U,V,a0,a2,a8,b4,c,f4,h1,j,j8,m4,n,p,q,r7,r9,targetBad,w]};{rcases n8 with n8|n8;{linarith only[C,I,M,Q,U,V,a2,a4,a8,b2,b4,c,c7,d1,f4,h1,j,j8,m4,n,n8,q,r8,r9,targetBad,w]};{linarith only[C,I,M,Q,U,V,a2,a8,b2,b4,c,f4,h1,j,j6,j8,n,n8,q,r7,r9,targetBad,w]}}}};{linarith only[B,C,I,J,N,U,V,a9,b4,c,c2,c5,d0,f4,h5,j6,j8,k6,n,p,p7,q,targetBad]}};{rcases r7 with r7|r7;{linarith only[A,B,C,I,M,N,U,V,a0,a2,a8,b2,b4,b7,c,c2,c5,d9,f4,h1,h5,j,n,p,q,r7,r8,t,targetBad,w]};{rcases m4 with m4|m4;{linarith only[C,I,M,Q,U,V,a0,a2,a8,b2,b4,b7,c,d9,f4,h1,j,m4,n,q,r7,r8,t,targetBad,w]};{rcases n8 with n8|n8;{linarith only[I,M,Q,V,a2,a8,a9,b2,b4,b7,c,d1,d9,f4,j,j8,k6,m4,n,n8,p7,q,r8,r9,targetBad,w]};{linarith only[C,I,M,Q,V,a2,a8,a9,b2,b4,b7,c,d0,d9,f4,h1,j,j8,n,n8,q,r7,r8,targetBad,w]}}}}}}};{linarith only[C,I,M,Q,U,V,a2,a8,b0,b2,b4,c,c5,d1,e1,f4,h1,h5,n,q,targetBad,w]}}}}}};{linarith only[B,C,I,M,N,Q,U,V,a0,a2,a8,a9,b1,b2,b4,b9,c,c5,c8,d2,e9,k6,n,p7,t,targetBad,w]}}}}};{linarith only[I,L,U,a0,a3,a9,b0,b1,b9,c,c3,c5,d0,d2,d6,e2,e9,h,j,n,s3,t,targetBad]};{rcases b4 with b4|b4;{rcases c4 with c4|c4;{rcases A with A|A;{linarith only[A,B,I,L,U,a4,a9,b0,c,c4,c5,c7,d0,d4,d6,e2,h,j,n,q,s3,t,targetBad]};{linarith only[A,B,I,L,U,hx62,a0,a4,b0,b1,b4,b9,c,c4,c7,d0,d6,e2,h,j,n,q,t,targetBad]}};{linarith only[B,I,L,M,N,U,a3,a9,b1,b4,b9,c,c4,c5,d6,h,j,n,q,s3,targetBad,w]}};{rcases V with V|V;{rcases a2 with a2|a2;{linarith only[I,L,U,V,a0,a2,a8,b0,b1,b4,b9,c,c8,d0,d4,d6,e2,gradeone,h,j,n,q,targetBad]};{linarith only[I,K,L,U,V,hx62,a0,a2,a3,a8,b0,b1,b2,b9,c,d0,d6,e2,h,j,n,q,r,targetBad]}};{rcases c4 with c4|c4;{rcases A with A|A;{linarith only[A,B,I,K,L,U,V,a0,a4,b0,b1,b9,c,c4,c7,d0,d6,e2,gradeone,h,j,n,q,r,targetBad]};{linarith only[A,B,I,K,L,U,V,a0,a4,b0,b1,b9,c,c4,c7,d0,d6,e2,gradeone,h,j,n,q,r,targetBad]}};{linarith only[B,I,L,M,U,V,a0,b0,b1,b4,b9,c,c4,c5,d6,h,j,n,q,targetBad,w]}}}}};{linarith only[b3,d7,e9,n]}}}}

private theorem branch62r_17 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (A:0≤ -g) (B:0≤ -l-2*a+o-4*R+2*g-2*yr) (E:0≤ -e∨0≤ -g₁∧0≤ 2*d-o∨0≤ -1+g₁∧0≤ -1-2*d+o)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P) (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m) (J:0≤ a-o+2*R-T-2*g+uu)
 (K:0≤ 1+yy+v-g+zz) (L:0≤ 1+4*T+π₀) (M:0≤ i)
 (N:0≤ 1-z) (Q:0≤ k+2*i-m) (S:0≤ -g∧0≤ -y)
 (U:0≤ -i+e) (V:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m) (W:0≤ 1-i-H)
 (a0:0≤ a) (a1:0≤ zd) (a3:0≤ -2*l+4*i+3*m)
 (a5:0≤ -b∨0≤ -a∨0≤ -2+a∨0≤ 1+k∨0≤ R) (a7:0≤ k+2*i) (a8:0≤ -a+o-2*R+T+2*g-uu)
 (a9:0≤ 2*o+4*g-m) (b0:0≤ g₁) (b1:0≤ -a+2*o+i+y)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr) (b3:0≤ g) (b4:0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (b7:0≤ k-2*a-4*R+4*H-2*xr) (b8:0≤ 2*a+2*i+4*R+m) (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m) (c2:0≤ -d∨0≤ -1+d) (c3:0≤ -yy)
 (c4:0≤ -xr+yr∨0≤ yr) (c5:0≤ 2+2*a-2*o+2*i+4*R-m-2*y+4*P) (c7:0≤ -k+2*a+4*R-4*H+2*xr)
 (c9:0≤ yy+v-g+zz+rB) (d0:0≤ 1-e) (d2:0≤ yy+v-g+rA)
 (d4:0≤ m) (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀) (d9:0≤ -H+e)
 (e0:0≤ 1-rB) (e1:0≤ d) (e2:0≤ 1+2*d-o)
 (e5:0≤ -m∨0≤ -1+m) (e9:0≤ yy+g-rA) (f3:0≤ y)
 (f4:0≤ -2-uu+rB∨0≤ uu-rB) (f6:0≤ -k-2*i∨0≤ -2+k+2*i) (g8:0≤ -k-2*o-4*i-2*R∨0≤ -4+k+2*o+4*i+2*R)
 (gradeone:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*v+4*yy) (gradezero:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+4*yy-R+2*v+P) (h:0≤ i-b)
 (h0:0≤ yy+v-g+xr-yr+zz+rC) (h1:0≤ rB) (j:0≤ a-z)
 (j1:0≤ -i∨0≤ -1+i) (j4:0≤ b) (k6:0≤ -yr-rC)
 (l0:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g) (m4:0≤ -a-o-T-4*g₁-rB∨0≤ -2+a+o+T+4*g₁+rB) (n:0≤ yy)
 (p:0≤ k+3*i+T) (p7:0≤ rC) (q:0≤ 1+yy+v-g)
 (q8:0≤ -1-R+g∨0≤ R-g) (r:0≤ -a+o+yy-R+g-zz) (s3:0≤ 1+4*R-e+π₀)
 (targetBad:83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v≤ -1) (u:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m) (w:0≤ -2*d+o)
 (x:0≤ -d+P):False:=by
 rcases l0 with l0|l0;{rcases f4 with f4|f4;{rcases c with c|c|c;{rcases c4 with c4|c4;{linarith only[B,J,M,Q,a0,a9,b3,c,c4,c7,d4,e0,e1,f4,h,h0,j,k6,l0,p,r,targetBad,x]};{linarith only[B,J,M,Q,W,a0,a9,b3,b7,c,c4,d4,e0,e1,f4,h,h0,j,k6,p,r,targetBad,x]}};{linarith only[J,K,N,Q,S,U,a1,a3,a9,b1,b3,c,d0,d4,e0,e1,f4,h,p,r,targetBad,x]};{rcases g8 with g8|g8;{linarith only[J,S,a9,b1,d4,e0,f4,g8,p]};{rcases d6 with d6|d6;{rcases c4 with c4|c4;{linarith only[B,J,L,M,N,Q,W,b0,b3,c,c4,c7,d6,e0,e1,f4,g8,h,h0,j,k6,l0,r,targetBad,x]};{linarith only[B,J,L,M,N,Q,W,b0,b3,c,c3,c4,d2,d6,e0,e1,e9,f4,g8,h,j,l0,n,targetBad,x]}};{rcases c4 with c4|c4;{rcases u with u|u;{linarith only[A,B,J,L,U,W,a0,b0,c,c3,c4,c7,d2,d6,e0,e1,e2,e9,f4,h,j,l0,n,p,targetBad,u,x]};{linarith only[J,L,M,U,d6,e0,f4,u]}};{rcases u with u|u;{linarith only[A,B,J,L,U,W,a0,b0,c,c3,c4,d2,d6,e0,e1,e2,e9,f4,h,j,l0,n,p,targetBad,u,x]};{linarith only[J,L,M,U,d6,e0,f4,u]}}}}}};{rcases V with V|V;{rcases c with c|c|c;{linarith only[A,M,Q,V,a0,a8,a9,c,c3,c9,d2,d4,e1,e9,f4,gradeone,h,j,n,r,targetBad]};{rcases q8 with q8|q8;{rcases a5 with a5|a5|a5|a5|a5;{rcases d6 with d6|d6;{rcases j1 with j1|j1;{linarith only[A,F,N,Q,S,V,a1,a5,b1,b2,c,c3,d2,d6,d9,e2,e9,j1,k6,l0,n,p,p7,q8,s3,targetBad]};{linarith only[A,F,N,Q,S,U,V,W,a1,a5,b1,c,c3,d2,d6,e2,e9,j1,l0,n,p,q8,s3,targetBad]}};{linarith only[A,M,N,Q,U,V,a1,a5,a8,a9,b2,c,c3,d2,d6,e1,e9,f4,h1,k6,n,p7,q8,s3,targetBad,x]}};{linarith only[A,U,V,a5,a9,b2,d0,d4,k6,p7,q8]};{rcases d6 with d6|d6;{rcases j1 with j1|j1;{linarith only[A,F,N,Q,S,V,a1,b1,b2,c,c3,d2,d6,d9,e2,e9,h,j1,k6,l0,n,p,p7,q8,s3,targetBad]};{linarith only[F,N,S,V,W,a1,a5,b1,b2,b3,b7,c,e1,h,h0,j1,k6,l0,p,p7,r,targetBad]}};{linarith only[F,N,Q,S,U,V,W,a1,a5,b1,b2,b3,b7,c,c3,d2,d6,e1,e2,e9,h,h0,k6,l0,n,p,p7,r,s3,targetBad]}};{rcases d6 with d6|d6;{rcases j1 with j1|j1;{linarith only[A,F,N,Q,S,V,a1,b1,b2,c,c3,d2,d6,d9,e2,e9,h,j1,k6,l0,n,p,p7,q8,s3,targetBad]};{linarith only[F,N,S,V,W,a1,a5,a8,b1,b2,b3,b7,c,c3,c9,d2,e1,e9,f4,h,h0,j1,k6,l0,n,p,p7,r,targetBad,x]}};{linarith only[A,F,N,Q,S,U,V,a1,a5,b1,b2,c,c3,d2,d6,e1,e9,h,k6,n,p,p7,q8,s3,targetBad]}};{linarith only[A,F,N,Q,S,U,V,a1,a5,b1,b2,c,c3,d0,d2,d4,e1,e9,h,k6,n,p,p7,q8,targetBad]}};{linarith only[A,F,M,Q,V,a1,a9,b3,c,c3,d2,d4,e1,e9,h,j,n,p,q8,targetBad]}};{rcases j1 with j1|j1;{linarith only[A,M,V,a0,a8,a9,b0,b2,b8,c,c3,d2,e1,e9,f4,h,h1,j,j1,k6,n,p,p7,targetBad,x]};{rcases c1 with c1|c1|c1;{linarith only[A,V,W,a0,a8,a9,b0,b2,c,c1,c3,d2,d4,e1,e9,f4,h1,j,j1,k6,l0,n,p7,targetBad,x]};{rcases a5 with a5|a5|a5|a5|a5;{linarith only[A,N,V,W,a5,a8,a9,b0,b2,c,c1,c3,d2,d4,e1,e9,f4,h1,j1,k6,l0,n,p7,targetBad,x]};{linarith only[a5,c1]};{linarith only[N,S,V,W,a5,a8,b0,b1,b2,b3,c,c3,d2,e1,e9,f4,h,h1,j1,k6,l0,n,p7,targetBad,x]};{linarith only[A,N,V,W,a5,a8,b0,b2,c,c1,c3,d2,e1,e9,f4,h,h1,j1,k6,l0,n,p7,targetBad,x]};{linarith only[A,N,V,W,a5,a8,b0,b2,c,c1,c3,d2,e1,e9,f4,h,h1,j1,k6,l0,n,p7,targetBad,x]}};{linarith only[A,V,W,a0,a8,b0,b2,c,c1,c3,d2,d4,e1,e9,f4,h,h1,j,j1,k6,l0,n,p7,targetBad,x]}}}};{rcases c with c|c|c;{linarith only[M,Q,S,V,a0,a8,b1,b3,c,c3,c9,d2,d4,e1,e9,f4,gradezero,h,j,n,r,targetBad]};{rcases q8 with q8|q8;{rcases a5 with a5|a5|a5|a5|a5;{linarith only[F,N,Q,S,U,V,a1,a5,a8,a9,b1,b2,b3,c,c3,c9,d0,d2,e1,e9,f4,k6,n,p7,q8,r,targetBad]};{linarith only[A,F,N,Q,U,V,a1,a5,a8,a9,b2,c,c3,c9,d0,d2,e1,e9,f4,h,k6,n,p7,q8,r,targetBad]};{rcases f6 with f6|f6;{linarith only[N,Q,S,V,W,a1,a5,a8,b1,b2,b3,b7,c,c9,e1,f4,f6,h,h0,k6,p7,q8,r,targetBad,x]};{linarith only[N,Q,S,U,V,a1,a8,a9,b1,b2,b3,c,c3,c5,d0,d2,e1,e9,f4,f6,h,h1,k6,n,p7,targetBad]}};{rcases f6 with f6|f6;{linarith only[N,Q,S,V,W,a1,a5,b1,b2,b3,b7,c,e1,f6,h,h0,k6,p,p7,q8,r,targetBad,x]};{linarith only[F,N,Q,S,U,V,a1,a9,b1,b2,b3,c,c3,d0,d2,e1,e9,f6,h,k6,n,p,p7,targetBad]}};{linarith only[A,F,M,Q,V,a1,a5,a9,c,c3,d2,d4,e1,e9,h,j,n,p,targetBad]}};{linarith only[A,F,M,Q,V,a1,a9,b3,c,c3,d2,d4,e1,e9,h,j,n,p,q8,targetBad]}};{rcases b4 with b4|b4;{rcases c2 with c2|c2;{rcases a5 with a5|a5|a5|a5|a5;{rcases f6 with f6|f6;{linarith only[A,Q,V,a0,a5,a8,a9,b0,b2,c,c3,d2,e1,e9,f4,f6,h,h1,j,k6,n,p7,targetBad,x]};{linarith only[A,N,Q,V,a5,a8,a9,b2,b4,c,c2,c3,c5,d2,e9,f3,f4,f6,h,h1,j,k6,n,p7,targetBad]}};{rcases c1 with c1|c1|c1;{linarith only[A,M,Q,V,a5,a8,a9,b4,c,c1,c2,c3,d2,d4,e9,f4,h1,j,n,p,targetBad,x]};{linarith only[a5,c1]};{linarith only[A,N,U,V,a8,a9,b2,b4,c,c1,c3,c5,d0,d2,d4,e9,f3,f4,h,h1,j,k6,n,p7,targetBad,w]}};{rcases I with I|I|I;{linarith only[A,F,I,N,Q,S,V,a5,a8,a9,b1,b2,b4,c,c2,c3,d2,e9,f4,h,h1,k6,n,p7,targetBad]};{linarith only[I,N,Q,S,U,V,W,a5,a8,b0,b1,b2,b3,c,c3,d0,d2,e1,e9,f4,h,h1,k6,l0,n,p7,targetBad,x]};{linarith only[A,I,N,U,V,a8,a9,b2,b4,c,c3,c5,d0,d2,d4,e9,f3,f4,h,h1,j,k6,n,p7,targetBad,w]}};{rcases f6 with f6|f6;{rcases j1 with j1|j1;{linarith only[A,Q,V,a0,a8,a9,b0,c,c3,d2,e1,e9,f4,f6,h,h1,j,j1,n,p,targetBad,x]};{linarith only[a5,f6,j1]}};{linarith only[A,F,N,U,V,a8,a9,b2,b4,c,c2,c3,d0,d2,e9,f4,f6,h,h1,j,k6,n,p,p7,targetBad]}};{linarith only[A,F,M,Q,V,a0,a5,a8,b4,c,c2,c3,d2,d4,e9,f4,h,h1,j,n,p,targetBad]}};{linarith only[A,N,Q,U,V,a8,a9,b2,b4,c,c2,c3,c5,d0,d2,e9,f3,f4,h,h1,j,k6,n,p7,targetBad,w]}};{rcases c1 with c1|c1|c1;{rcases e5 with e5|e5;{linarith only[A,F,M,Q,V,a0,a8,a9,b0,b2,c,c1,c3,d2,e1,e5,e9,f4,h1,j,k6,n,p7,targetBad]};{rcases c2 with c2|c2;{rcases f6 with f6|f6;{linarith only[Q,e5,f6]};{linarith only[A,F,M,Q,U,V,a0,a8,a9,b2,b4,c,c1,c2,c3,d2,e9,f4,f6,h1,j,k6,n,p7,targetBad]}};{linarith only[A,F,M,Q,U,V,a0,a8,b2,b4,c,c1,c2,c3,d2,e9,f4,h1,j,k6,n,p7,targetBad,w,x]}}};{rcases c2 with c2|c2;{rcases f6 with f6|f6;{rcases a5 with a5|a5|a5|a5|a5;{linarith only[N,Q,S,V,W,a5,b0,b1,b3,c,c1,c3,d2,e1,e9,f6,h,l0,n,p,targetBad,x]};{linarith only[a5,c1]};{linarith only[A,N,Q,S,U,V,a5,a8,b1,b2,b4,c,c2,c3,d0,d2,e9,f4,f6,h,h1,k6,n,p7,targetBad,x]};{rcases j1 with j1|j1;{linarith only[N,Q,S,V,a8,b0,b1,b2,b3,c,c1,c9,e1,f4,f6,h,j1,k6,p,p7,r,targetBad,x]};{linarith only[a5,f6,j1]}};{linarith only[N,Q,V,W,a5,a8,b0,b2,b3,c,c1,c9,e1,f4,f6,h,k6,l0,p,p7,r,targetBad,x]}};{linarith only[A,F,N,Q,U,V,a8,a9,b2,b4,c,c1,c2,c3,d0,d2,e9,f4,f6,h,h1,k6,n,p7,targetBad]}};{rcases I with I|I|I;{linarith only[A,I,M,N,Q,U,V,a8,b2,b4,c,c1,c2,c3,c5,d2,d4,e9,f3,f4,h1,k6,n,p7,targetBad,w]};{linarith only[I,N,Q,U,V,a8,b0,b2,b3,c,c1,c2,c3,d0,d2,e9,f4,h,h1,k6,n,p7,targetBad,w,x]};{linarith only[A,I,N,U,V,a8,b0,b2,b4,c,c1,c2,c3,c5,d0,d2,e9,f3,f4,h,h1,k6,n,p7,targetBad,w]}}};{linarith only[A,U,V,a0,a8,a9,b2,b4,c,c1,c3,c5,d0,d2,d4,e9,f3,f4,h,h1,j,k6,n,p7,targetBad,w]}}}}}};{rcases f6 with f6|f6;{rcases g8 with g8|g8;{rcases c with c|c|c;{linarith only[M,Q,S,a0,a3,a7,b1,c,c3,d2,e1,e9,g8,gradeone,h,j,n,p,targetBad]};{rcases j1 with j1|j1;{linarith only[Q,S,a1,a3,a7,b1,b2,b3,c,c3,d2,e1,e9,g8,gradeone,h,j,j1,k6,n,p,p7,targetBad]};{rcases a5 with a5|a5|a5|a5|a5;{linarith only[N,Q,S,a1,a3,a5,a7,b1,b2,b3,c,c3,d2,e1,e9,g8,j1,k6,n,p,p7,targetBad,x]};{linarith only[A,a5,a7,a9,b8,d4,g8,j1]};{linarith only[Q,S,W,a3,a5,b1,b3,f6,j1,l0]};{linarith only[a5,f6,j1]};{linarith only[a5,a7,e1,g8,j1,w]}}};{rcases a5 with a5|a5|a5|a5|a5;{linarith only[A,Q,a3,a5,a9,b0,c,c3,d2,e1,e9,f6,g8,gradeone,h,j,n,p,targetBad]};{linarith only[A,Q,a3,a5,a7,a9,b0,b8,c,c3,d2,e1,e9,g8,gradeone,h,j,n,p,targetBad]};{linarith only[Q,S,W,a3,a5,a7,b1,b2,b3,g8,k6,l0,p7]};{rcases j1 with j1|j1;{linarith only[M,Q,S,a0,a3,b0,b1,c,c3,d2,e1,e9,f6,g8,h,j,j1,n,p,targetBad,x]};{linarith only[a5,f6,j1]}};{linarith only[Q,S,a0,a3,a5,a7,b0,b1,c,c3,d2,e1,e9,g8,gradeone,h,j,n,p,targetBad]}}};{rcases c1 with c1|c1|c1;{rcases c with c|c|c;{rcases E with E|E|E;{linarith only[E,F,K,M,Q,a0,a3,a7,b3,c,c1,d9,e1,g8,j,l0,p,r,targetBad]};{linarith only[E,K,M,Q,a0,a3,a7,c,c1,c3,d2,e9,g8,j,n,p,r,targetBad,x]};{linarith only[E,F,K,M,Q,a0,a3,a7,c,c1,c3,d2,e1,e9,j,n,p,r,targetBad]}};{linarith only[F,M,N,Q,a1,a3,a7,b2,b3,c,c1,c3,d0,d2,d9,e2,e9,g8,k6,l0,n,p,p7,targetBad]};{rcases E with E|E|E;{linarith only[E,K,Q,U,a0,a3,b0,b3,c,c1,d9,e1,f6,g8,j,l0,p,r,targetBad,x]};{linarith only[E,K,Q,W,a0,a3,b0,b3,c,c1,c3,d2,e9,f6,g8,j,l0,n,p,r,targetBad,x]};{linarith only[E,K,M,Q,W,a0,a3,b3,c,c1,e2,f6,g8,j,l0,p,r,targetBad,x]}}};{rcases c with c|c|c;{linarith only[K,M,N,Q,a3,a7,c,c1,c3,d2,e1,e9,f6,g8,h,n,p,r,targetBad,x]};{linarith only[N,Q,U,W,a1,a3,a7,b2,b3,c,d0,e2,g8,h,k6,l0,n,p,p7,q,targetBad,x]};{rcases m4 with m4|m4;{linarith only[N,Q,U,W,a3,b0,b3,c,c1,c9,d0,e1,f6,g8,h,l0,m4,p,r,targetBad,x]};{rcases j1 with j1|j1;{linarith only[K,N,Q,S,a3,b0,b1,c,c1,c3,d2,e1,e9,f6,h,j1,n,p,r,targetBad,x]};{linarith only[K,N,Q,W,a3,b3,c,c1,e0,e1,f6,g8,gradeone,h,j1,l0,m4,p,r,targetBad]}}}};{linarith only[c1,d4,f6]}}};{rcases V with V|V;{rcases c with c|c|c;{linarith only[A,K,M,V,a0,a9,c,c3,d2,d4,e2,e9,f6,h,j,n,p,r,targetBad,x]};{linarith only[M,N,Q,S,V,W,a1,b1,b3,b8,c,c3,c5,d2,e2,e9,f6,h,l0,n,p,targetBad]};{rcases u with u|u;{rcases d6 with d6|d6;{linarith only[A,K,L,N,Q,U,V,a9,b0,c,c3,d0,d2,d6,e1,e9,f6,h,j,n,r,targetBad,x]};{rcases I with I|I|I;{linarith only[A,I,K,L,M,U,V,a0,b0,c,c3,d2,d6,e2,e9,f6,j,n,p,r,targetBad,u,x]};{linarith only[A,I,K,L,U,V,a0,b0,c,c3,d0,d2,d6,e2,e9,f6,h,j,n,r,targetBad,u,x]};{linarith only[A,I,K,L,U,V,a0,b0,c,c3,d0,d2,d6,e2,e9,f6,h,j,n,r,targetBad,u,x]}}};{rcases d6 with d6|d6;{linarith only[A,K,L,N,Q,U,V,a9,b0,c,c3,d0,d2,d6,e1,e9,f6,h,j,n,r,targetBad,x]};{linarith only[A,L,Q,U,V,a0,b0,b2,c,c3,d0,d2,d6,e2,e9,f6,h,j,k6,n,p7,targetBad,u,x]}}}};{rcases b4 with b4|b4;{rcases c with c|c|c;{linarith only[A,K,M,Q,V,a0,a9,c,c3,d2,e1,e9,f6,h,j,n,p,r,targetBad,x]};{linarith only[N,Q,S,U,V,a1,a9,b1,b2,b3,c,c3,c5,d0,d2,e1,e9,f6,h,k6,n,p,p7,targetBad]};{rcases g8 with g8|g8;{linarith only[Q,S,V,a9,b1,b2,f6,g8,k6,p7]};{rcases d6 with d6|d6;{rcases u with u|u;{linarith only[A,K,L,N,Q,U,V,a0,b0,c,c3,d0,d2,d6,e2,e9,f6,h,n,r,targetBad,u,x]};{linarith only[A,F,L,N,Q,U,V,a9,b0,b4,c,c3,d0,d2,d6,e1,e9,f6,h,n,targetBad,u]}};{rcases I with I|I|I;{rcases u with u|u;{rcases c2 with c2|c2;{linarith only[A,I,K,L,M,U,V,a0,b0,c,c2,c3,d2,d6,e2,e9,f6,j,n,r,targetBad,u,x]};{linarith only[A,I,K,L,M,U,V,a0,b0,c,c2,c3,d2,d6,e2,e9,j,n,p,r,targetBad,u,x]}};{linarith only[A,I,L,M,N,U,V,a9,b4,c,c3,c5,d2,d6,e9,f3,g8,j,n,p,targetBad,u,w]}};{linarith only[A,I,K,L,U,V,a0,a9,b0,c,c3,d0,d2,d6,e1,e9,f6,h,j,n,r,targetBad,x]};{rcases u with u|u;{linarith only[A,I,K,L,U,V,a0,b0,c,c3,d0,d2,d6,e1,e2,e9,h,j,n,r,targetBad,u,x]};{linarith only[A,I,L,M,N,U,V,a9,b0,b4,c,c3,c5,d2,d6,e9,f3,h,j,n,targetBad,u,w]}}}}}};{rcases c with c|c|c;{linarith only[A,F,K,M,Q,V,a0,a9,c,c3,d2,e1,e9,f6,h,j,n,p,r,targetBad]};{linarith only[F,N,Q,S,U,V,a1,a9,b1,b2,b3,c,c3,d0,d2,e1,e9,f6,h,k6,n,p,p7,targetBad]};{rcases c2 with c2|c2;{rcases d6 with d6|d6;{rcases u with u|u;{linarith only[A,K,L,N,U,V,a9,b0,c,c2,c3,d0,d2,d6,e1,e2,e9,f6,h,j,n,r,targetBad,u,x]};{linarith only[A,L,M,N,Q,U,V,a9,b4,c,c2,c3,c5,d2,d6,e9,f3,f6,h,j,n,targetBad,u]}};{rcases u with u|u;{linarith only[A,K,L,U,V,a0,b0,c,c2,c3,d0,d2,d6,e2,e9,f6,h,j,n,r,targetBad,u,x]};{rcases I with I|I|I;{linarith only[A,F,I,L,U,V,a0,a9,b4,c,c2,c3,d2,d6,e9,f6,h,j,n,p,targetBad,u]};{linarith only[A,F,I,L,U,V,a0,a9,b4,c,c2,c3,d2,d6,e9,f6,h,j,n,p,targetBad,u]};{linarith only[A,F,I,L,U,V,a0,a9,b4,c,c2,c3,d2,d6,e9,f6,h,j,n,p,targetBad,u]}}}};{rcases u with u|u;{rcases d6 with d6|d6;{linarith only[A,K,L,N,Q,U,V,b0,c,c2,c3,d0,d2,d6,e9,f6,h,j,n,r,targetBad,u,x]};{rcases I with I|I|I;{linarith only[A,I,K,L,U,V,a0,b0,c,c2,c3,d2,d6,e2,e9,h,j,n,p,r,targetBad,u,x]};{linarith only[A,I,K,L,U,V,a0,b0,c,c2,c3,d0,d2,d6,e9,f6,h,j,n,r,targetBad,u,x]};{linarith only[A,I,K,L,U,V,a0,b0,c,c2,c3,d0,d2,d6,e2,e9,h,j,n,r,targetBad,u,x]}}};{rcases d6 with d6|d6;{linarith only[A,L,M,N,Q,U,V,b4,c,c2,c3,d2,d6,e9,f6,h,j,n,targetBad,u,w,x]};{rcases I with I|I|I;{linarith only[A,I,L,U,V,a0,b0,b4,c,c2,c3,c5,d2,d6,e9,f3,h,j,n,p,targetBad,u,w]};{linarith only[A,I,L,U,V,a0,b0,b3,b4,c,c2,c3,c5,d2,d6,e9,f3,f6,gradeone,h,j,n,q,targetBad,u,w]};{linarith only[A,I,L,U,V,a0,b0,b4,c,c2,c3,c5,d2,d6,e9,f3,h,j,j4,n,targetBad,u,w]}}}}}}}}}

private theorem branch62r_18 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (A:0≤ -g) (B:0≤ -l-2*a+o-4*R+2*g-2*yr) (E:0≤ -e∨0≤ -g₁∧0≤ 2*d-o∨0≤ -1+g₁∧0≤ -1-2*d+o)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P) (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m) (J:0≤ a-o+2*R-T-2*g+uu)
 (K:0≤ 1+yy+v-g+zz) (L:0≤ 1+4*T+π₀) (M:0≤ i)
 (N:0≤ 1-z) (Q:0≤ k+2*i-m) (S:0≤ -e∨0≤ -g∧0≤ -y∨0≤ -1+g∧0≤ -1+y)
 (U:0≤ -i+e) (V:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m) (W:0≤ 1-i-H)
 (a0:0≤ a) (a1:0≤ zd) (a3:0≤ -2*l+4*i+3*m)
 (a5:0≤ -b∨0≤ -a∨0≤ -2+a∨0≤ 1+k∨0≤ R) (a7:0≤ k+2*i) (a8:0≤ -a+o-2*R+T+2*g-uu)
 (a9:0≤ 2*o+4*g-m) (b0:0≤ g₁) (b1:0≤ -a+2*o+i+y)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr) (b3:0≤ g) (b4:0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (b7:0≤ k-2*a-4*R+4*H-2*xr) (b8:0≤ 2*a+2*i+4*R+m) (b9:0≤ 1-y)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁) (c0:0≤ 1+yy+v-g+xr-yr+zz) (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m)
 (c2:0≤ -d∨0≤ -1+d) (c3:0≤ -yy) (c4:0≤ -xr+yr∨0≤ yr)
 (c5:0≤ 2+2*a-2*o+2*i+4*R-m-2*y+4*P) (c7:0≤ -k+2*a+4*R-4*H+2*xr) (c9:0≤ yy+v-g+zz+rB)
 (d0:0≤ 1-e) (d2:0≤ yy+v-g+rA) (d4:0≤ m)
 (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀) (d9:0≤ -H+e) (e0:0≤ 1-rB)
 (e1:0≤ d) (e2:0≤ 1+2*d-o) (e5:0≤ -m∨0≤ -1+m)
 (e9:0≤ yy+g-rA) (f3:0≤ y) (f4:0≤ -2-uu+rB∨0≤ uu-rB)
 (f6:0≤ -k-2*i∨0≤ -2+k+2*i) (g8:0≤ -k-2*o-4*i-2*R∨0≤ -4+k+2*o+4*i+2*R) (gradeone:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*v+4*yy)
 (gradezero:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+4*yy-R+2*v+P) (h:0≤ i-b) (h0:0≤ yy+v-g+xr-yr+zz+rC)
 (h1:0≤ rB) (h3:0≤ -4-k+2*o+2*R∨0≤ k-2*o-2*R) (j:0≤ a-z)
 (j1:0≤ -i∨0≤ -1+i) (j4:0≤ b) (k6:0≤ -yr-rC)
 (l0:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g) (m4:0≤ -a-o-T-4*g₁-rB∨0≤ -2+a+o+T+4*g₁+rB) (n:0≤ yy)
 (p:0≤ k+3*i+T) (p7:0≤ rC) (q:0≤ 1+yy+v-g)
 (q8:0≤ -1-R+g∨0≤ R-g) (r:0≤ -a+o+yy-R+g-zz) (s3:0≤ 1+4*R-e+π₀)
 (targetBad:83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v≤ -1) (u:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m) (w:0≤ -2*d+o)
 (x:0≤ -d+P):False:=by
 rcases S with S|S|S;{rcases f4 with f4|f4;{rcases c with c|c|c;{rcases h3 with h3|h3;{linarith only[F,M,Q,S,a0,a3,b2,b3,b7,c,c0,c3,d2,d4,d9,e2,e9,h,h3,j,n,p,r,targetBad]};{linarith only[A,F,M,Q,a3,a9,c,c3,d2,d4,e1,e9,h,h3,j,n,p,targetBad]}};{linarith only[F,J,N,Q,S,U,a1,a3,a9,b1,b3,b9,c,c3,d2,d4,e0,e1,e9,f4,h,n,p,targetBad]};{rcases h3 with h3|h3;{rcases d6 with d6|d6;{rcases f6 with f6|f6;{linarith only[F,Q,S,U,a0,a3,b0,b2,b3,b7,c,c0,c3,d2,d9,e1,e9,f6,h,h3,j,n,p,r,targetBad]};{linarith only[F,K,L,N,Q,S,U,a3,b0,c,c3,d2,d6,e2,e9,f6,h,h3,j,n,r,targetBad]}};{rcases u with u|u;{rcases f6 with f6|f6;{linarith only[F,Q,S,U,a0,a3,b0,b2,b3,b7,c,c0,c3,d2,d9,e1,e9,f6,h,h3,j,n,p,r,targetBad]};{rcases V with V|V;{linarith only[A,K,L,S,U,V,a0,b0,c,c3,d2,d6,e2,e9,f6,h,j,n,p,r,targetBad,u,x]};{rcases c2 with c2|c2;{linarith only[A,K,L,S,U,V,a0,b0,c,c2,c3,d2,d6,e2,e9,f6,h,j,n,r,targetBad,u,x]};{linarith only[A,K,L,S,U,V,a0,b0,c,c2,c3,d2,d6,e2,e9,h,j,n,p,r,targetBad,u,x]}}}};{linarith only[J,L,M,U,d6,e0,f4,u]}}};{rcases d6 with d6|d6;{rcases f6 with f6|f6;{linarith only[A,F,S,U,a3,a9,b0,c,c3,d2,d4,e1,e9,f6,h,h3,j,n,p,targetBad]};{linarith only[A,F,L,N,Q,S,U,a3,a9,b0,b1,b9,c,c3,d2,d6,e1,e9,f6,h,h3,n,targetBad]}};{rcases u with u|u;{rcases f6 with f6|f6;{linarith only[A,S,U,a3,b0,c,c3,d2,d4,e1,e9,f6,h,h3,j,n,p,targetBad,u,x]};{linarith only[A,J,L,M,N,Q,U,a3,b0,c,c3,d2,d6,e0,e1,e9,f4,f6,h,h3,n,targetBad,u,x]}};{linarith only[J,L,M,U,d6,e0,f4,u]}}}}};{rcases c with c|c|c;{linarith only[A,M,Q,a0,a3,a8,a9,c,c3,c9,d2,d4,e1,e9,f4,gradezero,h,j,n,r,targetBad]};{rcases q8 with q8|q8;{rcases f6 with f6|f6;{rcases l0 with l0|l0;{linarith only[Q,S,U,a3,b1,b2,b3,b9,d9,f6,k6,l0,p7,q8]};{linarith only[Q,S,U,a3,b1,b2,b3,b9,d9,f6,k6,l0,p7,q8]}};{linarith only[F,N,Q,S,U,a1,a3,b1,b2,b3,b9,c,c3,d2,e1,e2,e9,f6,h,k6,n,p,p7,targetBad]}};{linarith only[M,Q,a1,a3,a8,a9,b3,b8,c,c3,c9,d2,d4,e1,e9,f4,gradezero,h,j,n,q8,r,targetBad]}};{rcases b4 with b4|b4;{rcases c2 with c2|c2;{rcases f6 with f6|f6;{linarith only[A,Q,S,U,a0,a3,a8,a9,b0,c,c3,d2,e1,e9,f4,f6,h,h1,j,n,p,targetBad,x]};{linarith only[A,N,Q,S,U,a3,a8,a9,b4,c,c2,c3,c5,d2,e9,f3,f4,f6,h,h1,j,n,p,targetBad]}};{linarith only[A,N,Q,S,U,a3,a8,a9,b4,c,c2,c3,c5,d2,e9,f3,f4,h,h1,j,n,p,targetBad,w]}};{rcases c2 with c2|c2;{rcases f6 with f6|f6;{linarith only[A,Q,S,U,a0,a3,a8,a9,b0,c,c3,c9,d2,e1,e9,f4,f6,h,j,n,p,r,targetBad,x]};{linarith only[A,Q,S,U,a0,a3,a8,a9,b4,c,c2,c3,c5,d2,e9,f3,f4,f6,h,h1,j,n,p,targetBad]}};{rcases V with V|V;{linarith only[A,S,U,V,a0,a8,a9,b0,b8,c,c2,c3,c5,d2,e9,f3,f4,h,h1,j,n,p,targetBad,w]};{linarith only[A,Q,S,U,V,a0,a8,b4,c,c2,c3,c5,d2,d4,e9,f3,f4,h,h1,j,n,p,targetBad,w]}}}}}};{exact branch62r_17 A B E F I J K L M N Q S U V W a0 a1 a3 a5 a7 a8 a9 b0 b1 b2 b3 b4 b7 b8 c c1 c2 c3 c4 c5 c7 c9 d0 d2 d4 d6 d9 e0 e1 e2 e5 e9 f3 f4 f6 g8 gradeone gradezero h h0 h1 j j1 j4 k6 l0 m4 n p p7 q q8 r s3 targetBad u w x};{linarith only[A,S]}

private theorem branch62r_19 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (A:0≤ -g) (B:0≤ -l-2*a+o-4*R+2*g-2*yr) (E:0≤ -e∨0≤ -g₁∧0≤ 2*d-o∨0≤ -1+g₁∧0≤ -1-2*d+o)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P) (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m) (J:0≤ a-o+2*R-T-2*g+uu)
 (K:0≤ 1+yy+v-g+zz) (L:0≤ 1+4*T+π₀) (M:0≤ i)
 (N:0≤ 1-z) (Q:0≤ k+2*i-m) (S:0≤ -e∨0≤ -g∧0≤ -y∨0≤ -1+g∧0≤ -1+y)
 (U:0≤ -i+e) (V:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m) (W:0≤ 1-i-H)
 (a0:0≤ a) (a1:0≤ zd) (a3:0≤ -2*l+4*i+3*m)
 (a5:0≤ -b∨0≤ -a∨0≤ -2+a∨0≤ 1+k∨0≤ R) (a7:0≤ k+2*i) (a8:0≤ -a+o-2*R+T+2*g-uu)
 (a9:0≤ 2*o+4*g-m) (b0:0≤ g₁) (b1:0≤ -a+2*o+i+y)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr) (b3:0≤ g) (b4:0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (b7:0≤ k-2*a-4*R+4*H-2*xr) (b8:0≤ 2*a+2*i+4*R+m) (b9:0≤ 1-y)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁) (c0:0≤ 1+yy+v-g+xr-yr+zz) (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m)
 (c2:0≤ -d∨0≤ -1+d) (c3:0≤ -yy) (c4:0≤ -xr+yr∨0≤ yr)
 (c5:0≤ 2+2*a-2*o+2*i+4*R-m-2*y+4*P) (c7:0≤ -k+2*a+4*R-4*H+2*xr) (c9:0≤ yy+v-g+zz+rB)
 (d0:0≤ 1-e) (d2:0≤ yy+v-g+rA) (d4:0≤ m)
 (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀) (d9:0≤ -H+e) (e0:0≤ 1-rB)
 (e1:0≤ -1-d∨0≤ d) (e2:0≤ 1+2*d-o) (e5:0≤ -m∨0≤ -1+m)
 (e9:0≤ yy+g-rA) (f3:0≤ y) (f4:0≤ -2-uu+rB∨0≤ uu-rB)
 (f6:0≤ -k-2*i∨0≤ -2+k+2*i) (g8:0≤ -k-2*o-4*i-2*R∨0≤ -4+k+2*o+4*i+2*R) (gradeone:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*v+4*yy)
 (gradezero:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+4*yy-R+2*v+P) (h:0≤ i-b) (h0:0≤ yy+v-g+xr-yr+zz+rC)
 (h1:0≤ rB) (h3:0≤ -4-k+2*o+2*R∨0≤ k-2*o-2*R) (j:0≤ a-z)
 (j1:0≤ -i∨0≤ -1+i) (j4:0≤ b) (k6:0≤ -yr-rC)
 (l0:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g) (m4:0≤ -a-o-T-4*g₁-rB∨0≤ -2+a+o+T+4*g₁+rB) (n:0≤ yy)
 (p:0≤ k+3*i+T) (p7:0≤ rC) (q:0≤ 1+yy+v-g)
 (q8:0≤ -1-R+g∨0≤ R-g) (r:0≤ -a+o+yy-R+g-zz) (s3:0≤ 1+4*R-e+π₀)
 (targetBad:83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v≤ -1) (u:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m) (w:0≤ -2*d+o)
 (x:0≤ -d+P):False:=by
 rcases e1 with e1|e1;{linarith only[A,a9,d4,e1,e2]};{exact branch62r_18 A B E F I J K L M N Q S U V W a0 a1 a3 a5 a7 a8 a9 b0 b1 b2 b3 b4 b7 b8 b9 c c0 c1 c2 c3 c4 c5 c7 c9 d0 d2 d4 d6 d9 e0 e1 e2 e5 e9 f3 f4 f6 g8 gradeone gradezero h h0 h1 h3 j j1 j4 k6 l0 m4 n p p7 q q8 r s3 targetBad u w x}

private theorem branch62r_20 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (A:0≤ -g) (B:0≤ -l-2*a+o-4*R+2*g-2*yr) (E:0≤ -e∨0≤ -g₁∧0≤ 2*d-o∨0≤ -1+g₁∧0≤ -1-2*d+o)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P) (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m) (J:0≤ a-o+2*R-T-2*g+uu)
 (K:0≤ 1+yy+v-g+zz) (L:0≤ 1+4*T+π₀) (M:0≤ i)
 (N:0≤ 1-z) (Q:0≤ k+2*i-m) (S:0≤ -e∨0≤ -g∧0≤ -y∨0≤ -1+g∧0≤ -1+y)
 (U:0≤ -i+e) (V:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m) (W:0≤ 1-i-H)
 (a0:0≤ a) (a1:0≤ zd) (a3:0≤ -2*l+4*i+3*m)
 (a5:0≤ -b∨0≤ -a∨0≤ -2+a∨0≤ 1+k∨0≤ R) (a7:0≤ k+2*i) (a8:0≤ -a+o-2*R+T+2*g-uu)
 (a9:0≤ 2*o+4*g-m) (b0:0≤ g₁) (b1:0≤ -a+2*o+i+y)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr) (b3:0≤ g) (b4:0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (b7:0≤ k-2*a-4*R+4*H-2*xr) (b8:0≤ 2*a+2*i+4*R+m) (b9:0≤ 1-y)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁) (c0:0≤ 1+yy+v-g+xr-yr+zz) (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m)
 (c2:0≤ -d∨0≤ -1+d) (c3:0≤ -yy) (c4:0≤ -xr+yr∨0≤ yr)
 (c5:0≤ 2+2*a-2*o+2*i+4*R-m-2*y+4*P) (c7:0≤ -k+2*a+4*R-4*H+2*xr) (c9:0≤ yy+v-g+zz+rB)
 (d0:0≤ 1-e) (d2:0≤ yy+v-g+rA) (d4:0≤ m)
 (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀) (d7:0≤ 1-rA) (d9:0≤ -H+e)
 (e0:0≤ 1-rB) (e1:0≤ -1-d∨0≤ d) (e2:0≤ 1+2*d-o)
 (e5:0≤ -m∨0≤ -1+m) (e9:0≤ yy+g-rA∨0≤ -2-yy-g+rA) (f3:0≤ y)
 (f4:0≤ -2-uu+rB∨0≤ uu-rB) (f6:0≤ -k-2*i∨0≤ -2+k+2*i) (g8:0≤ -k-2*o-4*i-2*R∨0≤ -4+k+2*o+4*i+2*R)
 (gradeone:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*v+4*yy) (gradezero:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+4*yy-R+2*v+P) (h:0≤ i-b)
 (h0:0≤ yy+v-g+xr-yr+zz+rC) (h1:0≤ rB) (h3:0≤ -4-k+2*o+2*R∨0≤ k-2*o-2*R)
 (j:0≤ a-z) (j1:0≤ -i∨0≤ -1+i) (j4:0≤ b)
 (k6:0≤ -yr-rC) (l0:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g) (m4:0≤ -a-o-T-4*g₁-rB∨0≤ -2+a+o+T+4*g₁+rB)
 (n:0≤ yy) (p:0≤ k+3*i+T) (p7:0≤ rC)
 (q:0≤ 1+yy+v-g) (q8:0≤ -1-R+g∨0≤ R-g) (r:0≤ -a+o+yy-R+g-zz)
 (s3:0≤ 1+4*R-e+π₀) (targetBad:83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v≤ -1) (u:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (w:0≤ -2*d+o) (x:0≤ -d+P):False:=by
 rcases e9 with e9|e9;{exact branch62r_19 A B E F I J K L M N Q S U V W a0 a1 a3 a5 a7 a8 a9 b0 b1 b2 b3 b4 b7 b8 b9 c c0 c1 c2 c3 c4 c5 c7 c9 d0 d2 d4 d6 d9 e0 e1 e2 e5 e9 f3 f4 f6 g8 gradeone gradezero h h0 h1 h3 j j1 j4 k6 l0 m4 n p p7 q q8 r s3 targetBad u w x};{linarith only[b3,d7,e9,n]}

private theorem branch62r_21 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rC:ℤ}
 (A:0≤ a+2*d-i+e-m+4*g₁) (B:0≤ -l-2*a+o-4*R+2*g-2*yr) (C:0≤ yr-uu∨0≤ yr-zz)
 (E:0≤ -e∨0≤ -g₁∧0≤ 2*d-o∨0≤ -1+g₁∧0≤ -1-2*d+o) (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P) (J:0≤ a-o+2*R-T-2*g+uu)
 (K:0≤ 1+yy+v-g+zz) (L:0≤ 1+4*T+π₀) (M:0≤ i)
 (N:0≤ 1-z) (Q:0≤ k+2*i-m) (S:0≤ -e∨0≤ -g∧0≤ -y∨0≤ -1+g∧0≤ -1+y)
 (U:0≤ -i+e) (W:0≤ 1-i-H) (hx62:0≤ d+P)
 (a0:0≤ a) (a1:0≤ zd) (a2:0≤ uu-zz)
 (a3:0≤ -2*l+4*i+3*m) (a5:0≤ -b∨0≤ -a∨0≤ -2+a∨0≤ 1+k∨0≤ R) (a7:0≤ k+2*i)
 (a8:0≤ -a+o-2*R+T+2*g-uu) (a9:0≤ 2*o+4*g-m) (b0:0≤ g₁)
 (b1:0≤ -a+2*o+i+y) (b2:0≤ l+2*a-o+4*R-2*g+2*yr) (b3:0≤ g)
 (b7:0≤ k-2*a-4*R+4*H-2*xr) (b8:0≤ 2*a+2*i+4*R+m) (b9:0≤ 1-y)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁) (c3:0≤ -yy) (c5:0≤ 2+2*a-2*o+2*i+4*R-m-2*y+4*P)
 (c8:0≤ a-o-yy+R-g+zz) (d0:0≤ 1-e) (d2:0≤ yy+v-g+rA)
 (d4:0≤ m) (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀) (d7:0≤ 1-rA)
 (d9:0≤ -H+e) (e1:0≤ -1-d∨0≤ d) (e2:0≤ 1+2*d-o)
 (e5:0≤ -m∨0≤ -1+m) (e9:0≤ yy+g-rA∨0≤ -2-yy-g+rA) (f3:0≤ y)
 (f6:0≤ -k-2*i∨0≤ -2+k+2*i) (gradeone:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*v+4*yy) (gradezero:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+4*yy-R+2*v+P)
 (h:0≤ i-b) (h0:0≤ yy+v-g+xr-yr+zz+rC) (h5:0≤ -a+z∨0≤ -2+a-z)
 (j:0≤ a-z) (j1:0≤ -i∨0≤ -1+i) (j8:0≤ -g∨0≤ -1+g)
 (k6:0≤ -yr-rC) (l0:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g) (n:0≤ yy)
 (p:0≤ k+3*i+T) (p7:0≤ rC) (q:0≤ 1+yy+v-g)
 (q8:0≤ -1-R+g∨0≤ R-g) (r:0≤ -a+o+yy-R+g-zz) (s3:0≤ 1+4*R-e+π₀)
 (targetBad:83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v≤ -1) (w:0≤ -2*d+o) (x:0≤ -d+P):False:=by
 rcases C with C|C;{rcases e9 with e9|e9;{rcases c with c|c|c;{rcases e1 with e1|e1;{linarith only[B,C,F,J,Q,W,a0,a2,a9,b1,b7,b9,c,c8,d4,e1,e2,h,h0,j,k6,n,p,targetBad]};{linarith only[B,C,J,M,Q,a2,a9,c,c3,c8,d2,d4,e1,e9,h,j,n,p,targetBad,w,x]}};{rcases j1 with j1|j1;{rcases e1 with e1|e1;{linarith only[a0,b1,b9,e1,e2,j1]};{rcases j8 with j8|j8;{rcases q8 with q8|q8;{rcases f6 with f6|f6;{rcases d6 with d6|d6;{linarith only[B,C,F,J,N,Q,a1,b1,b7,b9,c,d6,d9,e1,e2,f6,h,h0,j1,j8,k6,p,q8,r,s3,targetBad]};{linarith only[Q,U,d6,f6,j1,j8,q8,s3]}};{linarith only[M,N,Q,a1,a3,b1,b2,b3,b8,b9,c,c3,c5,d2,e2,e9,f6,h,j1,k6,n,p,p7,targetBad]}};{linarith only[B,C,F,J,M,a1,a7,a9,b3,c,c3,d2,d4,e1,e9,h,j,j1,n,p,q8,targetBad]}};{linarith only[B,C,J,M,N,a0,a1,a2,a3,b1,b7,b9,c,c5,c8,d0,d9,e1,h,h0,j1,j8,k6,n,p,p7,targetBad]}}};{rcases j8 with j8|j8;{rcases e1 with e1|e1;{linarith only[a9,d4,e1,e2,j8]};{rcases a5 with a5|a5|a5|a5|a5;{linarith only[M,N,Q,W,a1,a3,a5,b1,b2,b3,b7,b8,b9,c,c3,c5,d2,e1,e2,e9,h0,j1,k6,n,p,p7,r,targetBad]};{linarith only[Q,W,a1,a3,a5,a9,b2,b3,b7,b8,c,d4,e1,h,h0,j,j1,k6,p,r,targetBad,x]};{rcases d6 with d6|d6;{rcases h5 with h5|h5;{linarith only[N,a5,h5]};{rcases f6 with f6|f6;{linarith only[B,C,J,Q,U,W,a1,a9,b1,b3,b7,b9,c,d4,d6,e1,f6,gradeone,h,h0,h5,j1,k6,p,r,s3,targetBad]};{linarith only[B,C,F,N,Q,U,a1,a2,a8,b1,b9,c,c3,c8,d2,d6,e1,e9,f6,h,h5,j1,j8,n,s3,targetBad]}}};{linarith only[B,C,N,Q,U,a1,a2,a5,a8,a9,b8,c,c3,c5,c8,d2,d6,e1,e9,f3,h,j1,j8,n,s3,targetBad]}};{rcases f6 with f6|f6;{linarith only[a5,f6,j1]};{linarith only[N,Q,U,a1,a3,b1,b2,b3,b8,b9,c,c3,c5,d0,d2,e2,e9,f6,h,k6,n,p,p7,targetBad]}};{linarith only[Q,a1,a3,a5,a9,c,c3,d2,d4,e1,e9,h,j,j1,j8,n,p,targetBad,x]}}};{linarith only[B,C,J,N,Q,U,hx62,a1,b1,b9,c,c3,d0,d2,d4,e2,e9,h,j,j8,k6,n,p,p7,targetBad]}}};{rcases f6 with f6|f6;{rcases j8 with j8|j8;{rcases e1 with e1|e1;{linarith only[a9,d4,e1,e2,j8]};{rcases j1 with j1|j1;{linarith only[Q,a2,a3,a8,a9,b0,c,c3,c8,d2,e1,e9,f6,gradeone,h,j,j1,j8,n,p,targetBad]};{rcases a5 with a5|a5|a5|a5|a5;{linarith only[B,C,N,a2,a5,a7,a8,a9,b0,b8,c,c8,d2,d4,e1,e9,j1,j8,n,p,targetBad,x]};{linarith only[B,C,Q,a2,a5,a7,a8,a9,b0,b8,c,c8,d2,e1,e9,f6,h,j,j1,j8,n,targetBad,x]};{rcases h5 with h5|h5;{linarith only[N,a5,h5]};{linarith only[B,C,J,W,a2,a9,b0,b3,b7,c,c8,d4,e1,f6,gradeone,h,h0,h5,j1,k6,n,p,targetBad]}};{linarith only[a5,f6,j1]};{linarith only[B,C,N,W,a0,a2,a5,a7,a8,a9,b0,b7,c,c8,d4,e1,gradeone,h,h0,j1,j8,k6,n,targetBad]}}}};{linarith only[A,B,C,J,M,W,a0,a2,b0,b1,b7,b9,c,c8,d0,d4,f6,gradeone,h,h0,j,j8,k6,n,p,targetBad]}};{linarith only[B,C,N,U,a2,a3,a8,b0,b1,b3,b9,c,c5,c8,d0,d2,e2,e9,f6,h,k6,n,p,p7,targetBad]}}};{linarith only[b3,d7,e9,n]}};{rcases d6 with d6|d6;{rcases e1 with e1|e1;{rcases j8 with j8|j8;{linarith only[a9,d4,e1,e2,j8]};{rcases c with c|c|c;{linarith only[B,C,Q,U,W,a0,a2,a8,b1,b7,b9,c,c8,d0,d4,e1,e2,gradeone,h,h0,j,j8,k6,n,p7,targetBad]};{linarith only[B,C,Q,U,W,a0,a1,a2,a8,b1,b7,b9,c,c8,d0,d4,e1,e2,gradeone,h,h0,j,j8,k6,n,p7,targetBad]};{linarith only[A,B,C,Q,U,W,hx62,a0,a2,a8,b1,b7,b9,c,c8,d0,d4,e1,e2,h,h0,j,j8,k6,n,p,p7,targetBad]}}};{rcases e9 with e9|e9;{rcases c with c|c|c;{linarith only[B,C,M,Q,a3,c,c3,c8,d2,d4,e1,e9,gradezero,h,j,n,p,targetBad,w]};{rcases q8 with q8|q8;{rcases S with S|S|S;{rcases f6 with f6|f6;{rcases l0 with l0|l0;{linarith only[Q,S,U,a3,b1,b2,b9,d6,d9,f6,k6,l0,p7,q8,s3]};{linarith only[Q,S,U,a3,b1,b9,d6,d9,f6,l0,q8,s3]}};{linarith only[F,N,Q,S,U,a1,a3,b1,b2,b3,b9,c,c3,d2,d6,e1,e9,f6,h,k6,n,p,p7,s3,targetBad]}};{rcases e5 with e5|e5;{rcases a5 with a5|a5|a5|a5|a5;{rcases j1 with j1|j1;{linarith only[F,K,N,S,a1,a3,a5,a7,b1,b2,b7,c,d6,d9,e2,e5,h0,j1,k6,p,q8,r,s3,targetBad]};{linarith only[F,N,Q,S,W,a1,a3,a5,a9,b1,b2,b3,b7,c,e2,h0,j,j1,k6,p,p7,r,targetBad]}};{linarith only[Q,S,U,a1,a3,a5,b8,c,c3,d2,d4,d6,e1,e5,e9,h,j,n,p,q8,s3,targetBad,w,x]};{rcases j1 with j1|j1;{linarith only[F,K,N,S,a1,a3,a7,b1,b2,b7,c,d6,d9,e2,e5,h,h0,j1,k6,p,q8,r,s3,targetBad]};{rcases l0 with l0|l0;{linarith only[B,C,N,S,U,W,a1,a5,b1,b3,b7,c,c8,d6,e1,e5,h,h0,j1,k6,l0,n,p,s3,targetBad,x]};{linarith only[B,C,N,S,U,W,a1,a5,b1,b3,b7,c,c8,d6,e1,e5,h,h0,j1,k6,l0,n,p,s3,targetBad,x]}}};{rcases j1 with j1|j1;{linarith only[F,K,N,S,a1,a3,a7,b1,b2,b7,c,d6,d9,e2,e5,h,h0,j1,k6,p,q8,r,s3,targetBad]};{linarith only[F,N,S,U,a1,a3,a5,b1,c,c3,d2,d6,e1,e5,e9,h,j1,n,p,q8,s3,targetBad]}};{linarith only[F,N,S,U,a1,a3,a5,a7,b1,b2,b7,c,d0,d6,d9,e2,e5,h,h0,k6,p,q8,r,s3,targetBad]}};{linarith only[B,C,F,M,N,Q,S,U,a1,b1,b3,c,c8,d2,d6,e2,e5,e9,h,k6,n,p,p7,s3,targetBad]}};{linarith only[F,K,N,Q,S,W,a1,a3,b1,b2,b7,b9,c,d4,e1,h,h0,j,k6,p,p7,r,targetBad]}};{linarith only[B,C,F,M,Q,a1,a3,b3,c,c3,c8,d2,d4,e1,e9,h,j,n,p,q8,targetBad,w]}};{rcases j1 with j1|j1;{rcases f6 with f6|f6;{linarith only[B,C,Q,a3,b0,c,c3,c8,d2,e1,e9,f6,h,j,j1,n,p,targetBad,w,x]};{linarith only[B,C,L,M,N,Q,a2,a8,b0,b1,b3,b9,c,c5,c8,d2,d6,e1,e9,f6,h,j1,k6,n,p7,targetBad]}};{rcases f6 with f6|f6;{rcases S with S|S|S;{linarith only[S,U,j1]};{rcases a5 with a5|a5|a5|a5|a5;{linarith only[B,C,N,S,a2,a5,a7,a8,b0,b1,b3,c,c8,d2,e1,e9,j1,k6,n,p,p7,targetBad,x]};{linarith only[B,C,S,a2,a5,a7,a8,b0,b1,b3,c,c8,d2,e1,e9,h,j,j1,k6,n,p7,targetBad,x]};{linarith only[B,C,N,Q,S,U,a5,b0,b1,c,c3,c8,d0,d2,d6,e1,e9,f6,h,n,p,s3,targetBad,x]};{linarith only[a5,f6,j1]};{linarith only[Q,S,W,a2,a3,a5,a7,a8,a9,b0,b2,b7,c,c8,e1,h,h0,j,j1,k6,n,targetBad,x]}};{linarith only[B,C,N,Q,S,U,W,b0,b7,c,c5,c8,d6,e1,f6,h,h0,j,j1,k6,n,p,s3,targetBad,w]}};{linarith only[B,C,L,N,Q,U,a9,b0,b1,b8,b9,c,c3,c5,c8,d0,d2,d6,e1,e9,f6,h,k6,n,p7,targetBad]}}}};{linarith only[b3,d7,e9,n]}}};{rcases j1 with j1|j1;{rcases e1 with e1|e1;{linarith only[a0,b1,b9,e1,e2,j1]};{rcases c with c|c|c;{rcases e9 with e9|e9;{linarith only[B,C,F,M,Q,a3,a7,c,c3,c8,d2,e1,e9,h,j,j1,n,p,targetBad,w,x]};{linarith only[b3,d7,e9,n]}};{rcases e9 with e9|e9;{rcases q8 with q8|q8;{rcases f6 with f6|f6;{linarith only[F,Q,U,a1,a3,b2,b7,c,d6,d9,e1,f6,h,h0,j,j1,k6,p,q8,r,s3,targetBad,w]};{linarith only[M,N,Q,U,a1,a3,b1,b8,b9,c,c3,c5,d2,d6,e2,e9,f6,h,j1,n,p,s3,targetBad]}};{linarith only[B,C,M,a1,a3,a7,a9,b3,c,c3,c8,d2,e1,e9,h,j,j1,n,p,q8,targetBad,w,x]}};{linarith only[b3,d7,e9,n]}};{rcases e9 with e9|e9;{rcases f6 with f6|f6;{linarith only[B,C,M,Q,a3,b0,c,c3,c8,d2,e1,e9,f6,h,j,j1,n,p,targetBad,w,x]};{linarith only[B,C,L,M,N,U,a2,a8,b0,b1,b3,b9,c,c5,c8,d2,d6,e1,e9,f6,h,j1,k6,n,p,p7,targetBad]}};{linarith only[b3,d7,e9,n]}}}};{rcases E with E|E|E;{linarith only[E,U,j1]};{rcases c with c|c|c;{linarith only[A,C,E,N,Q,W,a2,a3,a8,a9,b2,b7,c,c8,d0,d4,gradeone,h,h0,j,j1,k6,n,targetBad]};{rcases e1 with e1|e1;{linarith only[E,U,a0,b1,b9,d0,e1]};{rcases f6 with f6|f6;{linarith only[B,C,Q,U,W,a1,a2,a8,b3,b7,c,c8,d6,e1,f6,gradeone,h,h0,j,j1,k6,n,s3,targetBad,w]};{linarith only[B,C,E,N,Q,U,a1,a2,a8,a9,b1,b9,c,c5,c8,d6,f6,h,j1,k6,n,p7,q,s3,targetBad]}}};{rcases f6 with f6|f6;{rcases l0 with l0|l0;{rcases e1 with e1|e1;{linarith only[E,U,a0,b1,b9,d0,e1]};{linarith only[B,C,Q,U,W,a2,a8,b0,b7,c,c8,d6,e1,f6,gradeone,h,h0,j,j1,k6,l0,n,p7,s3,targetBad,w]}};{rcases e1 with e1|e1;{linarith only[E,U,a0,b1,b9,d0,e1]};{linarith only[B,C,Q,U,W,a9,c8,d6,e1,f6,j1,l0,n,s3,w]}}};{linarith only[B,C,E,N,Q,U,a2,a8,b0,b1,b3,b9,c,c5,c8,d6,f6,h,j1,k6,n,p7,q,s3,targetBad]}}};{rcases c with c|c|c;{linarith only[B,C,N,Q,W,hx62,a9,b1,b7,b8,b9,c,c8,d4,e2,h,h0,j,j1,k6,n,p,targetBad]};{rcases e1 with e1|e1;{rcases j8 with j8|j8;{linarith only[a9,d4,e1,e2,j8]};{linarith only[B,C,Q,W,a1,a2,a8,b1,b7,b9,c,c8,d4,e1,e2,h,h0,j,j1,j8,k6,n,p7,targetBad,x]}};{linarith only[B,C,E,N,Q,U,a1,a2,a8,a9,b1,b3,c,c5,c8,d6,e1,h,j1,k6,n,p7,q,s3,targetBad]}};{linarith only[B,C,E,L,N,U,hx62,a9,b1,b9,c,c8,d0,d4,d6,e2,h,j,k6,n,p,p7,q,targetBad]}}}}}

private theorem branch62r_22 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (A:0≤ a+2*d-i+e-m+4*g₁) (B:0≤ -l-2*a+o-4*R+2*g-2*yr) (C:0≤ yr-uu∨0≤ yr-zz)
 (E:0≤ -e∨0≤ -g₁∧0≤ 2*d-o∨0≤ -1+g₁∧0≤ -1-2*d+o) (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P) (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (J:0≤ a-o+2*R-T-2*g+uu) (K:0≤ 1+yy+v-g+zz) (L:0≤ 1+4*T+π₀)
 (M:0≤ i) (N:0≤ 1-z) (Q:0≤ k+2*i-m)
 (U:0≤ -i+e) (V:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m) (W:0≤ 1-i-H)
 (hx62:0≤ d+P) (a0:0≤ a) (a1:0≤ zd)
 (a2:0≤ -yr+uu) (a3:0≤ -2*l+4*i+3*m) (a4:0≤ H)
 (a5:0≤ -b∨0≤ -a∨0≤ -2+a∨0≤ 1+k∨0≤ R) (a8:0≤ -a+o-2*R+T+2*g-uu) (a9:0≤ 2*o+4*g-m)
 (b0:0≤ g₁) (b1:0≤ -a+2*o+i+y) (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (b3:0≤ g) (b7:0≤ k-2*a-4*R+4*H-2*xr) (b8:0≤ 2*a+2*i+4*R+m)
 (b9:0≤ 1-y) (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁) (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m)
 (c2:0≤ -d∨0≤ -1+d) (c3:0≤ -yy) (c4:0≤ -xr+yr∨0≤ yr)
 (c5:0≤ 2+2*a-2*o+2*i+4*R-m-2*y+4*P) (c7:0≤ -k+2*a+4*R-4*H+2*xr) (c8:0≤ a-o-yy+R-g+zz)
 (c9:0≤ yy+v-g+zz+rB) (d0:0≤ 1-e) (d2:0≤ yy+v-g+rA)
 (d4:0≤ m) (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀) (d9:0≤ -H+e)
 (e0:0≤ 1-rB) (e1:0≤ -1-d∨0≤ d) (e2:0≤ 1+2*d-o)
 (e9:0≤ yy+g-rA) (f3:0≤ y) (f4:0≤ -2-uu+rB∨0≤ uu-rB)
 (f5:0≤ -zz∨0≤ -1+zz) (f6:0≤ -k-2*i∨0≤ -2+k+2*i) (g1:0≤ -g₁∨0≤ -1+g₁)
 (gradeone:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*v+4*yy) (gradezero:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+4*yy-R+2*v+P) (h:0≤ i-b)
 (h0:0≤ yy+v-g+xr-yr+zz+rC) (h1:0≤ rB) (h5:0≤ -a+z)
 (j:0≤ a-z) (j1:0≤ -i∨0≤ -1+i) (j8:0≤ -g∨0≤ -1+g)
 (k6:0≤ -yr-rC) (l0:0≤ k-2*a-4*R+4*H) (n:0≤ yy)
 (p:0≤ k+3*i+T) (p7:0≤ rC) (q:0≤ 1+yy+v-g)
 (q8:0≤ -1-R+g∨0≤ R-g) (r:0≤ -a+o+yy-R+g-zz) (s3:0≤ 1+4*R-e+π₀)
 (targetBad:83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v≤ -1) (u:0≤ 2*o+4*g-3*m) (w:0≤ -2*d+o)
 (x:0≤ -d+P):False:=by
 rcases d6 with d6|d6;{rcases f4 with f4|f4;{rcases c4 with c4|c4;{linarith only[a2,c4,c7,e0,f4,l0]};{linarith only[a2,c4,e0,f4]}};{rcases e1 with e1|e1;{rcases j8 with j8|j8;{linarith only[a9,d4,e1,e2,j8]};{rcases c with c|c|c;{linarith only[L,Q,W,hx62,a0,a3,b1,b2,b7,b9,c,d6,e1,e2,h,h0,j,j8,k6,l0,p7,r,targetBad]};{linarith only[Q,W,hx62,a0,a1,a3,a9,b1,b2,b7,b9,c,e1,e2,h,h0,j,j8,k6,p,p7,r,targetBad]};{linarith only[A,L,Q,W,hx62,a0,a3,b1,b2,b7,b9,c,d0,d6,e1,e2,h,h0,j,j8,k6,l0,r,targetBad,u]}}};{rcases V with V|V;{rcases c with c|c|c;{rcases C with C|C;{linarith only[B,C,J,M,Q,V,a0,c,c3,d2,d4,e1,e9,f4,gradezero,h,h1,j,n,p,targetBad,w]};{linarith only[B,C,M,Q,V,c,c3,c8,d2,d4,e1,e9,gradezero,h,j,n,p,targetBad,w]}};{rcases q8 with q8|q8;{rcases j1 with j1|j1;{linarith only[N,Q,V,a1,a8,b2,c,c3,c9,d2,d4,e1,e9,f4,gradeone,h,h5,j1,k6,n,p7,q8,r,targetBad,w]};{rcases a5 with a5|a5|a5|a5|a5;{linarith only[N,Q,U,V,a1,a5,c,c3,d2,d4,d6,e1,e9,j,j1,n,p,s3,targetBad,w,x]};{linarith only[Q,V,a1,a5,b8,c,c3,d2,d4,e1,e9,h,j,j1,n,p,targetBad,w,x]};{linarith only[N,a5,h5]};{linarith only[N,Q,V,a1,a5,b8,c,c3,d2,e1,e9,h,h5,j1,n,p,targetBad,w,x]};{linarith only[Q,V,a1,a5,c,c3,d2,d4,e1,e9,h,j,j1,n,p,targetBad,w,x]}}};{linarith only[M,Q,V,a1,b3,c,c3,d2,d4,e1,e9,h,j,n,p,q8,targetBad,w,x]}};{rcases c4 with c4|c4;{rcases a5 with a5|a5|a5|a5|a5;{rcases f6 with f6|f6;{linarith only[M,V,a0,a4,a5,b0,c,c3,c4,c7,d2,e1,e9,f6,h0,j,k6,l0,n,p,r,targetBad,x]};{linarith only[L,M,N,Q,V,a4,a5,b0,c,c4,c7,d6,e1,e2,f6,h0,h5,j,k6,l0,r,targetBad,x]}};{rcases c1 with c1|c1|c1;{rcases f6 with f6|f6;{linarith only[M,V,a0,b0,c,c1,c3,c4,c7,d2,e1,e9,f6,gradezero,h0,j,k6,l0,n,p,r,targetBad]};{linarith only[L,M,Q,V,a5,b0,c,c1,c3,c4,c7,d2,d6,e1,e9,f6,gradezero,h0,j,k6,l0,n,r,targetBad]}};{linarith only[a5,c1]};{linarith only[L,U,V,a5,b0,c,c1,c3,c4,c7,d0,d2,d4,d6,e1,e9,gradezero,h,h0,j,k6,l0,n,r,targetBad]}};{linarith only[N,a5,h5]};{rcases j1 with j1|j1;{rcases f6 with f6|f6;{linarith only[F,V,a0,b0,b2,b3,c,c4,c7,e1,e2,f6,h,h0,j,j1,k6,l0,p,r,targetBad]};{linarith only[L,M,N,Q,V,a4,b0,c,c4,c7,d6,e1,e2,f6,h,h0,h5,j,j1,k6,l0,r,targetBad,x]}};{linarith only[L,V,W,a2,a5,a8,b0,b2,c,c3,d2,d6,e1,e9,h,j,j1,k6,l0,n,p7,targetBad,u,w,x]}};{rcases C with C|C;{rcases f6 with f6|f6;{rcases j1 with j1|j1;{linarith only[B,C,J,M,a0,a5,b0,c,c3,d2,e1,e9,f4,f6,gradeone,h,h1,j,j1,n,p,targetBad,w]};{linarith only[W,a0,a5,f6,j1,l0]}};{linarith only[B,C,J,L,M,N,Q,a5,b0,c,c3,d2,d6,e1,e9,f4,f6,h,h1,h5,j,n,targetBad,w,x]}};{linarith only[B,C,a2,a4,a5,a8,b0,b3,c,c4,c7,c8,e1,h,h0,j,k6,l0,n,p,p7,targetBad,w,x]}}};{rcases c1 with c1|c1|c1;{rcases C with C|C;{rcases f6 with f6|f6;{linarith only[B,C,J,M,V,a0,b0,b3,c,c1,c9,e1,f4,f6,j,k6,p,p7,r,targetBad,x]};{linarith only[B,C,J,L,M,N,Q,V,b0,c,c1,c3,c4,d2,d6,e1,e9,f6,j,n,targetBad,w,x]}};{linarith only[C,M,Q,V,a8,b0,b2,c,c1,c8,c9,d4,e1,f4,j,k6,n,p,p7,targetBad,w,x]}};{rcases f6 with f6|f6;{rcases a5 with a5|a5|a5|a5|a5;{linarith only[V,W,a5,b0,b7,c,c1,c3,c4,d2,e1,e9,f6,gradeone,h,h0,j,k6,n,p,r,targetBad,w]};{linarith only[a5,c1]};{linarith only[N,a5,h5]};{rcases j1 with j1|j1;{linarith only[V,W,b0,b7,c,c1,c3,c4,d2,e1,e9,f6,gradeone,h,h0,j,j1,k6,n,p,r,targetBad,w]};{linarith only[a5,f6,j1]}};{linarith only[V,W,a5,b0,b7,c,c1,c3,c4,d2,e1,e9,f6,h,h0,j,k6,n,p,r,targetBad,x]}};{linarith only[L,N,Q,U,V,W,b0,c,c3,d0,d2,d6,e1,e9,f6,h,j,l0,n,targetBad,w,x]}};{linarith only[L,N,U,V,W,b0,c,c1,c3,d0,d2,d4,d6,e1,e9,h,j,l0,n,targetBad,w,x]}}}};{rcases c with c|c|c;{linarith only[M,Q,V,a0,a8,c,c3,c9,d2,d4,e1,e9,f4,gradezero,h,j,n,r,targetBad,u,w]};{rcases q8 with q8|q8;{rcases a5 with a5|a5|a5|a5|a5;{linarith only[N,Q,U,V,W,a1,a5,a8,b2,b7,c,c9,d0,e1,f4,gradeone,h0,h5,k6,p7,q8,r,targetBad,u,w]};{linarith only[Q,V,a1,a5,a8,b2,c,c3,c9,d2,d4,e1,e9,f4,h,j,k6,n,p7,q8,r,targetBad,u,w,x]};{linarith only[N,a5,h5]};{linarith only[N,Q,V,a1,a5,a8,b2,c,c3,c9,d2,e1,e9,f4,gradeone,h,h5,k6,n,p7,q8,r,targetBad,u,w]};{linarith only[N,Q,U,V,a1,a5,a8,b2,c,c3,c9,d0,d2,e1,e9,f4,gradeone,h,h5,k6,n,p7,q8,r,targetBad,u,w]}};{linarith only[M,Q,V,a0,a1,a8,a9,b3,c,c3,c9,d2,d4,e1,e9,f4,h,j,n,q8,r,targetBad,w,x]}};{rcases c1 with c1|c1|c1;{rcases f6 with f6|f6;{linarith only[M,Q,V,a0,a8,b0,c,c1,c3,c9,d2,e1,e9,f4,f6,j,n,p,r,targetBad,u,w,x]};{linarith only[A,L,M,N,Q,V,b0,c,c1,d0,d6,d9,f6,h5,l0,n,q,targetBad,u,w,x]}};{rcases j1 with j1|j1;{rcases f6 with f6|f6;{linarith only[Q,V,a8,b0,b1,b2,b3,c,c1,c5,c9,e1,f4,f6,h,j,j1,k6,p,p7,r,targetBad,u]};{linarith only[L,M,N,Q,V,W,b0,c,c3,d2,d6,e1,e9,f6,h,j,j1,l0,n,targetBad,u,w,x]}};{rcases a5 with a5|a5|a5|a5|a5;{linarith only[L,N,Q,V,W,a5,b0,c,c3,d2,d6,e1,e9,h5,j,j1,l0,n,p,targetBad,u,w,x]};{linarith only[a5,c1]};{linarith only[N,a5,h5]};{rcases f6 with f6|f6;{linarith only[a5,f6,j1]};{linarith only[L,N,Q,V,W,b0,b2,b7,c,d6,e2,f6,gradeone,h,h0,j,j1,k6,l0,r,targetBad,u]}};{linarith only[L,Q,V,W,a5,b0,b2,b7,c,c1,d6,e2,gradeone,h,h0,j,j1,k6,l0,r,targetBad,u]}}};{linarith only[L,N,U,V,W,a2,a8,a9,b0,b2,c,c1,c3,d0,d2,d6,e1,e9,h,h5,j,l0,n,targetBad,w,x]}}}}}};{rcases C with C|C;{rcases f4 with f4|f4;{rcases c4 with c4|c4;{linarith only[a2,c4,c7,e0,f4,l0]};{linarith only[a2,c4,e0,f4]}};{rcases g1 with g1|g1;{rcases e1 with e1|e1;{linarith only[A,b1,b9,d0,d4,e1,e2,g1]};{rcases c with c|c|c;{linarith only[B,C,J,M,Q,a0,a9,c,c3,d2,d4,e1,e9,f4,h,h1,j,n,p,targetBad,w,x]};{rcases q8 with q8|q8;{rcases I with I|I|I;{linarith only[B,C,I,J,L,N,U,a1,b1,c,c5,c9,d0,d6,e1,f4,h5,k6,p,p7,q8,r,targetBad,u,w]};{linarith only[B,C,I,J,L,N,U,W,a1,c,c9,d6,e1,f4,h,h5,k6,l0,p7,q8,r,s3,targetBad,w,x]};{linarith only[B,C,I,J,L,M,N,U,a1,a9,b3,c,c5,c9,d6,e1,f3,f4,h,j,k6,p7,r,s3,targetBad]}};{linarith only[B,C,J,M,Q,a0,a1,b3,c,c9,d4,e1,f4,h,j,k6,p,p7,q8,r,targetBad,x]}};{rcases E with E|E|E;{rcases j8 with j8|j8;{rcases f6 with f6|f6;{linarith only[B,C,E,J,U,a0,a9,b0,c,c3,d2,d4,e1,e9,f4,f6,h,h1,j,j8,n,p,targetBad,x]};{linarith only[B,C,E,J,L,Q,U,a0,b0,c,c3,d2,d6,e2,e9,f4,f6,h,h1,j,j8,n,targetBad,u,x]}};{rcases c2 with c2|c2;{linarith only[A,B,C,E,J,L,M,N,c,c2,c9,d6,d9,f4,g1,h,h5,j8,k6,l0,p7,r,targetBad,w,x]};{rcases V with V|V;{linarith only[C,E,U,V,a0,a2,a8,b0,b2,c,c2,f4,h,h1,j,j8,n,p,q,targetBad,w,x]};{linarith only[A,B,C,E,U,V,a2,a8,b0,b2,c,c2,f4,h,h1,j,j8,k6,n,p,p7,q,targetBad,u,w,x]}}}};{rcases q8 with q8|q8;{rcases I with I|I|I;{rcases c2 with c2|c2;{rcases j8 with j8|j8;{linarith only[E,U,a9,c2,d0,d6,j8,q8,s3]};{rcases f5 with f5|f5;{linarith only[B,C,I,M,N,a8,b0,c,c8,c9,e1,f4,f5,h1,h5,j8,n,p,targetBad,w,x]};{linarith only[A,C,E,J,L,c2,c3,d0,d6,f5,g1,k6,p7,r]}}};{rcases V with V|V;{linarith only[C,I,M,V,a0,a2,a8,b0,b2,b3,c,c2,f4,h1,j,n,p,q,targetBad,w,x]};{linarith only[A,B,C,I,M,V,a0,a2,a8,b0,b2,c,c2,d0,f4,h1,j,k6,n,p,p7,q,targetBad,u,w,x]}}};{linarith only[B,C,I,J,L,N,U,W,b0,c,c9,d6,e1,f4,h,h5,k6,l0,p7,q8,r,s3,targetBad,w,x]};{linarith only[A,B,C,E,I,J,L,U,a0,b0,c,c9,d0,d6,f4,h,j,k6,n,p7,q,r,targetBad,u,x]}};{linarith only[B,C,E,M,a0,a2,a8,a9,b0,b3,c,c3,d2,d4,e9,f4,h,h1,j,n,p,q8,targetBad,x]}};{linarith only[E,g1]}}}};{rcases c with c|c|c;{rcases e1 with e1|e1;{linarith only[B,C,J,Q,a0,a9,b1,b9,c,c9,d4,e1,e2,f4,h,j,k6,p,p7,r,targetBad,x]};{linarith only[B,C,J,M,Q,a0,a9,b3,c,c9,d4,e1,f4,h,j,k6,p,p7,r,targetBad,x]}};{rcases E with E|E|E;{rcases q8 with q8|q8;{linarith only[B,C,E,F,J,L,N,U,a1,b1,b9,c,c9,d6,e2,f4,h,h5,k6,p,p7,q8,r,targetBad,u]};{rcases e1 with e1|e1;{linarith only[E,U,a0,b1,b9,e1,e2]};{linarith only[B,C,J,M,Q,a1,a9,b3,c,c3,d2,d4,e1,e9,h,j,n,p,q8,targetBad,x]}}};{linarith only[E,g1]};{rcases e1 with e1|e1;{rcases j8 with j8|j8;{linarith only[a9,d4,e1,e2,j8]};{linarith only[B,C,J,L,Q,U,hx62,a0,a1,a9,b1,b9,c,c9,d0,d6,e2,f4,h,j,j8,k6,p7,r,targetBad]}};{linarith only[B,C,E,J,L,M,N,Q,U,hx62,a1,a9,b3,c,c9,d6,e1,f4,h,h5,k6,p7,r,targetBad]}}};{linarith only[A,B,C,J,L,U,hx62,a0,c,c9,d0,d6,e2,f4,g1,h,j,k6,n,p,p7,q,r,targetBad,u]}}}};{rcases j8 with j8|j8;{rcases q8 with q8|q8;{linarith only[C,N,U,c8,d0,d6,h5,j8,k6,n,p7,q8,s3,u]};{rcases e1 with e1|e1;{linarith only[a9,d4,e1,e2,j8]};{rcases c with c|c|c;{linarith only[B,C,M,Q,a2,a8,c,c3,c8,d2,d4,e1,e9,gradezero,h,j,j8,n,q8,targetBad,u]};{linarith only[B,C,M,Q,a1,a2,a8,b3,c,c3,c8,d2,d4,e1,e9,gradezero,h,j,j8,n,q8,targetBad,u]};{linarith only[B,C,M,Q,a2,a8,b0,c,c8,d2,d4,e1,e9,gradezero,h,j,j8,n,q8,targetBad,u]}}}};{rcases c with c|c|c;{rcases e1 with e1|e1;{linarith only[B,C,L,Q,U,W,hx62,a0,b1,b7,b9,c,c8,d4,d6,e1,e2,h,h0,j,j8,k6,n,s3,targetBad]};{linarith only[B,C,M,N,Q,b7,c,c5,c8,d0,d4,d6,d9,e1,f3,h,h0,j,j8,k6,n,p,s3,targetBad,w]}};{linarith only[B,C,N,Q,W,hx62,a1,b1,b7,b9,c,c8,d4,d6,d9,e2,h,h0,j,j8,k6,n,p,p7,s3,targetBad]};{rcases f4 with f4|f4;{linarith only[B,C,K,M,N,W,hx62,a2,a8,b0,b1,b9,c,c8,e0,e2,f4,h,h5,j8,l0,n,targetBad]};{rcases e1 with e1|e1;{linarith only[A,B,C,L,U,W,hx62,a0,a9,b1,b9,c,c8,d6,e1,e2,h,j,j8,k6,l0,n,p7,q,targetBad]};{linarith only[B,C,M,N,Q,hx62,a8,b0,c,c8,c9,d4,e1,f4,h,h5,j8,k6,n,p,p7,targetBad,w]}}}}}}

private theorem branch62r_23 {k l s a d o z i b yy R H T v g e m xr yr uu zz y g₁ P rA rB rC:ℤ}
 (A:0≤ a+2*d-i+e-m+4*g₁) (B:0≤ -l-2*a+o-4*R+2*g-2*yr) (C:0≤ yr-uu∨0≤ yr-zz)
 (E:0≤ -g₁∧0≤ 2*d-o) (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m) (J:0≤ a-o+2*R-T-2*g+uu)
 (K:0≤ 1+yy+v-g+zz) (M:0≤ i) (N:0≤ 1-z)
 (Q:0≤ k+2*i-m) (U:0≤ -i+e) (V:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (W:0≤ 1-i-H) (a0:0≤ a) (a2:0≤ -yr+uu)
 (a3:0≤ -2*l+4*i+3*m) (a4:0≤ H) (a5:0≤ -b∨0≤ -a∨0≤ -2+a∨0≤ 1+k∨0≤ R)
 (a8:0≤ -a+o-2*R+T+2*g-uu) (a9:0≤ 2*o+4*g-m) (b0:0≤ g₁)
 (b1:0≤ -a+2*o+i+y) (b2:0≤ l+2*a-o+4*R-2*g+2*yr) (b3:0≤ g)
 (b7:0≤ k-2*a-4*R+4*H-2*xr) (b8:0≤ 2*a+2*i+4*R+m) (c:0≤ -s-T-g₁)
 (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m) (c2:0≤ -d∨0≤ -1+d) (c3:0≤ -yy)
 (c4:0≤ -xr+yr) (c5:0≤ 2+2*a-2*o+2*i+4*R-m-2*y+4*P) (c7:0≤ -k+2*a+4*R-4*H+2*xr)
 (c8:0≤ a-o-yy+R-g+zz) (c9:0≤ yy+v-g+zz+rB) (d0:0≤ 1-e)
 (d1:0≤ z) (d2:0≤ yy+v-g+rA) (d4:0≤ m)
 (d7:0≤ 1-rA) (e0:0≤ 1-rB) (e1:0≤ d)
 (e5:0≤ -m∨0≤ -1+m) (e6:0≤ -k+3*yy+g+rA∨0≤ -2+k-3*yy-g-rA) (e9:0≤ yy+g-rA)
 (f3:0≤ y) (f4:0≤ -2-uu+rB∨0≤ uu-rB) (f5:0≤ -zz∨0≤ -1+zz)
 (f6:0≤ -k-2*i∨0≤ -2+k+2*i) (gradeone:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*v+4*yy) (gradezero:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+4*yy-R+2*v+P)
 (h:0≤ i-b) (h0:0≤ yy+v-g+xr-yr+zz+rC) (h1:0≤ rB)
 (h3:0≤ -4-k+2*o+2*R∨0≤ k-2*o-2*R) (h5:0≤ -a+z) (j:0≤ a-z)
 (j1:0≤ -i∨0≤ -1+i) (j8:0≤ -g∨0≤ -1+g) (k6:0≤ -yr-rC)
 (l0:0≤ k+l-o+4*H-2*g) (m4:0≤ -a-o-T-4*g₁-rB) (m6:0≤ -4-k+2*z+2*rB∨0≤ k-2*z-2*rB)
 (n:0≤ yy) (n8:0≤ -a-z∨0≤ -2+a+z) (n9:0≤ -H∨0≤ -1+H)
 (p:0≤ k+3*i+T) (p7:0≤ rC) (q:0≤ 1+yy+v-g)
 (r:0≤ -a+o+yy-R+g-zz) (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁) (targetBad:83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v≤ -1)
 (u:0≤ 2*o+4*g-3*m) (w:0≤ -2*d+o) (x:0≤ -d+P):False:=by
 rcases a5 with a5|a5|a5|a5|a5;{rcases C with C|C;{rcases r7 with r7|r7;{rcases j8 with j8|j8;{linarith only[B,E,M,a0,a2,a4,a5,a8,a9,b0,c,c3,c4,c7,c9,d2,d4,e9,j,j8,m4,n,p,r,targetBad,x]};{rcases f6 with f6|f6;{linarith only[B,C,J,K,M,a0,a5,b0,c,e1,f6,gradezero,j,j8,n,p,q,r,targetBad,w]};{rcases n9 with n9|n9;{rcases V with V|V;{linarith only[B,M,V,a0,a2,a5,a8,b0,b2,b3,b7,c,c3,c7,c9,d2,e1,e9,gradezero,j,l0,m4,n,n9,r,targetBad,w]};{rcases c2 with c2|c2;{rcases m6 with m6|m6;{linarith only[A,B,E,M,N,V,a0,a2,a4,a5,a8,b0,b2,b3,b7,c,c2,c3,c4,c7,c9,d0,d2,e0,e1,e9,f6,gradezero,h5,j,l0,m4,m6,n,n9,r,targetBad,w]};{rcases f5 with f5|f5;{rcases f4 with f4|f4;{linarith only[A,E,M,V,a2,a4,a5,a8,b2,c,c2,c4,c7,c9,d0,f4,f6,gradezero,h5,m6,p,r,targetBad]};{linarith only[B,C,M,N,a0,a2,a4,a5,a8,b0,b2,b3,b7,c,c3,c4,c7,c8,c9,d2,e1,e9,f4,f5,f6,gradezero,h1,h5,j,l0,m4,n,n9,r,targetBad,w]}};{linarith only[A,B,E,M,V,a0,a2,a4,a5,a8,b0,b1,b2,b3,b7,c,c2,c3,c4,c5,c7,c9,d0,d2,e1,e9,f5,gradezero,h5,j,k6,l0,m4,m6,n,n9,p7,r,targetBad,u,w]}}};{rcases j1 with j1|j1;{rcases e6 with e6|e6;{linarith only[B,Q,V,a2,a8,b0,b2,b7,c2,c3,c7,d7,e6,j1,l0,n9,r7,w]};{linarith only[A,K,M,N,Q,V,a2,a4,a5,a8,b0,b2,c,c4,c7,d0,d2,e6,gradezero,j,n,r,r7,targetBad]}};{rcases n8 with n8|n8;{linarith only[A,E,K,Q,V,a2,a4,a5,a8,b2,c,c4,c7,d0,d1,j,j1,j8,n,n8,q,r,targetBad,w,x]};{linarith only[A,B,C,E,J,K,V,a4,a5,b0,c,c2,c4,c7,d0,j,j1,n,n8,p,q,r,targetBad,x]}}}}};{rcases V with V|V;{linarith only[B,E,K,M,V,a0,a2,a5,a8,b0,c,c4,c7,e1,gradezero,j,n,n9,p,q,r,targetBad]};{linarith only[A,B,E,K,M,N,V,W,a0,a2,a5,a8,b0,c,c4,c7,d0,e1,gradezero,h5,j,n,n9,p,q,r,r7,targetBad,w]}}}}};{linarith only[B,C,E,J,K,M,a0,a4,a5,b0,c,c4,c7,j,n,p,q,r,r7,targetBad,x]}};{linarith only[B,C,M,a4,a5,b0,b3,c,c4,c7,c8,e1,h0,j,k6,n,p,targetBad,w,x]}};{rcases c1 with c1|c1|c1;{rcases f6 with f6|f6;{linarith only[M,Q,a0,a3,b0,c,c1,c3,c9,d2,e1,e9,f6,gradezero,j,m4,n,p,r,targetBad,w]};{rcases V with V|V;{rcases n9 with n9|n9;{linarith only[B,E,K,M,V,a0,a2,a8,a9,b0,b2,b7,b8,c,c1,c5,c7,e1,f3,f6,j,l0,n9,r,targetBad]};{linarith only[B,E,K,M,V,a0,a2,a8,b0,c,c1,c4,c7,e1,gradezero,j,n,n9,p,q,r,targetBad]}};{rcases c2 with c2|c2;{linarith only[A,E,K,M,V,a2,a4,a5,a8,b2,c,c1,c2,c4,c7,d0,f6,gradezero,j,n,q,r,targetBad]};{rcases r7 with r7|r7;{rcases j1 with j1|j1;{linarith only[A,Q,V,a2,a5,a8,b2,c2,d0,j1,r7,w]};{linarith only[A,B,V,a2,a4,a5,a8,b0,c,c1,c2,c3,c4,c7,c9,d0,d2,e9,j,j1,m4,n,p,r,targetBad,w,x]}};{linarith only[B,E,K,M,Q,V,a0,a4,b0,c,c1,c4,c7,j,n,p,q,r,r7,targetBad,x]}}}}};{linarith only[a5,c1]};{rcases V with V|V;{rcases n9 with n9|n9;{linarith only[B,K,V,W,a0,a2,a8,b0,b2,b7,c,c1,c3,c7,d2,d4,e1,e9,gradeone,h,j,l0,n,n9,r,targetBad]};{linarith only[B,E,K,M,V,W,a0,a2,a8,b0,c,c4,c7,e1,gradezero,h,j,n,n9,p,q,r,targetBad]}};{linarith only[A,K,U,V,a2,a4,a5,a8,b0,b2,c,c1,c3,c4,c7,d0,d2,e9,gradeone,h,j,n,r,targetBad]}}};{linarith only[N,a5,h5]};{rcases j8 with j8|j8;{rcases I with I|I|I;{linarith only[B,E,I,M,Q,a0,a2,a4,a8,b0,c,c3,c4,c7,c9,d2,d4,e9,j,j8,m4,n,p,r,targetBad,x]};{rcases j1 with j1|j1;{linarith only[B,E,M,Q,a0,a2,a4,a8,b0,c,c3,c4,c7,c9,d2,d4,e9,h,j,j1,j8,m4,n,p,r,targetBad,x]};{linarith only[B,E,I,K,W,a0,a2,a3,a5,a8,b0,b2,b7,c,c3,c7,d2,e9,h,j,j1,j8,l0,n,r,targetBad,x]}};{rcases V with V|V;{linarith only[B,E,I,V,W,a0,a2,a3,a8,b0,b2,b7,c,c3,c7,c9,d2,e9,h,j,j8,l0,m4,n,p,r,targetBad,x]};{linarith only[E,I,U,V,a0,a2,a3,a4,a8,b0,b2,c,c3,c4,c7,c9,d0,d2,e9,h,j,j8,m4,n,r,targetBad,x]}}};{rcases C with C|C;{rcases m6 with m6|m6;{rcases n8 with n8|n8;{linarith only[B,C,J,U,W,b7,c7,d0,d1,e0,e1,j,j8,l0,m6,n8,p,w]};{rcases V with V|V;{rcases j1 with j1|j1;{linarith only[N,b0,e0,e1,j,j1,m4,m6,p,w]};{linarith only[B,K,V,W,a2,a8,b0,b2,b7,c,c7,e1,h,j,j1,j8,l0,n,n8,q,r,targetBad,w,x]}};{rcases j1 with j1|j1;{linarith only[N,Q,V,a2,a8,b0,b2,e0,e1,j,j1,m4,m6,w]};{rcases c2 with c2|c2;{linarith only[A,B,E,K,N,V,W,a2,a8,b2,b7,c,c2,c7,d0,gradeone,h,h5,j1,j8,l0,n,q,r,targetBad,w]};{linarith only[B,C,J,N,U,W,b7,c2,c7,d0,e0,j8,l0,m6,p,w]}}}}};{rcases I with I|I|I;{rcases f6 with f6|f6;{linarith only[B,C,I,J,K,M,a0,b0,c,e1,f6,gradezero,j,j8,n,p,q,r,targetBad,w]};{rcases n9 with n9|n9;{rcases V with V|V;{linarith only[B,E,I,K,M,V,a0,a2,a8,b0,b2,b7,c,c7,e1,f6,gradezero,j,l0,n,n9,q,r,targetBad]};{rcases c2 with c2|c2;{rcases f4 with f4|f4;{linarith only[A,E,I,M,V,a2,a4,a8,b2,c,c2,c4,c7,c9,d0,f4,f6,gradezero,h5,m6,p,r,targetBad]};{rcases f5 with f5|f5;{linarith only[A,B,C,E,I,M,N,V,a2,a4,a8,b2,b7,c,c2,c4,c7,c8,c9,d0,e1,f4,f5,f6,gradezero,h1,h5,j,k6,l0,m6,n,n9,p7,r,targetBad,w]};{linarith only[A,B,E,I,M,V,a2,a4,a8,b2,b7,c,c2,c3,c4,c7,c9,d0,f5,f6,gradezero,j,k6,l0,m6,n9,p7,r,targetBad,u]}}};{rcases r7 with r7|r7;{rcases j1 with j1|j1;{rcases e6 with e6|e6;{linarith only[B,Q,V,b2,b7,c2,c3,c7,d7,e6,j1,j8,l0,n9,w]};{linarith only[A,I,K,M,N,Q,V,a2,a4,a8,b0,b2,c,c4,c7,d0,d2,e6,j,n,r,r7,targetBad,x]}};{linarith only[A,E,I,Q,V,a0,a2,a4,a8,b0,b2,c,c4,c7,c9,d0,d4,j,j1,m6,n,q,r,targetBad,x]}};{linarith only[B,C,E,I,J,K,M,a0,a4,b0,c,c4,c7,j,n,p,q,r,r7,targetBad,x]}}}};{rcases V with V|V;{linarith only[B,E,I,K,M,V,a0,a2,a8,b0,c,c4,c7,e1,gradezero,j,n,n9,p,q,r,targetBad]};{linarith only[A,B,C,E,I,J,K,M,V,a0,b0,c,c4,c7,d0,e1,gradezero,j,n,n9,p,q,r,targetBad]}}}};{rcases n9 with n9|n9;{linarith only[B,I,K,W,a0,a2,a3,a8,b0,b2,b7,c,c7,c9,e1,gradeone,gradezero,h,j,j8,l0,m6,n,n9,q,r,targetBad,w]};{linarith only[B,E,I,K,W,a0,a2,a3,a8,b0,c,c4,c7,e1,gradeone,h,j,n,n9,p,q,r,targetBad]}};{rcases V with V|V;{rcases n9 with n9|n9;{linarith only[B,V,W,a0,a2,a8,b0,b2,b7,c,c7,c9,e1,gradeone,gradezero,h,j,j8,l0,m6,n,n9,q,r,targetBad,w]};{linarith only[B,E,K,V,W,a0,a2,a8,b0,c,c4,c7,e1,gradeone,h,j,n,n9,p,q,r,targetBad]}};{linarith only[A,E,I,U,V,a0,a2,a4,a8,b0,b2,c,c4,c7,c9,d0,e1,gradezero,h,j,m6,n,q,r,targetBad]}}}};{linarith only[B,C,M,N,a2,a8,b0,c,c4,c8,e1,h,h0,h5,j8,k6,n,p,p7,targetBad,w,x]}}};{rcases f4 with f4|f4;{rcases V with V|V;{rcases h3 with h3|h3;{rcases c1 with c1|c1|c1;{rcases n9 with n9|n9;{linarith only[B,E,K,V,W,a0,a2,a8,a9,b0,b2,b3,b7,c,c1,c7,d4,gradeone,h3,j,l0,n9,r,targetBad]};{linarith only[B,E,K,M,V,a0,a2,a8,b0,c,c1,c4,c7,e1,gradezero,j,n,n9,p,q,r,targetBad]}};{rcases j1 with j1|j1;{linarith only[E,V,a2,a8,b0,b2,c,c1,c9,e1,gradeone,h,h3,j,j1,m4,n,p,q,r,targetBad]};{linarith only[B,V,W,a2,a8,b0,b2,b3,b7,c,c1,c7,c9,e1,gradeone,h,h3,j,j1,l0,m4,r,targetBad,w]}};{rcases n9 with n9|n9;{linarith only[B,E,K,U,V,a0,a2,a8,b0,b2,b7,c,c1,c7,d0,d4,gradeone,h,h3,j,l0,n,n9,q,r,targetBad]};{linarith only[B,E,K,M,V,W,a0,a2,a8,b0,c,c4,c7,e1,gradezero,h,j,n,n9,p,q,r,targetBad]}}};{rcases n9 with n9|n9;{linarith only[B,U,V,a2,a8,b0,b2,b7,c,c7,d0,e1,f4,h,h3,j,l0,m4,n,n9,q,targetBad,w,x]};{linarith only[B,E,K,M,V,W,a0,a2,a8,b0,c,c4,c7,e1,gradezero,h,j,n,n9,p,q,r,targetBad]}}};{rcases j1 with j1|j1;{rcases m6 with m6|m6;{linarith only[E,K,N,Q,V,a2,a4,a5,a8,b0,b2,c,c4,c7,e0,e1,h,j,j1,m6,r,targetBad,x]};{rcases n9 with n9|n9;{rcases r7 with r7|r7;{rcases e6 with e6|e6;{rcases c2 with c2|c2;{rcases f6 with f6|f6;{linarith only[E,M,Q,V,a0,a2,a4,a8,b0,b2,c,c4,c7,c9,e1,f4,f6,h,h5,j1,m6,r,targetBad,x]};{linarith only[A,E,M,N,V,a2,a4,a8,b2,c,c2,c4,c7,c9,d0,f4,f6,gradezero,h,h5,j1,m6,r,targetBad]}};{linarith only[B,Q,V,b2,b3,b7,c2,c3,c7,d7,e6,e9,j1,l0,n,n9,w]}};{linarith only[A,M,N,Q,V,a2,a4,a8,b0,b2,c,c4,c7,c9,d0,d2,e6,gradezero,h,j,j1,m4,n,r,r7,targetBad,w]}};{linarith only[A,E,Q,V,a0,a2,a4,a8,b0,b2,c,c4,c7,c9,d0,h,j,j1,m4,n,q,r,r7,targetBad,x]}};{linarith only[A,E,K,M,N,Q,V,a0,a2,a8,b0,b2,c,c4,c7,c9,d0,e1,f4,gradezero,h,h5,j,j1,m6,n,n9,q,r,targetBad,x]}}};{rcases h3 with h3|h3;{rcases I with I|I|I;{rcases e5 with e5|e5;{linarith only[A,I,Q,V,a2,a4,a8,b0,b2,c,c3,c4,c7,c9,d0,d2,e5,e9,h3,j,j1,m4,n,r,targetBad,w,x]};{rcases n8 with n8|n8;{linarith only[A,I,K,Q,V,a2,a4,a8,b0,b2,c,c3,c4,c7,d0,d1,d2,e5,e9,j,j1,n,n8,r,targetBad,w,x]};{rcases c2 with c2|c2;{linarith only[A,E,I,K,Q,V,a2,a4,a8,b0,b2,c,c2,c4,c7,d0,h3,j,j1,n8,r,targetBad,x]};{linarith only[A,E,I,K,Q,V,a2,a4,a8,b0,b2,c,c2,c4,c7,d0,j,j1,n,n8,q,r,targetBad,x]}}}};{rcases c1 with c1|c1|c1;{linarith only[A,I,Q,V,a2,a4,a8,b0,b2,c,c1,c3,c4,c7,c9,d0,d2,e9,h3,j,j1,m4,n,r,targetBad,w,x]};{linarith only[B,E,I,V,W,a2,a8,a9,b0,b2,b7,c,c1,c7,c9,e1,gradeone,h,h3,j,j1,l0,m4,r,targetBad]};{linarith only[E,I,U,V,a0,a2,a4,a8,b0,b2,c,c1,c4,c7,c9,d0,e1,gradeone,h,h3,j,m4,r,targetBad]}};{linarith only[A,E,I,U,V,a0,a2,a4,a8,b0,b2,c,c4,c7,c9,d0,e0,f4,gradeone,h,j,m4,n,q,r,targetBad]}};{linarith only[A,E,N,V,a2,a4,a5,a8,b2,c,c4,c7,d0,e1,gradeone,h,h3,h5,j1,n,q,targetBad,w]}}}};{rcases C with C|C;{rcases V with V|V;{rcases n9 with n9|n9;{linarith only[B,C,E,V,a0,a2,a5,a8,b0,b2,b7,c,c7,c9,e1,f4,h,h1,j,l0,n9,p,r,targetBad,x]};{linarith only[B,C,V,W,a0,a2,a8,b0,c,c4,c7,e1,f4,h,h1,j,n,n9,p,q,targetBad,w,x]}};{rcases f5 with f5|f5;{linarith only[C,M,Q,V,a2,a5,a8,b0,b2,c,c8,c9,d2,e1,e9,f4,f5,h,h1,j,n,targetBad,w,x]};{rcases c2 with c2|c2;{linarith only[A,B,E,V,b2,c2,c3,c4,c7,d0,f5,k6,l0,p7,r]};{rcases I with I|I|I;{linarith only[A,C,I,M,Q,V,a0,a2,a4,a8,b0,b2,c,c2,c4,c7,d0,f4,h1,j,n,q,targetBad,w,x]};{linarith only[C,I,Q,U,V,a0,a2,a8,b0,b2,b3,c,c2,d0,f4,h,h1,j,n,q,targetBad,w,x]};{linarith only[A,C,I,U,V,a0,a2,a4,a8,b0,b2,c,c2,c4,c7,d0,f4,h,h1,j,n,q,targetBad,w,x]}}}}};{linarith only[B,C,M,a5,a8,b0,c,c8,c9,d2,e1,e9,f4,h,j,k6,n,p,p7,targetBad,w,x]}}}

private theorem branch62r_24 {k l s a d o z i b yy R H T v g e m xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (A:0≤ a+2*d-i+e-m+4*g₁) (B:0≤ -l-2*a+o-4*R+2*g-2*yr) (C:0≤ yr-uu∨0≤ yr-zz)
 (E:0≤ -g₁∧0≤ 2*d-o) (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m) (J:0≤ a-o+2*R-T-2*g+uu)
 (K:0≤ 1+yy+v-g+zz) (M:0≤ i) (N:0≤ 1-z)
 (Q:0≤ k+2*i-m) (U:0≤ -i+e) (V:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (W:0≤ 1-i-H) (a0:0≤ a) (a1:0≤ zd)
 (a2:0≤ -yr+uu) (a3:0≤ -2*l+4*i+3*m) (a4:0≤ H)
 (a5:0≤ -b∨0≤ -a∨0≤ -2+a∨0≤ 1+k∨0≤ R) (a8:0≤ -a+o-2*R+T+2*g-uu) (a9:0≤ 2*o+4*g-m)
 (b0:0≤ g₁) (b1:0≤ -a+2*o+i+y) (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (b3:0≤ g) (b7:0≤ k-2*a-4*R+4*H-2*xr) (b8:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁) (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m) (c2:0≤ -d∨0≤ -1+d)
 (c3:0≤ -yy) (c4:0≤ -xr+yr) (c5:0≤ 2+2*a-2*o+2*i+4*R-m-2*y+4*P)
 (c7:0≤ -k+2*a+4*R-4*H+2*xr) (c8:0≤ a-o-yy+R-g+zz) (c9:0≤ yy+v-g+zz+rB)
 (d0:0≤ 1-e) (d1:0≤ z) (d2:0≤ yy+v-g+rA)
 (d4:0≤ m) (d7:0≤ 1-rA) (e0:0≤ 1-rB)
 (e1:0≤ d) (e5:0≤ -m∨0≤ -1+m) (e6:0≤ -k+3*yy+g+rA∨0≤ -2+k-3*yy-g-rA)
 (e9:0≤ yy+g-rA) (f3:0≤ y) (f4:0≤ -2-uu+rB∨0≤ uu-rB)
 (f5:0≤ -zz∨0≤ -1+zz) (f6:0≤ -k-2*i∨0≤ -2+k+2*i) (gradeone:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*v+4*yy)
 (gradezero:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+4*yy-R+2*v+P) (h:0≤ i-b) (h0:0≤ yy+v-g+xr-yr+zz+rC)
 (h1:0≤ rB) (h3:0≤ -4-k+2*o+2*R∨0≤ k-2*o-2*R) (h5:0≤ -a+z)
 (j:0≤ a-z) (j1:0≤ -i∨0≤ -1+i) (j8:0≤ -g∨0≤ -1+g)
 (k6:0≤ -yr-rC) (l0:0≤ k+l-o+4*H-2*g) (m4:0≤ -a-o-T-4*g₁-rB)
 (m6:0≤ -4-k+2*z+2*rB∨0≤ k-2*z-2*rB) (n:0≤ yy) (n8:0≤ -a-z∨0≤ -2+a+z)
 (n9:0≤ -H∨0≤ -1+H) (p:0≤ k+3*i+T) (p7:0≤ rC)
 (q:0≤ 1+yy+v-g) (r:0≤ -a+o+yy-R+g-zz) (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁)
 (targetBad:83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v≤ -1) (u:0≤ 2*o+4*g-3*m) (w:0≤ -2*d+o)
 (x:0≤ -d+P):False:=by
 rcases c with c|c|c;{linarith only[M,Q,a0,a3,b0,c,c3,c9,d2,d4,e1,e9,gradeone,h,j,m4,n,p,r,targetBad,w]};{rcases n8 with n8|n8;{linarith only[M,Q,a1,a3,b8,c,c3,d1,d2,d4,e1,e9,h,j,n,n8,p,targetBad,w,x]};{rcases a5 with a5|a5|a5|a5|a5;{linarith only[Q,U,a1,a3,a4,a5,b0,c,c4,c7,d0,e1,h0,h1,j,k6,m4,n8,p,p7,r,targetBad,w,x]};{linarith only[a5,j,n8]};{linarith only[N,a5,h5]};{linarith only[Q,a1,a3,a4,a5,b0,c,c4,c7,e1,gradeone,h,h0,h1,j,k6,m4,n8,p,p7,r,targetBad,w]};{linarith only[Q,a1,a3,a4,a5,b0,c,c3,c4,c7,d2,d4,e1,e9,gradeone,h,h0,h1,j,k6,m4,n,n8,p,r,targetBad,w]}}};{exact branch62r_23 A B C E I J K M N Q U V W a0 a2 a3 a4 a5 a8 a9 b0 b1 b2 b3 b7 b8 c c1 c2 c3 c4 c5 c7 c8 c9 d0 d1 d2 d4 d7 e0 e1 e5 e6 e9 f3 f4 f5 f6 gradeone gradezero h h0 h1 h3 h5 j j1 j8 k6 l0 m4 m6 n n8 n9 p p7 q r r7 targetBad u w x}

private theorem branch62r_25 {k l s a d o z i b yy R H T v g e m xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (A:0≤ a+2*d-i+e-m+4*g₁) (B:0≤ -l-2*a+o-4*R+2*g-2*yr) (C:0≤ yr-uu∨0≤ yr-zz)
 (E:0≤ -g₁∧0≤ 2*d-o) (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m) (J:0≤ a-o+2*R-T-2*g+uu)
 (K:0≤ 1+yy+v-g+zz) (M:0≤ i) (N:0≤ 1-z)
 (Q:0≤ k+2*i-m) (U:0≤ -i+e) (V:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (W:0≤ 1-i-H) (a0:0≤ a) (a1:0≤ zd)
 (a2:0≤ -yr+uu) (a3:0≤ -2*l+4*i+3*m) (a4:0≤ H)
 (a5:0≤ -b∨0≤ -a∨0≤ -2+a∨0≤ 1+k∨0≤ R) (a8:0≤ -a+o-2*R+T+2*g-uu) (a9:0≤ 2*o+4*g-m)
 (b0:0≤ g₁) (b1:0≤ -a+2*o+i+y) (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (b3:0≤ g) (b7:0≤ k-2*a-4*R+4*H-2*xr) (b8:0≤ 2*a+2*i+4*R+m)
 (b9:0≤ 1-y) (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁) (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m)
 (c2:0≤ -d∨0≤ -1+d) (c3:0≤ -yy) (c4:0≤ -xr+yr)
 (c5:0≤ 2+2*a-2*o+2*i+4*R-m-2*y+4*P) (c7:0≤ -k+2*a+4*R-4*H+2*xr) (c8:0≤ a-o-yy+R-g+zz)
 (c9:0≤ yy+v-g+zz+rB) (d0:0≤ 1-e) (d1:0≤ z)
 (d2:0≤ yy+v-g+rA) (d4:0≤ m) (d7:0≤ 1-rA)
 (e0:0≤ 1-rB) (e1:0≤ -1-d∨0≤ d) (e5:0≤ -m∨0≤ -1+m)
 (e6:0≤ -k+3*yy+g+rA∨0≤ -2+k-3*yy-g-rA) (e9:0≤ yy+g-rA) (f3:0≤ y)
 (f4:0≤ -2-uu+rB∨0≤ uu-rB) (f5:0≤ -zz∨0≤ -1+zz) (f6:0≤ -k-2*i∨0≤ -2+k+2*i)
 (gradeone:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*v+4*yy) (gradezero:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+4*yy-R+2*v+P) (h:0≤ i-b)
 (h0:0≤ yy+v-g+xr-yr+zz+rC) (h1:0≤ rB) (h3:0≤ -4-k+2*o+2*R∨0≤ k-2*o-2*R)
 (h5:0≤ -a+z) (j:0≤ a-z) (j1:0≤ -i∨0≤ -1+i)
 (j8:0≤ -g∨0≤ -1+g) (k6:0≤ -yr-rC) (l0:0≤ k+l-o+4*H-2*g)
 (m4:0≤ -a-o-T-4*g₁-rB) (m6:0≤ -4-k+2*z+2*rB∨0≤ k-2*z-2*rB) (n:0≤ yy)
 (n8:0≤ -a-z∨0≤ -2+a+z) (n9:0≤ -H∨0≤ -1+H) (p:0≤ k+3*i+T)
 (p7:0≤ rC) (q:0≤ 1+yy+v-g) (r:0≤ -a+o+yy-R+g-zz)
 (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁) (targetBad:83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v≤ -1) (u:0≤ 2*o+4*g-3*m)
 (w:0≤ -2*d+o) (x:0≤ -d+P):False:=by
 rcases e1 with e1|e1;{linarith only[A,E,b1,b9,d0,d4,e1]};{exact branch62r_24 A B C E I J K M N Q U V W a0 a1 a2 a3 a4 a5 a8 a9 b0 b1 b2 b3 b7 b8 c c1 c2 c3 c4 c5 c7 c8 c9 d0 d1 d2 d4 d7 e0 e1 e5 e6 e9 f3 f4 f5 f6 gradeone gradezero h h0 h1 h3 h5 j j1 j8 k6 l0 m4 m6 n n8 n9 p p7 q r r7 targetBad u w x}

private theorem branch62r_26 {k l s a d o z i b yy R H T v g e m xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (A:0≤ a+2*d-i+e-m+4*g₁) (B:0≤ -l-2*a+o-4*R+2*g-2*yr) (C:0≤ yr-uu∨0≤ yr-zz)
 (E:0≤ -g₁∧0≤ 2*d-o) (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P) (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (J:0≤ a-o+2*R-T-2*g+uu) (K:0≤ 1+yy+v-g+zz) (M:0≤ i)
 (N:0≤ 1-z) (Q:0≤ k+2*i-m) (U:0≤ -i+e)
 (V:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m) (W:0≤ 1-i-H) (hx62:0≤ d+P)
 (a0:0≤ a) (a1:0≤ zd) (a2:0≤ -yr+uu)
 (a3:0≤ -2*l+4*i+3*m) (a4:0≤ H) (a5:0≤ -b∨0≤ -a∨0≤ -2+a∨0≤ 1+k∨0≤ R)
 (a8:0≤ -a+o-2*R+T+2*g-uu) (a9:0≤ 2*o+4*g-m) (b0:0≤ g₁)
 (b1:0≤ -a+2*o+i+y) (b2:0≤ l+2*a-o+4*R-2*g+2*yr) (b3:0≤ g)
 (b7:0≤ k-2*a-4*R+4*H-2*xr) (b8:0≤ 2*a+2*i+4*R+m) (b9:0≤ 1-y)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁) (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m) (c2:0≤ -d∨0≤ -1+d)
 (c3:0≤ -yy) (c4:0≤ -xr+yr) (c5:0≤ 2+2*a-2*o+2*i+4*R-m-2*y+4*P)
 (c7:0≤ -k+2*a+4*R-4*H+2*xr) (c8:0≤ a-o-yy+R-g+zz) (c9:0≤ yy+v-g+zz+rB)
 (d0:0≤ 1-e) (d1:0≤ z) (d2:0≤ yy+v-g+rA)
 (d4:0≤ m) (d7:0≤ 1-rA) (e0:0≤ 1-rB)
 (e1:0≤ -1-d∨0≤ d) (e5:0≤ -m∨0≤ -1+m) (e6:0≤ -k+3*yy+g+rA∨0≤ -2+k-3*yy-g-rA)
 (e9:0≤ yy+g-rA) (f3:0≤ y) (f4:0≤ -2-uu+rB∨0≤ uu-rB)
 (f5:0≤ -zz∨0≤ -1+zz) (f6:0≤ -k-2*i∨0≤ -2+k+2*i) (gradeone:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*v+4*yy)
 (gradezero:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+4*yy-R+2*v+P) (h:0≤ i-b) (h0:0≤ yy+v-g+xr-yr+zz+rC)
 (h1:0≤ rB) (h3:0≤ -4-k+2*o+2*R∨0≤ k-2*o-2*R) (h5:0≤ -a+z)
 (j:0≤ a-z) (j1:0≤ -i∨0≤ -1+i) (j8:0≤ -g∨0≤ -1+g)
 (k6:0≤ -yr-rC) (l0:0≤ k+l-o+4*H-2*g) (m4:0≤ -a-o-T-4*g₁-rB∨0≤ -2+a+o+T+4*g₁+rB)
 (m6:0≤ -4-k+2*z+2*rB∨0≤ k-2*z-2*rB) (n:0≤ yy) (n8:0≤ -a-z∨0≤ -2+a+z)
 (n9:0≤ -H∨0≤ -1+H) (p:0≤ k+3*i+T) (p7:0≤ rC)
 (q:0≤ 1+yy+v-g) (q8:0≤ -1-R+g∨0≤ R-g) (r:0≤ -a+o+yy-R+g-zz)
 (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁) (s2:0≤ s) (targetBad:83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v≤ -1)
 (u:0≤ 2*o+4*g-3*m) (w:0≤ -2*d+o) (x:0≤ -d+P):False:=by
 rcases m4 with m4|m4;{exact branch62r_25 A B C E I J K M N Q U V W a0 a1 a2 a3 a4 a5 a8 a9 b0 b1 b2 b3 b7 b8 b9 c c1 c2 c3 c4 c5 c7 c8 c9 d0 d1 d2 d4 d7 e0 e1 e5 e6 e9 f3 f4 f5 f6 gradeone gradezero h h0 h1 h3 h5 j j1 j8 k6 l0 m4 m6 n n8 n9 p p7 q r r7 targetBad u w x};{rcases c with c|c|c;{rcases m6 with m6|m6;{linarith only[E,K,M,Q,hx62,a3,a4,c,c4,c7,d4,e0,h,h0,j,k6,m6,p,r,targetBad]};{linarith only[E,M,Q,hx62,a0,a3,a4,b2,b3,c,c4,c7,c9,d4,h,h0,j,k6,m4,m6,r,targetBad]}};{rcases m6 with m6|m6;{rcases q8 with q8|q8;{rcases a5 with a5|a5|a5|a5|a5;{linarith only[E,N,Q,hx62,a1,a3,a4,a5,b1,b2,b9,c,c4,c7,d4,e0,h0,h5,k6,m4,p7,q8,r,targetBad]};{linarith only[A,B,E,Q,W,a3,a5,b2,b7,c7,d0,e0,j,k6,l0,m6,p7,q8,w]};{linarith only[N,a5,h5]};{rcases e1 with e1|e1;{linarith only[E,U,a0,b1,b9,d0,e1]};{rcases V with V|V;{rcases n9 with n9|n9;{linarith only[B,E,N,V,a1,a5,b2,b7,c,c7,e0,e1,h,h0,h5,k6,l0,m4,n9,p7,q8,r,targetBad,w,x]};{linarith only[N,Q,W,a1,c,c4,c7,d4,h5,k6,n9,p7,s2]}};{linarith only[E,N,Q,V,a1,a5,b2,c,c4,e0,e1,h,h0,h5,k6,m4,p7,q8,r,targetBad,u,w,x]}}};{linarith only[E,M,N,Q,hx62,a1,a3,a4,a5,b2,b3,c,c4,c7,d4,e0,h,h0,h5,j,k6,m4,r,targetBad]}};{linarith only[E,M,N,Q,hx62,a1,a3,a4,b2,b3,c,c4,c7,d4,e0,h,h0,h5,j,k6,m4,q8,r,targetBad]}};{linarith only[E,F,M,Q,a1,a3,a4,b2,b3,b8,c,c4,c7,d4,h,h0,h1,h5,k6,m4,m6,r,targetBad]}};{rcases V with V|V;{rcases j1 with j1|j1;{linarith only[E,K,N,Q,V,a3,b0,c,c3,d2,e0,e9,gradezero,h,j,j1,m4,n,p,r,targetBad]};{linarith only[B,E,K,N,Q,V,W,b2,b3,b7,c,c3,c7,d2,d4,e0,e9,h,h5,j1,l0,m4,n,r,targetBad,x]}};{rcases I with I|I|I;{linarith only[B,E,I,K,M,N,Q,V,a3,a4,b0,c,c3,c4,c7,d2,e0,e9,gradezero,h,j,m4,n,p,r,targetBad,x]};{rcases j1 with j1|j1;{linarith only[E,I,K,N,Q,a3,b0,c,c3,d2,e0,e9,gradezero,h,j,j1,m4,n,p,r,targetBad]};{linarith only[B,E,I,K,N,Q,V,W,b2,b3,b7,c,c3,c7,d2,e0,e9,h,h5,j1,l0,m4,n,r,targetBad,x]}};{linarith only[A,E,I,K,M,N,U,V,a2,a4,a8,b0,b2,b3,c,c3,c4,c7,d0,d2,d4,e0,e9,h,h5,j,m4,n,r,targetBad,w,x]}}}}

private theorem branch62r_27 {k l s a d o z i b yy R H T v g e m xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (A:0≤ a+2*d-i+e-m+4*g₁) (B:0≤ -l-2*a+o-4*R+2*g-2*yr) (C:0≤ yr-uu∨0≤ yr-zz)
 (E:0≤ -e∨0≤ -g₁∧0≤ 2*d-o∨0≤ -1+g₁∧0≤ -1-2*d+o) (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P) (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (J:0≤ a-o+2*R-T-2*g+uu) (K:0≤ 1+yy+v-g+zz) (M:0≤ i)
 (N:0≤ 1-z) (Q:0≤ k+2*i-m) (U:0≤ -i+e)
 (V:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m) (W:0≤ 1-i-H) (hx62:0≤ d+P)
 (a0:0≤ a) (a1:0≤ zd) (a2:0≤ -yr+uu)
 (a3:0≤ -2*l+4*i+3*m) (a4:0≤ H) (a5:0≤ -b∨0≤ -a∨0≤ -2+a∨0≤ 1+k∨0≤ R)
 (a8:0≤ -a+o-2*R+T+2*g-uu) (a9:0≤ 2*o+4*g-m) (b0:0≤ g₁)
 (b1:0≤ -a+2*o+i+y) (b2:0≤ l+2*a-o+4*R-2*g+2*yr) (b3:0≤ g)
 (b7:0≤ k-2*a-4*R+4*H-2*xr) (b8:0≤ 2*a+2*i+4*R+m) (b9:0≤ 1-y)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁) (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m) (c2:0≤ -d∨0≤ -1+d)
 (c3:0≤ -yy) (c4:0≤ -xr+yr) (c5:0≤ 2+2*a-2*o+2*i+4*R-m-2*y+4*P)
 (c7:0≤ -k+2*a+4*R-4*H+2*xr) (c8:0≤ a-o-yy+R-g+zz) (c9:0≤ yy+v-g+zz+rB)
 (d0:0≤ 1-e) (d1:0≤ z) (d2:0≤ yy+v-g+rA)
 (d4:0≤ m) (d7:0≤ 1-rA) (d9:0≤ -H+e)
 (e0:0≤ 1-rB) (e1:0≤ -1-d∨0≤ d) (e2:0≤ 1+2*d-o)
 (e5:0≤ -m∨0≤ -1+m) (e6:0≤ -k+3*yy+g+rA∨0≤ -2+k-3*yy-g-rA) (e9:0≤ yy+g-rA)
 (f0:0≤ -1-d+2*g∨0≤ d-2*g) (f3:0≤ y) (f4:0≤ -2-uu+rB∨0≤ uu-rB)
 (f5:0≤ -zz∨0≤ -1+zz) (f6:0≤ -k-2*i∨0≤ -2+k+2*i) (g1:0≤ -g₁∨0≤ -1+g₁)
 (gradeone:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*v+4*yy) (gradezero:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+4*yy-R+2*v+P) (h:0≤ i-b)
 (h0:0≤ yy+v-g+xr-yr+zz+rC) (h1:0≤ rB) (h3:0≤ -4-k+2*o+2*R∨0≤ k-2*o-2*R)
 (h5:0≤ -a+z) (j:0≤ a-z) (j1:0≤ -i∨0≤ -1+i)
 (j8:0≤ -g∨0≤ -1+g) (k6:0≤ -yr-rC) (l0:0≤ k+l-o+4*H-2*g)
 (m4:0≤ -a-o-T-4*g₁-rB∨0≤ -2+a+o+T+4*g₁+rB) (m6:0≤ -4-k+2*z+2*rB∨0≤ k-2*z-2*rB) (n:0≤ yy)
 (n8:0≤ -a-z∨0≤ -2+a+z) (n9:0≤ -H∨0≤ -1+H) (p:0≤ k+3*i+T)
 (p7:0≤ rC) (q:0≤ 1+yy+v-g) (q8:0≤ -1-R+g∨0≤ R-g)
 (r:0≤ -a+o+yy-R+g-zz) (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁) (s2:0≤ s)
 (targetBad:83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v≤ -1) (u:0≤ 2*o+4*g-3*m) (w:0≤ -2*d+o)
 (x:0≤ -d+P):False:=by
 rcases E with E|E|E;{rcases e1 with e1|e1;{linarith only[E,U,a0,b1,b9,e1,e2]};{rcases m6 with m6|m6;{rcases q8 with q8|q8;{linarith only[B,E,N,Q,U,a3,a4,b2,b7,c4,c7,d4,d9,e0,e1,h5,k6,l0,m6,p7,q8,w]};{rcases c with c|c|c;{linarith only[K,M,Q,a3,c,c3,d2,d4,e0,e1,e9,gradezero,h,j,m6,n,p,r,targetBad]};{linarith only[K,M,Q,a1,a3,b3,c,c3,d2,d4,e0,e1,e9,gradezero,h,j,m6,n,p,q8,r,targetBad]};{linarith only[E,K,N,Q,U,a3,b0,c,c3,d2,e0,e1,e9,gradezero,h,j,m6,n,p,r,targetBad]}}};{rcases c with c|c|c;{linarith only[M,Q,a0,a3,c,c3,c9,d2,d4,e1,e9,gradezero,h,j,m6,n,p,r,targetBad]};{linarith only[M,Q,a1,a3,b8,c,c3,d2,d4,e1,e9,gradezero,h,h1,h5,m6,n,p,targetBad,w]};{rcases V with V|V;{linarith only[A,B,E,U,V,a2,a3,a8,b0,b2,b7,c,c3,c7,c9,d2,d9,e1,e9,gradezero,h,j,l0,m6,n,p,r,targetBad]};{rcases j8 with j8|j8;{linarith only[A,B,E,Q,U,V,a2,a3,a4,a8,b0,b2,b7,c,c3,c4,c7,c9,d2,d9,e1,e9,gradezero,h,j,j8,l0,m6,n,p,r,targetBad,x]};{rcases c2 with c2|c2;{linarith only[A,E,N,Q,U,V,a2,a4,a8,b2,c,c2,c4,c7,c9,h,h0,j,j8,k6,m6,n,q,r,targetBad,x]};{rcases g1 with g1|g1;{rcases f0 with f0|f0;{rcases r7 with r7|r7;{linarith only[A,E,N,Q,U,V,a2,a8,b2,c2,h5,r7,w]};{linarith only[A,E,K,M,N,Q,V,a2,a4,a8,b2,c,c4,c7,f0,g1,h,j,n,q,r,r7,targetBad,x]}};{linarith only[A,E,K,Q,U,V,a2,a4,a8,b0,b2,c,c3,c4,c7,d2,e2,e9,f0,h,j,j8,n,r,targetBad,x]}};{linarith only[A,E,K,N,Q,U,V,a2,a4,a8,b2,c,c3,c4,c7,d2,e9,g1,gradezero,h,h5,j,n,r,targetBad]}}}}}}}};{exact branch62r_26 A B C E F I J K M N Q U V W hx62 a0 a1 a2 a3 a4 a5 a8 a9 b0 b1 b2 b3 b7 b8 b9 c c1 c2 c3 c4 c5 c7 c8 c9 d0 d1 d2 d4 d7 e0 e1 e5 e6 e9 f3 f4 f5 f6 gradeone gradezero h h0 h1 h3 h5 j j1 j8 k6 l0 m4 m6 n n8 n9 p p7 q q8 r r7 s2 targetBad u w x};{rcases e1 with e1|e1;{rcases c with c|c|c;{linarith only[B,K,Q,a0,a3,a4,b1,b9,c,c4,c7,d4,e1,e2,gradeone,h,j,n,p,q,r,targetBad]};{rcases j8 with j8|j8;{linarith only[a9,d4,e1,e2,j8]};{linarith only[N,Q,W,hx62,a1,a2,a3,a8,b1,b2,b7,b9,c,c4,d4,e2,h,h0,j,j8,k6,p7,r,targetBad]}};{rcases V with V|V;{linarith only[B,E,K,U,V,a0,a2,a4,a8,b1,b9,c,c4,c7,d0,e2,gradeone,h,j,n,p,q,r,targetBad]};{linarith only[A,B,E,K,Q,U,V,a0,a4,b1,b9,c,c4,c7,d0,e2,gradeone,h,j,n,p,q,r,targetBad]}}};{rcases c with c|c|c;{linarith only[E,F,K,M,Q,a0,a3,c,c3,d2,d4,e1,e9,h,j,n,p,r,targetBad]};{linarith only[E,F,M,N,Q,a1,a3,b2,b3,c,c3,d2,d4,e1,e9,h,h5,k6,n,p,p7,targetBad]};{rcases V with V|V;{linarith only[B,E,K,U,V,a0,a2,a4,a8,b1,b9,c,c4,c7,d0,e2,gradeone,h,j,n,p,q,r,targetBad]};{linarith only[A,B,E,K,Q,U,V,a0,a4,c,c4,c7,d0,e1,e2,h,j,n,p,q,r,targetBad,x]}}}}

private theorem branch62r_28 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (A:0≤ a+2*d-i+e-m+4*g₁) (B:0≤ -l-2*a+o-4*R+2*g-2*yr) (C:0≤ yr-uu∨0≤ yr-zz)
 (E:0≤ -e∨0≤ -g₁∧0≤ 2*d-o∨0≤ -1+g₁∧0≤ -1-2*d+o) (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P) (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (J:0≤ a-o+2*R-T-2*g+uu) (K:0≤ 1+yy+v-g+zz) (L:0≤ 1+4*T+π₀)
 (M:0≤ i) (N:0≤ 1-z) (Q:0≤ k+2*i-m)
 (U:0≤ -i+e) (V:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m) (W:0≤ 1-i-H)
 (hx62:0≤ d+P) (a0:0≤ a) (a1:0≤ zd)
 (a2:0≤ -yr+uu) (a3:0≤ -2*l+4*i+3*m) (a4:0≤ H)
 (a5:0≤ -b∨0≤ -a∨0≤ -2+a∨0≤ 1+k∨0≤ R) (a8:0≤ -a+o-2*R+T+2*g-uu) (a9:0≤ 2*o+4*g-m)
 (b0:0≤ g₁) (b1:0≤ -a+2*o+i+y) (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (b3:0≤ g) (b7:0≤ k-2*a-4*R+4*H-2*xr) (b8:0≤ 2*a+2*i+4*R+m)
 (b9:0≤ 1-y) (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁) (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m)
 (c2:0≤ -d∨0≤ -1+d) (c3:0≤ -yy) (c4:0≤ -xr+yr∨0≤ yr)
 (c5:0≤ 2+2*a-2*o+2*i+4*R-m-2*y+4*P) (c7:0≤ -k+2*a+4*R-4*H+2*xr) (c8:0≤ a-o-yy+R-g+zz)
 (c9:0≤ yy+v-g+zz+rB) (d0:0≤ 1-e) (d1:0≤ z)
 (d2:0≤ yy+v-g+rA) (d4:0≤ m) (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (d7:0≤ 1-rA) (d9:0≤ -H+e) (e0:0≤ 1-rB)
 (e1:0≤ -1-d∨0≤ d) (e2:0≤ 1+2*d-o) (e5:0≤ -m∨0≤ -1+m)
 (e6:0≤ -k+3*yy+g+rA∨0≤ -2+k-3*yy-g-rA) (e9:0≤ yy+g-rA) (f0:0≤ -1-d+2*g∨0≤ d-2*g)
 (f3:0≤ y) (f4:0≤ -2-uu+rB∨0≤ uu-rB) (f5:0≤ -zz∨0≤ -1+zz)
 (f6:0≤ -k-2*i∨0≤ -2+k+2*i) (g1:0≤ -g₁∨0≤ -1+g₁) (gradeone:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*v+4*yy)
 (gradezero:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+4*yy-R+2*v+P) (h:0≤ i-b) (h0:0≤ yy+v-g+xr-yr+zz+rC)
 (h1:0≤ rB) (h3:0≤ -4-k+2*o+2*R∨0≤ k-2*o-2*R) (h5:0≤ -a+z)
 (j:0≤ a-z) (j1:0≤ -i∨0≤ -1+i) (j8:0≤ -g∨0≤ -1+g)
 (k6:0≤ -yr-rC) (l0:0≤ k+l-o+4*H-2*g) (m4:0≤ -a-o-T-4*g₁-rB∨0≤ -2+a+o+T+4*g₁+rB)
 (m6:0≤ -4-k+2*z+2*rB∨0≤ k-2*z-2*rB) (n:0≤ yy) (n8:0≤ -a-z∨0≤ -2+a+z)
 (n9:0≤ -H∨0≤ -1+H) (p:0≤ k+3*i+T) (p7:0≤ rC)
 (q:0≤ 1+yy+v-g) (q8:0≤ -1-R+g∨0≤ R-g) (r:0≤ -a+o+yy-R+g-zz)
 (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁) (s2:0≤ s) (targetBad:83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v≤ -1)
 (u:0≤ 2*o+4*g-3*m) (w:0≤ -2*d+o) (x:0≤ -d+P):False:=by
 rcases c4 with c4|c4;{exact branch62r_27 A B C E F I J K M N Q U V W hx62 a0 a1 a2 a3 a4 a5 a8 a9 b0 b1 b2 b3 b7 b8 b9 c c1 c2 c3 c4 c5 c7 c8 c9 d0 d1 d2 d4 d7 d9 e0 e1 e2 e5 e6 e9 f0 f3 f4 f5 f6 g1 gradeone gradezero h h0 h1 h3 h5 j j1 j8 k6 l0 m4 m6 n n8 n9 p p7 q q8 r r7 s2 targetBad u w x};{rcases h3 with h3|h3;{rcases c with c|c|c;{linarith only[B,F,M,Q,a0,a3,b3,c,c4,d4,e2,h,h3,j,n,p,q,targetBad]};{linarith only[F,N,Q,U,a1,a3,b2,b3,c,d0,d4,e2,h,h3,h5,k6,n,p,p7,q,targetBad]};{rcases c2 with c2|c2;{linarith only[B,F,Q,W,a0,b0,b3,c,c2,c4,d4,e2,h,h3,j,l0,n,p,q,targetBad]};{rcases V with V|V;{linarith only[V,W,a0,a2,a8,b0,b2,c,c2,c3,c4,d2,e9,h,j,l0,n,p,q,targetBad,w,x]};{rcases I with I|I|I;{linarith only[A,I,V,a0,a2,a8,b0,b2,c,c2,c4,c5,d0,f3,h,j,n,p,q,targetBad,u,w]};{linarith only[I,Q,U,V,a0,a2,a8,b0,b2,b3,c,c2,c3,c4,c5,d0,d2,e9,f3,h,j,n,targetBad,w]};{linarith only[A,I,N,U,V,a2,a8,b2,b3,c,c3,c4,c5,d0,d2,e9,f3,h,h3,j,k6,n,p7,targetBad,u,w]}}}}};{rcases g1 with g1|g1;{rcases e1 with e1|e1;{linarith only[A,b1,b9,d0,d4,e1,e2,g1]};{rcases c with c|c|c;{linarith only[M,Q,a3,c,c3,d2,d4,e1,e9,gradezero,h,h3,j,n,p,targetBad,w]};{rcases q8 with q8|q8;{rcases a5 with a5|a5|a5|a5|a5;{rcases f6 with f6|f6;{linarith only[M,N,Q,a1,a3,a5,b2,c,c3,d2,e1,e9,f6,h5,k6,n,p,p7,q8,targetBad,w,x]};{linarith only[F,M,N,Q,a1,a3,a5,b2,c,c3,d2,e1,e9,f6,h5,k6,n,p,p7,targetBad,u,w]}};{linarith only[F,M,Q,a1,a3,a5,b2,c,c3,d2,d4,e1,e9,h,j,k6,n,p,p7,targetBad,u,w]};{linarith only[N,a5,h5]};{rcases f4 with f4|f4;{linarith only[a2,c4,e0,f4]};{rcases j1 with j1|j1;{rcases f6 with f6|f6;{linarith only[N,Q,a1,a3,a8,b2,c,c3,c9,d2,e1,e9,f4,f6,gradeone,h,h5,j1,k6,n,p7,q8,r,targetBad,w]};{linarith only[M,N,Q,a1,a3,a8,b1,b2,c,c3,c5,c9,d2,e1,e9,f4,f6,h,h5,j1,k6,n,p7,r,targetBad,u,w]}};{linarith only[N,Q,a1,a3,a5,a8,b1,b2,c,c3,c5,c9,d2,e1,e9,f4,h,h5,j1,k6,n,p7,r,targetBad,u,w]}}};{linarith only[M,Q,a1,a3,a5,c,c3,d2,d4,e1,e9,h,j,n,p,targetBad,w,x]}};{linarith only[M,Q,a1,a3,b3,c,c3,d2,d4,e1,e9,h,j,n,p,q8,targetBad,w,x]}};{rcases f4 with f4|f4;{linarith only[a2,c4,e0,f4]};{rcases E with E|E|E;{rcases V with V|V;{linarith only[A,B,E,U,V,a2,a8,a9,b0,b2,b3,b7,c,c4,d4,d9,h,h0,j,k6,l0,p7,r,targetBad,x]};{rcases e5 with e5|e5;{linarith only[E,F,U,V,a0,a2,a8,a9,b0,b2,b3,b7,c,c4,d9,e1,e5,h,h0,j,k6,p,r,targetBad]};{rcases c2 with c2|c2;{rcases f6 with f6|f6;{linarith only[Q,e5,f6]};{linarith only[A,E,M,N,V,a2,a8,b2,c,c2,c9,e2,e5,f4,f6,g1,h,h5,k6,p7,r,targetBad,u,x]}};{linarith only[A,E,M,N,U,V,a2,a8,b0,b2,c,c2,c3,c4,d2,e9,g1,h,h3,h5,j,k6,n,p7,targetBad,u,w,x]}}}};{rcases V with V|V;{rcases j1 with j1|j1;{rcases d6 with d6|d6;{linarith only[A,L,V,a8,b0,b2,c,c9,d0,d6,e1,f4,gradeone,gradezero,h,h3,j,j1,k6,n,p,p7,q,r,targetBad,w]};{linarith only[A,L,V,a8,b0,b2,c,c9,d0,d6,e1,f4,gradezero,h,h3,j,j1,k6,n,p,p7,q,r,targetBad,w]}};{rcases a5 with a5|a5|a5|a5|a5;{linarith only[B,N,V,W,a2,a5,a8,b0,b2,c,c4,c9,e1,f4,h3,h5,j1,k6,l0,p7,r,targetBad,w,x]};{linarith only[B,V,W,a2,a5,a8,b0,b2,c,c4,c9,e1,f4,h,h3,j,j1,k6,l0,p7,r,targetBad,w,x]};{linarith only[N,a5,h5]};{linarith only[B,V,W,a2,a5,a8,b0,b2,c,c4,c9,e1,f4,h,h3,j,j1,k6,l0,p7,r,targetBad,w,x]};{linarith only[B,V,W,a2,a5,a8,b0,b2,c,c4,c9,e1,f4,h,h3,j,j1,k6,l0,p7,r,targetBad,w,x]}}};{rcases a5 with a5|a5|a5|a5|a5;{rcases f5 with f5|f5;{linarith only[B,Q,V,a5,a8,b0,b2,c,c4,c8,c9,d4,e1,f4,f5,h,j,k6,n,p,p7,targetBad,u,w,x]};{rcases c2 with c2|c2;{linarith only[A,E,V,b2,c2,c3,d0,f5,g1,k6,p7,r]};{linarith only[A,M,N,V,a0,a2,a5,a8,b0,b2,c,c2,c4,d0,g1,h3,h5,j,k6,n,p7,q,targetBad,u,w,x]}}};{rcases f5 with f5|f5;{linarith only[Q,V,a2,a5,a8,b0,b2,c,c4,c8,d2,d4,e1,e9,f5,h,j,k6,n,p7,targetBad,u,w,x]};{linarith only[A,M,V,a2,a5,a8,b2,c,c3,d0,d2,e9,f5,g1,h,h3,j,k6,n,p7,r,targetBad,u,w,x]}};{linarith only[N,a5,h5]};{rcases c2 with c2|c2;{rcases j1 with j1|j1;{rcases f5 with f5|f5;{linarith only[B,Q,V,a8,b0,b2,c,c4,c8,c9,d4,e1,f4,f5,h,j,j1,k6,n,p,p7,targetBad,u,w,x]};{linarith only[A,E,V,b2,c2,c3,d0,f5,g1,k6,p7,r]}};{rcases f5 with f5|f5;{linarith only[B,N,a2,a5,a8,b0,c,c4,c8,d4,e1,f5,gradeone,h,h5,j1,n,q,targetBad,u,w]};{linarith only[A,E,V,b2,c2,c3,d0,f5,g1,k6,p7,r]}}};{linarith only[A,M,N,V,a2,a8,b2,b3,c,c2,c3,c4,d0,d2,e9,g1,h,h3,h5,k6,n,p7,targetBad,u,w,x]}};{rcases c2 with c2|c2;{rcases f5 with f5|f5;{linarith only[B,Q,V,a5,a8,b0,b2,c,c4,c8,c9,d4,e1,f4,f5,h,j,k6,n,p,p7,targetBad,u,w,x]};{linarith only[A,E,V,b2,c2,c3,d0,f5,g1,k6,p7,r]}};{linarith only[A,M,N,U,V,a2,a8,b0,b2,c,c2,c3,c4,d0,d2,e9,g1,h,h3,h5,j,k6,n,p7,targetBad,u,w,x]}}}};{linarith only[E,g1]}}}}};{rcases E with E|E|E;{rcases e1 with e1|e1;{linarith only[E,U,a0,b1,b9,e1,e2]};{rcases q8 with q8|q8;{rcases f6 with f6|f6;{linarith only[B,E,N,Q,U,a3,b2,c4,d9,e1,f6,h5,k6,l0,p7,q8,w]};{rcases c with c|c|c;{linarith only[E,M,Q,a0,a3,b2,b3,b7,c,c4,d9,e1,e2,f6,gradezero,h,h0,j,k6,p,r,targetBad]};{linarith only[E,N,Q,U,a1,a3,b2,b7,c,d9,e2,f6,gradezero,h,h0,h5,k6,p,p7,r,targetBad,u]};{rcases V with V|V;{linarith only[E,U,V,a0,a2,a8,b2,b3,c,c4,e1,e2,g1,gradezero,h,j,n,p,q,targetBad]};{linarith only[A,E,M,Q,U,V,a0,a2,a8,b2,c,c4,e1,e2,g1,gradezero,h,j,n,q,targetBad,u]}}}};{rcases c with c|c|c;{linarith only[B,M,Q,a0,a2,a8,c,c3,c4,d2,d4,e1,e9,h,h3,j,n,q8,targetBad,u,x]};{linarith only[B,M,Q,a0,a1,a2,a8,b3,c,c3,c4,d2,d4,e1,e9,h,h3,j,n,q8,targetBad,u,x]};{linarith only[B,M,a0,a2,a8,b3,c,c3,c4,d2,d4,e1,e9,g1,h,h3,j,n,q8,targetBad,u,x]}}}};{linarith only[E,g1]};{rcases e1 with e1|e1;{rcases j8 with j8|j8;{linarith only[a9,d4,e1,e2,j8]};{rcases V with V|V;{rcases c with c|c|c;{linarith only[Q,V,W,a0,b1,b2,b7,b9,c,c4,d4,e1,e2,gradeone,h,h0,j,j8,k6,p,r,targetBad]};{linarith only[Q,V,W,a0,a1,b1,b2,b7,b9,c,d4,e1,e2,gradeone,h,h0,j,j8,k6,p,p7,r,targetBad]};{linarith only[U,V,W,a0,a2,a8,a9,b2,b7,c,c4,d0,d4,e2,g1,gradeone,h,h0,j,k6,p,r,targetBad]}};{rcases c with c|c|c;{linarith only[B,Q,V,hx62,a0,b1,b2,b9,c,c4,d4,e1,e2,h,j,k6,n,p,p7,q,targetBad,u]};{linarith only[N,Q,U,V,hx62,a1,b1,b2,b9,c,d0,d4,e2,h,h5,j,j8,k6,n,p,p7,q,targetBad]};{linarith only[A,B,U,V,hx62,a0,a2,a8,b1,b2,b9,c,c4,d0,e2,g1,h,j,k6,n,p,p7,q,targetBad,u]}}}};{rcases c with c|c|c;{linarith only[B,E,F,M,Q,W,a0,a3,c,c3,c4,d2,d4,e1,e9,h,j,l0,n,p,targetBad]};{linarith only[E,F,M,N,Q,a1,a3,b2,b3,c,c3,c5,d2,d4,e1,e9,f3,h,h3,h5,k6,n,p,p7,targetBad]};{rcases V with V|V;{linarith only[U,V,a0,a2,a8,b2,b3,c,c4,d0,e1,e2,g1,gradeone,h,j,n,p,q,targetBad]};{linarith only[A,E,Q,U,V,hx62,a0,a2,a8,b2,c,c4,d0,e1,g1,h,j,k6,n,p7,q,targetBad,u]}}}}}}}

private theorem branch62r_29 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (A:0≤ a+2*d-i+e-m+4*g₁) (B:0≤ -l-2*a+o-4*R+2*g-2*yr) (C:0≤ yr-uu∨0≤ yr-zz)
 (E:0≤ -e∨0≤ -g₁∧0≤ 2*d-o∨0≤ -1+g₁∧0≤ -1-2*d+o) (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P) (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (J:0≤ a-o+2*R-T-2*g+uu) (K:0≤ 1+yy+v-g+zz) (L:0≤ 1+4*T+π₀)
 (M:0≤ i) (N:0≤ 1-z) (Q:0≤ k+2*i-m)
 (U:0≤ -i+e) (V:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m) (W:0≤ 1-i-H)
 (hx62:0≤ d+P) (a0:0≤ a) (a1:0≤ zd)
 (a2:0≤ -yr+uu) (a3:0≤ -2*l+4*i+3*m) (a4:0≤ H)
 (a5:0≤ -b∨0≤ -a∨0≤ -2+a∨0≤ 1+k∨0≤ R) (a8:0≤ -a+o-2*R+T+2*g-uu) (a9:0≤ 2*o+4*g-m)
 (b0:0≤ g₁) (b1:0≤ -a+2*o+i+y) (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (b3:0≤ g) (b7:0≤ k-2*a-4*R+4*H-2*xr) (b8:0≤ 2*a+2*i+4*R+m)
 (b9:0≤ 1-y) (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁) (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m)
 (c2:0≤ -d∨0≤ -1+d) (c3:0≤ -yy) (c4:0≤ -xr+yr∨0≤ yr)
 (c5:0≤ 2+2*a-2*o+2*i+4*R-m-2*y+4*P) (c7:0≤ -k+2*a+4*R-4*H+2*xr) (c8:0≤ a-o-yy+R-g+zz)
 (c9:0≤ yy+v-g+zz+rB) (d0:0≤ 1-e) (d1:0≤ z)
 (d2:0≤ yy+v-g+rA) (d4:0≤ m) (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (d7:0≤ 1-rA) (d9:0≤ -H+e) (e0:0≤ 1-rB)
 (e1:0≤ -1-d∨0≤ d) (e2:0≤ 1+2*d-o) (e5:0≤ -m∨0≤ -1+m)
 (e6:0≤ -k+3*yy+g+rA∨0≤ -2+k-3*yy-g-rA) (e9:0≤ yy+g-rA) (f0:0≤ -1-d+2*g∨0≤ d-2*g)
 (f3:0≤ y) (f4:0≤ -2-uu+rB∨0≤ uu-rB) (f5:0≤ -zz∨0≤ -1+zz)
 (f6:0≤ -k-2*i∨0≤ -2+k+2*i) (g1:0≤ -g₁∨0≤ -1+g₁) (gradeone:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*v+4*yy)
 (gradezero:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+4*yy-R+2*v+P) (h:0≤ i-b) (h0:0≤ yy+v-g+xr-yr+zz+rC)
 (h1:0≤ rB) (h3:0≤ -4-k+2*o+2*R∨0≤ k-2*o-2*R) (h5:0≤ -a+z)
 (j:0≤ a-z) (j1:0≤ -i∨0≤ -1+i) (j8:0≤ -g∨0≤ -1+g)
 (k6:0≤ -yr-rC) (l0:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g) (m4:0≤ -a-o-T-4*g₁-rB∨0≤ -2+a+o+T+4*g₁+rB)
 (m6:0≤ -4-k+2*z+2*rB∨0≤ k-2*z-2*rB) (n:0≤ yy) (n8:0≤ -a-z∨0≤ -2+a+z)
 (n9:0≤ -H∨0≤ -1+H) (p:0≤ k+3*i+T) (p7:0≤ rC)
 (q:0≤ 1+yy+v-g) (q8:0≤ -1-R+g∨0≤ R-g) (r:0≤ -a+o+yy-R+g-zz)
 (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁) (s2:0≤ s) (s3:0≤ 1+4*R-e+π₀)
 (targetBad:83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v≤ -1) (u:0≤ 2*o+4*g-3*m) (w:0≤ -2*d+o)
 (x:0≤ -d+P):False:=by
 rcases l0 with l0|l0;{exact branch62r_22 A B C E F I J K L M N Q U V W hx62 a0 a1 a2 a3 a4 a5 a8 a9 b0 b1 b2 b3 b7 b8 b9 c c1 c2 c3 c4 c5 c7 c8 c9 d0 d2 d4 d6 d9 e0 e1 e2 e9 f3 f4 f5 f6 g1 gradeone gradezero h h0 h1 h5 j j1 j8 k6 l0 n p p7 q q8 r s3 targetBad u w x};{exact branch62r_28 A B C E F I J K L M N Q U V W hx62 a0 a1 a2 a3 a4 a5 a8 a9 b0 b1 b2 b3 b7 b8 b9 c c1 c2 c3 c4 c5 c7 c8 c9 d0 d1 d2 d4 d6 d7 d9 e0 e1 e2 e5 e6 e9 f0 f3 f4 f5 f6 g1 gradeone gradezero h h0 h1 h3 h5 j j1 j8 k6 l0 m4 m6 n n8 n9 p p7 q q8 r r7 s2 targetBad u w x}

private theorem branch62r_30 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (A:0≤ a+2*d-i+e-m+4*g₁) (B:0≤ -l-2*a+o-4*R+2*g-2*yr) (C:0≤ yr-uu∨0≤ yr-zz)
 (E:0≤ -e∨0≤ -g₁∧0≤ 2*d-o∨0≤ -1+g₁∧0≤ -1-2*d+o) (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P) (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (J:0≤ a-o+2*R-T-2*g+uu) (K:0≤ 1+yy+v-g+zz) (L:0≤ 1+4*T+π₀)
 (M:0≤ i) (N:0≤ 1-z) (Q:0≤ k+2*i-m)
 (U:0≤ -i+e) (V:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m) (W:0≤ 1-i-H)
 (hx62:0≤ d+P) (a0:0≤ a) (a1:0≤ zd)
 (a2:0≤ -yr+uu) (a3:0≤ -2*l+4*i+3*m) (a4:0≤ H)
 (a5:0≤ -b∨0≤ -a∨0≤ -2+a∨0≤ 1+k∨0≤ R) (a7:0≤ k+2*i) (a8:0≤ -a+o-2*R+T+2*g-uu)
 (a9:0≤ 2*o+4*g-m) (b0:0≤ g₁) (b1:0≤ -a+2*o+i+y)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr) (b3:0≤ g) (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b8:0≤ 2*a+2*i+4*R+m) (b9:0≤ 1-y) (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (c0:0≤ 1+yy+v-g+xr-yr+zz) (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m) (c2:0≤ -d∨0≤ -1+d)
 (c3:0≤ -yy) (c4:0≤ -xr+yr∨0≤ yr) (c5:0≤ 2+2*a-2*o+2*i+4*R-m-2*y+4*P)
 (c7:0≤ -k+2*a+4*R-4*H+2*xr) (c8:0≤ a-o-yy+R-g+zz) (c9:0≤ yy+v-g+zz+rB)
 (d0:0≤ 1-e) (d1:0≤ z) (d2:0≤ yy+v-g+rA)
 (d4:0≤ m) (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀) (d7:0≤ 1-rA)
 (d9:0≤ -H+e) (e0:0≤ 1-rB) (e1:0≤ -1-d∨0≤ d)
 (e2:0≤ 1+2*d-o) (e5:0≤ -m∨0≤ -1+m) (e6:0≤ -k+3*yy+g+rA∨0≤ -2+k-3*yy-g-rA)
 (e9:0≤ yy+g-rA) (f0:0≤ -1-d+2*g∨0≤ d-2*g) (f3:0≤ y)
 (f4:0≤ -2-uu+rB∨0≤ uu-rB) (f5:0≤ -zz∨0≤ -1+zz) (f6:0≤ -k-2*i∨0≤ -2+k+2*i)
 (g1:0≤ -g₁∨0≤ -1+g₁) (gradeone:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*v+4*yy) (gradezero:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+4*yy-R+2*v+P)
 (h:0≤ i-b) (h0:0≤ yy+v-g+xr-yr+zz+rC) (h1:0≤ rB)
 (h3:0≤ -4-k+2*o+2*R∨0≤ k-2*o-2*R) (h5:0≤ -a+z∨0≤ -2+a-z) (j:0≤ a-z)
 (j1:0≤ -i∨0≤ -1+i) (j8:0≤ -g∨0≤ -1+g) (k6:0≤ -yr-rC)
 (l0:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g) (m4:0≤ -a-o-T-4*g₁-rB∨0≤ -2+a+o+T+4*g₁+rB) (m6:0≤ -4-k+2*z+2*rB∨0≤ k-2*z-2*rB)
 (n:0≤ yy) (n8:0≤ -a-z∨0≤ -2+a+z) (n9:0≤ -H∨0≤ -1+H)
 (p:0≤ k+3*i+T) (p7:0≤ rC) (q:0≤ 1+yy+v-g)
 (q8:0≤ -1-R+g∨0≤ R-g) (r:0≤ -a+o+yy-R+g-zz) (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁)
 (s2:0≤ s) (s3:0≤ 1+4*R-e+π₀) (targetBad:83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v≤ -1)
 (u:0≤ 2*o+4*g-3*m) (w:0≤ -2*d+o) (x:0≤ -d+P):False:=by
 rcases h5 with h5|h5;{exact branch62r_29 A B C E F I J K L M N Q U V W hx62 a0 a1 a2 a3 a4 a5 a8 a9 b0 b1 b2 b3 b7 b8 b9 c c1 c2 c3 c4 c5 c7 c8 c9 d0 d1 d2 d4 d6 d7 d9 e0 e1 e2 e5 e6 e9 f0 f3 f4 f5 f6 g1 gradeone gradezero h h0 h1 h3 h5 j j1 j8 k6 l0 m4 m6 n n8 n9 p p7 q q8 r r7 s2 s3 targetBad u w x};{rcases c with c|c|c;{linarith only[K,M,Q,a3,b1,b8,c,c5,d1,d4,e2,h,h5,p,r,targetBad]};{rcases d6 with d6|d6;{rcases f6 with f6|f6;{rcases e1 with e1|e1;{linarith only[U,b1,b9,d0,d1,e1,e2,h5]};{rcases n9 with n9|n9;{rcases l0 with l0|l0;{linarith only[Q,U,d1,d6,f6,h5,l0,n9,s3]};{linarith only[Q,U,a1,a3,b1,b2,b3,b7,b9,c,d0,d6,e1,f6,gradeone,h,h0,h5,k6,l0,n9,p,r,s3,targetBad]}};{linarith only[F,K,N,Q,W,a1,a3,a7,c,d6,d9,e2,h,h5,n9,p,r,s3,targetBad]}}};{linarith only[F,K,L,N,Q,U,a1,a3,b1,b2,b3,b9,c,d0,d6,e2,f6,h,k6,p7,r,targetBad,u]}};{linarith only[F,Q,U,a1,a3,b1,b2,b9,c,c3,d0,d1,d2,d6,e2,e9,h,h5,k6,n,p,p7,s3,targetBad,u]}};{rcases V with V|V;{linarith only[F,M,Q,V,W,a2,a8,b0,b2,b7,c,c0,d1,d4,e2,h,h0,h5,k6,p,r,targetBad]};{rcases I with I|I|I;{linarith only[A,I,K,M,Q,V,W,a2,a8,b0,b2,b7,c,d0,d1,e2,h0,h5,k6,n,q,r,targetBad,u,x]};{linarith only[F,I,K,Q,U,V,W,a2,a8,b0,b2,b7,c,d0,d1,e2,h,h0,h5,k6,r,targetBad,u]};{linarith only[A,I,K,U,V,W,a2,a8,b0,b2,b7,c,d0,d1,e2,h,h0,h5,k6,n,q,r,targetBad,u,x]}}}}

private theorem branch62r_31 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (B:0≤ -l-2*a+o-4*R+2*g-2*yr) (E:0≤ -e∨0≤ -g₁∧0≤ 2*d-o∨0≤ -1+g₁∧0≤ -1-2*d+o) (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m) (J:0≤ a-o+2*R-T-2*g+uu) (K:0≤ 1+yy+v-g+zz)
 (L:0≤ 1+4*T+π₀) (M:0≤ i) (N:0≤ 1-z)
 (Q:0≤ k+2*i-m) (S:0≤ -e∨0≤ -g∧0≤ -y∨0≤ -1+g∧0≤ -1+y) (U:0≤ -i+e)
 (W:0≤ 1-i-H) (hx62:0≤ d+P) (a0:0≤ a)
 (a1:0≤ zd) (a2:0≤ -yr+uu) (a3:0≤ -2*l+4*i+3*m)
 (a4:0≤ H) (a5:0≤ -b∨0≤ -a∨0≤ -2+a∨0≤ 1+k∨0≤ R) (a8:0≤ -a+o-2*R+T+2*g-uu)
 (a9:0≤ 2*o+4*g-m) (b0:0≤ g₁) (b1:0≤ -a+2*o+i+y)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr) (b3:0≤ g) (b4:0≤ a+d-o+R-g+2*g₁)
 (b7:0≤ k-2*a-4*R+4*H-2*xr) (b9:0≤ 1-y) (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (c0:0≤ 1+yy+v-g+xr-yr+zz) (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m) (c2:0≤ -d∨0≤ -1+d)
 (c3:0≤ -yy) (c4:0≤ -xr+yr∨0≤ yr) (c5:0≤ 2+2*a-2*o+2*i+4*R-m-2*y+4*P)
 (c7:0≤ -k+2*a+4*R-4*H+2*xr) (c9:0≤ yy+v-g+zz+rB) (d0:0≤ 1-e)
 (d2:0≤ yy+v-g+rA) (d4:0≤ m) (d5:0≤ -d+4*z-P∨0≤ -2+d-4*z+P)
 (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀) (d7:0≤ 1-rA) (d9:0≤ -H+e)
 (e0:0≤ 1-rB) (e1:0≤ -1-d∨0≤ d) (e2:0≤ 1+2*d-o)
 (e5:0≤ -m∨0≤ -1+m) (e9:0≤ yy+g-rA) (f0:0≤ -1-d+2*g∨0≤ d-2*g)
 (f3:0≤ y) (f4:0≤ -2-uu+rB∨0≤ uu-rB) (f6:0≤ -k-2*i∨0≤ -2+k+2*i)
 (g8:0≤ -k-2*o-4*i-2*R∨0≤ -4+k+2*o+4*i+2*R) (gradeone:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*v+4*yy) (gradezero:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+4*yy-R+2*v+P)
 (h:0≤ i-b) (h0:0≤ yy+v-g+xr-yr+zz+rC) (h1:0≤ rB)
 (j:0≤ a-z) (j1:0≤ -i∨0≤ -1+i) (j8:0≤ -g∨0≤ -1+g)
 (k6:0≤ -yr-rC) (l0:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g) (m4:0≤ -a-o-T-4*g₁-rB∨0≤ -2+a+o+T+4*g₁+rB)
 (n:0≤ yy) (n9:0≤ -H∨0≤ -1+H) (p:0≤ k+3*i+T)
 (q:0≤ 1+yy+v-g) (q4:0≤ -4-k-2*o+2*yy-2*R+2*g+2*rA∨0≤ k+2*o-2*yy+2*R-2*g-2*rA) (q5:0≤ -1-d+g∨0≤ d-g)
 (q8:0≤ -1-R+g∨0≤ R-g) (r:0≤ -a+o+yy-R+g-zz) (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁)
 (s2:0≤ s) (s3:0≤ 1+4*R-e+π₀) (s4:0≤ rA)
 (targetBad:83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v≤ -1) (u:0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m) (w:0≤ -2*d+o)
 (x:0≤ -d+P):False:=by
 rcases d6 with d6|d6;{rcases j8 with j8|j8;{rcases S with S|S|S;{rcases e1 with e1|e1;{linarith only[a9,d4,e1,e2,j8]};{rcases c with c|c|c;{linarith only[M,Q,a0,a3,a9,c,c3,d2,d4,e1,e9,gradezero,h,j,j8,n,p,targetBad,u]};{rcases q8 with q8|q8;{rcases f6 with f6|f6;{linarith only[F,N,Q,S,U,a1,a3,b1,b2,b3,b7,b9,c,d9,e1,f6,h,h0,k6,p,q8,r,targetBad,u]};{linarith only[F,M,N,Q,S,U,a1,a2,a3,a8,a9,b1,b2,b3,b9,c,c3,d2,e1,e9,f6,h,n,targetBad,u]}};{linarith only[M,Q,S,a0,a1,a3,b2,b3,b7,c,d4,d9,e1,h,h0,j,k6,p,q8,r,targetBad,u,x]}};{rcases f6 with f6|f6;{linarith only[Q,S,U,a3,a9,b0,b4,c,c3,d2,e1,e9,f6,h,j,j8,n,p,targetBad,u,x]};{linarith only[L,N,Q,S,U,a3,a9,b0,b4,c,c3,c5,d2,d6,e1,e9,f3,f6,h,j8,n,targetBad,u]}}}};{rcases c with c|c|c;{rcases e1 with e1|e1;{linarith only[a9,d4,e1,e2,j8]};{linarith only[F,M,Q,a0,a3,a9,c,c3,d2,d4,e1,e9,h,j,j8,n,p,targetBad,u]}};{rcases e1 with e1|e1;{linarith only[a9,d4,e1,e2,j8]};{rcases q8 with q8|q8;{rcases a5 with a5|a5|a5|a5|a5;{linarith only[F,N,Q,S,U,a0,a1,a3,a5,b1,b3,c,c3,d0,d2,e2,e9,n,p,q8,targetBad,u]};{linarith only[F,Q,U,a1,a3,a5,a9,c,c3,d0,d2,e2,e9,h,j,j8,n,p,q8,targetBad,u]};{rcases l0 with l0|l0;{rcases j1 with j1|j1;{linarith only[F,N,Q,S,a1,a3,a5,b1,b3,c,c3,d2,e1,e9,h,j1,n,p,q8,targetBad,u]};{rcases f6 with f6|f6;{linarith only[Q,S,W,a5,b1,b3,f6,j1,l0,u]};{linarith only[N,Q,S,U,a1,a3,a5,b1,b3,c,c3,d0,d2,e2,e9,f6,h,n,p,targetBad,u,x]}}};{rcases f6 with f6|f6;{rcases j1 with j1|j1;{linarith only[F,N,Q,S,a1,a3,b1,b3,c,c3,d2,e1,e9,f6,h,j1,n,p,q8,targetBad,u]};{linarith only[Q,S,W,a3,a5,b1,b3,f6,j1,l0]}};{linarith only[F,N,Q,S,U,a1,a3,a9,b1,b3,c,c3,d0,d2,e1,e9,f6,h,n,p,targetBad,u]}}};{rcases f6 with f6|f6;{rcases j1 with j1|j1;{linarith only[F,N,Q,S,a1,a3,b1,b3,c,c3,d2,e1,e9,f6,h,j1,n,p,q8,targetBad,u]};{linarith only[a5,f6,j1]}};{linarith only[N,Q,S,U,a1,a2,a3,a8,a9,b1,b2,b3,c,c3,d0,d2,e1,e9,f6,h,n,targetBad,u,x]}};{linarith only[a5,j8,q8]}};{linarith only[M,Q,a0,a1,a2,a3,a8,a9,b2,b3,c,c3,d2,d4,e1,e9,h,j,j8,n,q8,targetBad,u,x]}}};{rcases f6 with f6|f6;{rcases j1 with j1|j1;{linarith only[F,Q,S,a0,a3,b0,b1,b4,c,c3,d2,e9,f6,h,j,j1,j8,n,p,targetBad,u]};{rcases a5 with a5|a5|a5|a5|a5;{linarith only[F,N,a3,a5,a9,b4,c,c3,d2,d4,e9,f6,j,j1,j8,n,p,targetBad,u,w]};{rcases c1 with c1|c1|c1;{linarith only[a3,a5,a9,b4,c,c1,c3,d2,d4,e9,f6,gradeone,j,j1,j8,n,p,targetBad,u,w]};{linarith only[a5,c1]};{linarith only[c1,d4,f6]}};{linarith only[N,Q,S,U,W,hx62,a3,a5,b0,b1,b2,b3,b7,c,d0,e2,f6,h,h0,k6,p,r,targetBad,u]};{linarith only[a5,f6,j1]};{linarith only[F,a0,a3,a5,b4,c,c3,d2,d4,e9,f6,h,j,j1,j8,n,p,targetBad,u,w]}}};{linarith only[L,N,Q,S,U,a3,a9,b0,b1,b4,c,c3,d0,d2,d4,d6,e2,e9,f6,h,j8,n,targetBad,u,x]}}};{linarith only[S,j8]}};{rcases c with c|c|c;{rcases g8 with g8|g8;{linarith only[Q,a0,a3,b1,b9,c,d4,e2,g8,h,j,j8,n,p,q,targetBad,u,x]};{linarith only[F,M,Q,a0,a3,c,d4,e2,g8,h,j,j8,n,p,q,targetBad,u]}};{linarith only[F,K,N,Q,U,a0,a1,a3,b1,b9,c,d0,e2,h,j8,p,r,s2,targetBad,u]};{rcases e1 with e1|e1;{linarith only[F,L,Q,W,a0,a3,b1,b2,b4,b7,b9,c,d6,e1,e2,h,h0,j,j8,k6,p,r,targetBad,u]};{rcases l0 with l0|l0;{rcases g8 with g8|g8;{linarith only[Q,b1,b9,e1,g8,j8,u,w]};{rcases f6 with f6|f6;{linarith only[M,Q,W,a0,f6,g8,j8,l0,u]};{linarith only[F,L,N,Q,U,a3,b0,b4,c,d0,d6,f6,g8,h,j8,n,q,targetBad,u,w]}}};{rcases g8 with g8|g8;{linarith only[Q,b1,b9,e1,g8,j8,u,w]};{rcases f6 with f6|f6;{rcases j1 with j1|j1;{linarith only[F,Q,a0,a3,b0,c,e1,f6,g8,h,j,j1,j8,n,p,q,targetBad,u]};{linarith only[Q,W,a0,a3,f6,g8,j1,j8,l0,u]}};{linarith only[L,N,Q,U,a3,b0,b4,c,d0,d6,e1,f6,g8,h,j8,n,q,targetBad,u,x]}}}}}}};{rcases f4 with f4|f4;{linarith only[J,L,M,U,d6,e0,f4,u]};{rcases c4 with c4|c4;{rcases j8 with j8|j8;{rcases q8 with q8|q8;{rcases e5 with e5|e5;{linarith only[U,d0,d6,e5,j8,q8,s3]};{rcases c with c|c|c;{linarith only[M,Q,a3,a9,c,c3,d2,d4,e2,e5,e9,h,j,j8,n,p,q8,targetBad,x]};{linarith only[B,M,N,Q,U,a1,a4,a9,b1,c,c3,c4,c5,c7,d2,d6,e2,e5,e9,h,j8,n,p,s3,targetBad,u]};{linarith only[B,N,Q,U,a4,a9,b1,b4,c,c3,c4,c5,c7,d0,d2,e5,e9,h,j,j8,n,p,targetBad,u,w]}}};{rcases c with c|c|c;{rcases e1 with e1|e1;{linarith only[a9,d4,e1,e2,j8]};{linarith only[B,M,Q,a0,a3,a4,c,c3,c4,c7,d2,d4,e1,e9,h,j,j8,n,p,targetBad,u,x]}};{rcases e1 with e1|e1;{linarith only[a9,d4,e1,e2,j8]};{linarith only[B,M,Q,a0,a1,a3,a4,b3,c,c3,c4,c7,d2,d4,e1,e9,h,j,j8,n,p,q8,targetBad,u,x]}};{linarith only[B,L,U,a3,a4,b0,b3,b4,c,c3,c4,c7,d2,d4,d6,e9,h,j,j8,n,p,q8,targetBad,u,w,x]}}};{rcases c with c|c|c;{rcases n9 with n9|n9;{linarith only[F,M,Q,a0,a3,a8,b1,b2,b7,b9,c,c0,c9,d4,e2,f4,h,j,j8,n9,r,targetBad,u]};{linarith only[B,F,M,Q,W,a0,a3,a8,c,c0,c4,c7,c9,d4,e2,f4,h,j,n9,r,targetBad,u]}};{linarith only[B,F,N,Q,U,a1,a4,a8,b1,b9,c,c0,c4,c7,c9,d0,d4,e2,f4,h,j,j8,r,targetBad,u]};{rcases l0 with l0|l0;{rcases I with I|I|I;{linarith only[B,I,M,N,Q,a4,a8,b1,b4,b9,c,c4,c7,c9,f4,j,j8,l0,p,r,targetBad,u,w,x]};{linarith only[B,I,L,U,W,hx62,a0,a8,b0,b1,b9,c,c4,c7,c9,d6,e2,f4,h,j,j8,l0,p,r,targetBad,u]};{linarith only[B,I,L,U,hx62,a0,a4,a8,b0,b4,c,c4,c7,c9,d0,d6,f4,h,j,l0,r,targetBad,u,w]}};{rcases n9 with n9|n9;{rcases I with I|I|I;{rcases f6 with f6|f6;{linarith only[B,Q,U,a0,a3,b1,b2,b7,b9,c7,d0,f6,j8,l0,n9]};{linarith only[B,F,I,M,N,Q,a3,a4,a8,b4,c,c4,c7,c9,f4,f6,h1,j,r,targetBad,u,w]}};{linarith only[B,I,U,a0,a3,a8,b0,b1,b2,b7,b9,c,c7,c9,d0,e2,f4,h,h1,j,j8,l0,n9,r,targetBad,u,x]};{linarith only[B,I,N,U,hx62,a3,a4,a8,b1,b4,b9,c,c4,c7,d0,d4,f4,h,h1,j,n,q,targetBad,u,w]}};{linarith only[B,Q,W,hx62,a3,a8,b0,b1,b4,b9,c,c4,c7,d4,e2,f4,h,h1,j,n,n9,q,targetBad,u]}}}}};{rcases j8 with j8|j8;{rcases S with S|S|S;{rcases m4 with m4|m4;{rcases c with c|c|c;{linarith only[B,F,M,Q,a0,a2,a8,a9,b4,c,c3,c4,d2,d4,e9,h,h1,j,j8,m4,n,targetBad,u]};{linarith only[B,F,Q,S,U,a1,a2,a8,a9,b0,b4,c,c3,c4,d2,d4,e9,h,h1,j,j8,m4,n,targetBad,u]};{linarith only[B,F,Q,S,U,a2,a8,a9,b0,b4,c,c3,c4,d2,e9,h,h1,j,j8,m4,n,targetBad,u,w]}};{rcases e1 with e1|e1;{linarith only[a9,d4,e1,e2,j8]};{rcases c with c|c|c;{linarith only[B,M,Q,S,U,a0,a8,a9,b3,b7,c,c4,c9,d4,d9,e1,f4,gradezero,h,h0,j,k6,r,targetBad,u]};{rcases f6 with f6|f6;{rcases q8 with q8|q8;{linarith only[Q,S,U,d6,f6,j8,q8,s3]};{linarith only[B,M,Q,S,U,a0,a1,a8,a9,b3,b7,c,c4,c9,d4,d9,e1,f4,gradezero,h,h0,j,k6,q8,r,targetBad,u]}};{linarith only[B,F,N,Q,S,U,a1,a8,a9,b1,b3,b9,c,c3,c4,c9,d2,e1,e9,f4,f6,h,n,r,targetBad,u]}};{linarith only[B,F,N,Q,S,U,a8,a9,b4,c,c3,c4,d2,e9,f4,h,j,j8,m4,n,p,targetBad,u,w]}}}};{rcases c with c|c|c;{rcases e1 with e1|e1;{linarith only[a9,d4,e1,e2,j8]};{linarith only[B,F,M,Q,S,a0,b1,b3,c,c3,c4,d2,d4,e1,e9,h,j,n,p,targetBad,u]}};{rcases e1 with e1|e1;{linarith only[a9,d4,e1,e2,j8]};{rcases g8 with g8|g8;{rcases j1 with j1|j1;{linarith only[B,F,M,Q,S,a1,a8,b1,b3,c,c3,c4,c9,d2,d4,e1,e9,f4,g8,h,j,j1,n,r,targetBad,u]};{linarith only[Q,U,a9,d6,g8,j1,j8,s3]}};{linarith only[B,N,Q,U,a1,b3,c,c3,c4,d0,d2,d4,e1,e2,e9,g8,gradeone,h,n,p,targetBad,u]}}};{rcases q8 with q8|q8;{rcases c2 with c2|c2;{rcases g8 with g8|g8;{linarith only[Q,S,U,a9,b1,d6,g8,j8,q8,s3,u]};{linarith only[B,F,Q,U,a2,a8,a9,b4,c,c2,c3,c4,d0,d2,e2,e9,g8,h,j,j8,n,targetBad,u]}};{linarith only[B,L,N,Q,U,a2,a8,a9,b4,c,c2,c3,c4,c5,d2,d6,e9,f3,h,j,j8,n,targetBad,u,w]}};{linarith only[B,M,Q,a2,a8,a9,b3,b4,c,c3,c4,d2,d4,e9,h,j,j8,n,q8,targetBad,u,w,x]}}};{linarith only[S,j8]}};{rcases c with c|c|c;{linarith only[B,K,M,Q,hx62,a0,a2,a8,b1,b9,c,c4,d4,e2,h,j,j8,r,targetBad,u]};{linarith only[B,K,Q,U,hx62,a0,a1,a2,a8,a9,b1,b9,c,c4,d0,e2,h,j,j8,r,targetBad,u]};{rcases I with I|I|I;{rcases g8 with g8|g8;{linarith only[B,I,Q,a0,a2,a8,a9,b1,b4,b9,c,c4,g8,gradezero,j,j8,n,q,targetBad,u,w]};{rcases E with E|E|E;{rcases r7 with r7|r7;{rcases q4 with q4|q4;{linarith only[E,Q,U,a0,b1,b9,c3,d7,q4,u]};{rcases d5 with d5|d5;{rcases c2 with c2|c2;{linarith only[F,I,M,N,Q,a2,a8,b2,b4,c,c2,c4,d2,d5,g8,j,n,q4,r7,targetBad,u]};{linarith only[B,I,M,N,Q,a2,a8,b4,c,c2,c4,c5,d5,f3,j8,n,q,r7,targetBad,u,w]}};{rcases m4 with m4|m4;{linarith only[B,F,I,M,Q,a2,a8,a9,b4,c,c4,d2,g8,h1,j,m4,n,q4,s4,targetBad,u,w]};{rcases q5 with q5|q5;{linarith only[B,I,M,N,Q,a2,a8,a9,b1,b4,c,c4,c5,d2,f4,m4,n,q4,q5,r7,targetBad,u,w]};{linarith only[B,I,M,N,Q,a2,a8,a9,b1,b4,c,c4,c5,d2,d5,n,q4,q5,r7,targetBad,u,w]}}}}};{rcases f0 with f0|f0;{linarith only[B,I,M,N,Q,a2,a8,a9,b4,c,c4,c5,f0,f3,j,n,q,r7,targetBad,u,w]};{linarith only[B,I,M,N,Q,a2,a8,a9,b4,c,c4,c5,f0,f3,j,j8,n,q,targetBad,u,w]}}};{linarith only[B,E,I,M,N,Q,a2,a8,a9,b4,c,c4,c9,f4,g8,j8,r,targetBad,u,w,x]};{rcases e1 with e1|e1;{linarith only[B,F,I,Q,a0,a2,a8,a9,b1,b4,b9,c,c4,e1,e2,g8,j,n,q,targetBad,u]};{rcases q4 with q4|q4;{linarith only[B,E,I,N,Q,a2,a8,a9,b1,b4,b9,c,c4,c5,d7,e1,g8,n,q,q4,targetBad,u]};{rcases r7 with r7|r7;{linarith only[B,E,F,I,M,N,Q,a2,a8,a9,b4,c,c4,d2,e1,g8,n,q4,r7,targetBad,u]};{linarith only[B,E,F,I,M,N,Q,a2,a8,a9,b4,c,c4,j,j8,n,q,r7,targetBad,u]}}}}}};{linarith only[B,I,U,W,hx62,a0,a8,b1,b4,b7,b9,c,c4,c9,d0,f4,h,h0,j,j8,k6,p,r,targetBad,u,w]};{linarith only[B,I,L,M,N,U,a8,a9,b1,b4,b9,c,c4,c5,c9,d6,f4,h,j,n,q,r,targetBad,u,w]}}}}}}

private theorem branch62r_32 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (A:0≤ a+2*d-i+e-m+4*g₁) (B:0≤ -l-2*a+o-4*R+2*g-2*yr) (E:0≤ -e∨0≤ -g₁∧0≤ 2*d-o∨0≤ -1+g₁∧0≤ -1-2*d+o)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P) (J:0≤ a-o+2*R-T-2*g+uu) (K:0≤ 1+yy+v-g+zz)
 (L:0≤ 1+4*T+π₀) (M:0≤ i) (N:0≤ 1-z)
 (Q:0≤ k+2*i-m) (U:0≤ -i+e) (V:0≤ -l+2*i)
 (W:0≤ 1-i-H) (hx62:0≤ d+P) (a0:0≤ a)
 (a1:0≤ zd) (a2:0≤ -yr+uu) (a4:0≤ H)
 (a5:0≤ -b∨0≤ -a∨0≤ -2+a∨0≤ 1+k∨0≤ R) (a7:0≤ k+2*i) (a8:0≤ -a+o-2*R+T+2*g-uu)
 (a9:0≤ 2*o+4*g-m) (b0:0≤ g₁) (b1:0≤ -a+2*o+i+y)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr) (b3:0≤ g) (b4:0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (b7:0≤ k-2*a-4*R+4*H-2*xr) (b9:0≤ 1-y) (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m) (c3:0≤ -yy) (c4:0≤ -xr+yr∨0≤ yr)
 (c5:0≤ 2+2*a-2*o+2*i+4*R-m-2*y+4*P) (c7:0≤ -k+2*a+4*R-4*H+2*xr) (c9:0≤ yy+v-g+zz+rB)
 (d0:0≤ 1-e) (d2:0≤ yy+v-g+rA) (d4:0≤ m)
 (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀) (d9:0≤ -H+e) (e0:0≤ 1-rB)
 (e1:0≤ -1-d∨0≤ d) (e2:0≤ 1+2*d-o) (e5:0≤ -m∨0≤ -1+m)
 (e9:0≤ yy+g-rA) (f3:0≤ y) (f4:0≤ -2-uu+rB∨0≤ uu-rB)
 (f6:0≤ -k-2*i∨0≤ -2+k+2*i) (gradeone:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*v+4*yy) (gradezero:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+4*yy-R+2*v+P)
 (h:0≤ i-b) (h0:0≤ yy+v-g+xr-yr+zz+rC) (h1:0≤ rB)
 (j:0≤ a-z) (j1:0≤ -i∨0≤ -1+i) (j4:0≤ b)
 (j8:0≤ -g∨0≤ -1+g) (k6:0≤ -yr-rC) (l0:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g)
 (n:0≤ yy) (n9:0≤ -H∨0≤ -1+H) (p:0≤ k+3*i+T)
 (p7:0≤ rC) (q:0≤ 1+yy+v-g) (q8:0≤ -1-R+g∨0≤ R-g)
 (r:0≤ -a+o+yy-R+g-zz) (s2:0≤ s) (s3:0≤ 1+4*R-e+π₀)
 (targetBad:83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v≤ -1) (u:0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m) (w:0≤ -2*d+o)
 (x:0≤ -d+P):False:=by
 rcases d6 with d6|d6;{rcases f4 with f4|f4;{rcases c with c|c|c;{linarith only[J,K,L,M,N,U,V,b1,b9,c,d4,d6,e0,e2,f4,h,p,r,s3,targetBad,u,x]};{linarith only[J,K,L,M,N,U,V,a1,b1,b9,c,d4,d6,e0,e2,f4,h,p,r,s3,targetBad,u,x]};{linarith only[J,K,L,N,U,V,b0,b1,b9,c,d0,d4,d6,e0,e2,f4,h,p,r,s3,targetBad,u,x]}};{rcases e1 with e1|e1;{rcases c with c|c|c;{linarith only[F,L,Q,V,W,a0,a9,b1,b2,b7,b9,c,d4,d6,e1,e2,h,h0,j,k6,r,targetBad,u]};{rcases j8 with j8|j8;{linarith only[a9,d4,e1,e2,j8]};{linarith only[F,L,Q,V,W,a0,a1,b1,b2,b7,b9,c,d4,d6,e1,e2,h,h0,j,j8,k6,r,targetBad,u]}};{rcases j8 with j8|j8;{linarith only[a9,d4,e1,e2,j8]};{linarith only[A,F,L,Q,V,W,a0,b1,b2,b7,b9,c,d0,d4,d6,e1,e2,h,h0,j,j8,k6,r,targetBad,u]}}};{rcases l0 with l0|l0;{rcases j1 with j1|j1;{rcases c with c|c|c;{rcases c4 with c4|c4;{linarith only[B,M,Q,V,a0,a8,c,c3,c4,c7,c9,d2,d4,e1,e9,f4,gradezero,h,j,j1,l0,n,r,targetBad,u,w]};{linarith only[B,M,Q,V,a0,a8,c,c3,c4,c9,d2,d4,e1,e9,f4,gradezero,h,j,j1,n,r,targetBad,u,w]}};{rcases q8 with q8|q8;{rcases n9 with n9|n9;{linarith only[K,N,V,a1,a8,b1,b2,b9,c,c5,c9,d6,d9,e1,f4,h,j1,k6,l0,n9,p7,q8,r,s3,targetBad,u]};{linarith only[K,N,Q,V,a1,a8,b1,b9,c,c9,d4,d6,d9,e1,f4,h,j1,n9,q8,r,s3,targetBad,u,x]}};{linarith only[M,Q,V,a0,a1,a8,b3,c,c3,c9,d2,d4,e1,e9,f4,h,j,j1,n,q8,r,targetBad,u,x]}};{rcases j8 with j8|j8;{linarith only[L,M,V,a0,a8,b0,b2,c,c3,c9,d2,d6,e1,e9,f4,h,j,j1,j8,k6,n,p,p7,r,targetBad,u,x]};{linarith only[L,M,Q,V,a0,a8,b0,c,c3,c9,d2,d6,e1,e9,f4,h,j,j1,j8,n,p,r,targetBad,u,x]}}};{rcases c with c|c|c;{linarith only[L,Q,V,W,a0,a9,b3,c,d6,e1,gradeone,h,j,j1,l0,n,q,targetBad,u]};{rcases a5 with a5|a5|a5|a5|a5;{linarith only[N,Q,V,W,a1,a2,a5,a8,b1,b2,b3,b7,b9,c,d4,e1,h0,j1,k6,p7,r,targetBad,u,x]};{linarith only[Q,V,W,a1,a2,a5,a8,b2,b3,b7,c,d4,e1,h,h0,j,j1,k6,p7,r,targetBad,u,x]};{linarith only[N,Q,U,V,W,a1,a5,b2,b3,b7,c,d6,e1,h,h0,j1,k6,l0,p,p7,r,s3,targetBad,u,x]};{linarith only[N,Q,U,V,W,a1,a5,a9,b1,b2,b3,b7,c,c5,d6,e1,h,h0,j1,k6,p,r,s3,targetBad,u]};{linarith only[L,Q,V,W,a0,a1,a5,c,c3,d2,d6,e1,e9,h,j,j1,l0,n,targetBad,w,x]}};{rcases c1 with c1|c1|c1;{linarith only[L,N,Q,V,W,b0,c,c1,c3,d2,d6,e1,e9,j,j1,l0,n,p,targetBad,w,x]};{rcases a5 with a5|a5|a5|a5|a5;{linarith only[L,N,Q,V,W,a5,b0,c,c3,d2,d6,e1,e9,j,j1,l0,n,p,targetBad,w,x]};{linarith only[a5,c1]};{linarith only[N,U,V,W,a2,a5,a8,b0,b2,b3,b7,c,d4,d6,e1,h,h0,j1,k6,l0,p7,r,s3,targetBad,u,x]};{linarith only[L,N,U,V,W,a5,b0,b2,b4,b7,c,c1,d6,e1,h,h0,j1,k6,l0,p7,r,targetBad,u,w,x]};{linarith only[L,N,V,W,a5,b0,b2,b3,b7,c,c1,d4,d6,e1,h,h0,j1,k6,l0,p7,r,targetBad,u,x]}};{linarith only[L,N,V,W,b0,b2,b3,b7,c,c1,d4,d6,e1,h,h0,j,j1,k6,l0,p7,r,targetBad,u,x]}}}};{rcases f6 with f6|f6;{rcases c with c|c|c;{rcases n9 with n9|n9;{linarith only[M,V,a0,a7,a8,c,c3,c9,d2,e1,e9,f4,gradeone,h,j,l0,n,n9,r,targetBad,w]};{rcases c4 with c4|c4;{linarith only[B,M,V,a0,a7,a8,c,c4,c7,c9,d4,e1,f4,h,j,n,n9,q,r,targetBad,u,w,x]};{linarith only[B,M,Q,W,a0,a7,a8,b3,c,c3,c4,c9,d2,e1,e9,f4,f6,h,j,n,n9,r,targetBad,u,w,x]}}};{rcases q8 with q8|q8;{rcases n9 with n9|n9;{rcases a5 with a5|a5|a5|a5|a5;{linarith only[N,Q,U,V,a1,a5,a8,b2,b7,c,c9,d6,e1,f4,f6,h0,k6,l0,n9,q8,r,s3,targetBad,u,w,x]};{linarith only[Q,U,a5,d0,e1,f6,q8,u,w]};{linarith only[U,V,a5,d6,f6,l0,n9,s3,u]};{linarith only[Q,U,V,a5,d6,e1,f6,l0,n9,q8,s3,u,w]};{linarith only[Q,U,V,W,a0,a1,a5,a8,b3,c,c3,c9,d2,d4,d6,e1,e9,f4,f6,h,j,l0,n,n9,q8,r,s3,targetBad,u,w,x]}};{linarith only[K,N,Q,V,W,a1,a7,a8,b1,b9,c,c9,d6,d9,e1,f4,h,n9,q8,r,s3,targetBad,u,x]}};{linarith only[M,V,a0,a1,a7,a8,b3,c,c3,c9,d2,d4,e1,e9,f4,h,j,n,q8,r,targetBad,u,x]}};{rcases j1 with j1|j1;{linarith only[F,Q,V,a0,a8,b0,b3,c,c9,e1,f4,f6,h,j,j1,p,r,targetBad,u,x]};{rcases c1 with c1|c1|c1;{linarith only[V,W,a0,b0,c,c1,c3,d2,d4,e1,e9,f6,j,j1,l0,n,p,targetBad,u,w,x]};{rcases a5 with a5|a5|a5|a5|a5;{linarith only[N,V,W,a5,b0,c,c1,c3,d2,d4,e1,e9,f6,j1,l0,n,p,targetBad,u,w,x]};{linarith only[a5,c1]};{linarith only[U,V,W,a5,d6,f6,j1,l0,s3,u]};{linarith only[a5,f6,j1]};{linarith only[V,W,a5,c1,d4,f6,j1,l0,u]}};{linarith only[c1,d4,f6]}}}};{rcases c with c|c|c;{linarith only[L,M,V,a0,a9,c,c5,d4,d6,e1,f3,f6,h,j,n,q,targetBad,u,w]};{linarith only[L,N,Q,U,V,a1,a9,b1,b3,b9,c,d0,d6,e1,f6,h,n,q,targetBad,u,x]};{linarith only[L,N,Q,U,V,a0,a9,b0,c,c5,d0,d6,e1,f3,f6,h,n,q,targetBad,u,w]}}}}}};{rcases l0 with l0|l0;{rcases f4 with f4|f4;{linarith only[J,L,M,U,d6,e0,f4,u]};{rcases c4 with c4|c4;{rcases q8 with q8|q8;{rcases c with c|c|c;{linarith only[F,M,Q,V,W,b1,b2,b7,b9,c,c4,d4,e2,h,h0,j,k6,p,q8,r,targetBad,u]};{rcases j8 with j8|j8;{linarith only[B,F,L,N,Q,U,V,W,a1,b2,b7,c,c3,c7,d2,d6,e2,e9,h,j8,k6,l0,n,p7,q8,s3,targetBad,u]};{linarith only[B,F,N,Q,U,a1,a4,b1,b9,c,c3,c4,c7,d0,d2,d4,e2,e9,h,j,j8,n,p,targetBad,u]}};{rcases c1 with c1|c1|c1;{rcases n9 with n9|n9;{linarith only[A,L,U,V,hx62,b0,b1,b2,b4,b7,b9,c,c1,c4,d0,d6,h0,j,k6,n9,p,q8,r,targetBad,u]};{linarith only[A,B,M,hx62,b0,b1,b3,b9,c,c1,c4,c7,d0,d4,e2,j,l0,n,n9,p,q,targetBad,u]}};{rcases n9 with n9|n9;{rcases e5 with e5|e5;{linarith only[L,U,V,W,a4,b0,b2,c,c1,c4,c7,d6,e2,e5,gradeone,h,h0,j,k6,l0,n9,r,s3,targetBad,u]};{linarith only[B,L,U,V,W,a4,b0,b2,b7,c,c1,c4,c7,d6,e2,e5,gradeone,h,h0,j,k6,l0,n9,p7,r,targetBad,u]}};{linarith only[A,L,M,N,V,W,b0,b2,c,c1,c4,c7,d0,d6,e2,h,h0,k6,l0,n9,p,r,targetBad,u,x]}};{linarith only[A,B,L,U,V,W,a4,b0,b2,c,c1,c4,c7,d0,d4,d6,e2,gradeone,h,h0,j,k6,l0,n,q,r,targetBad,u,w,x]}}};{rcases c with c|c|c;{rcases e1 with e1|e1;{linarith only[a0,d4,e1,e2,h,j4,q8,u]};{linarith only[B,Q,a0,b3,c,c3,c4,c7,d2,d4,e1,e9,gradezero,h,j,j4,l0,n,p,q8,targetBad,u]}};{rcases e1 with e1|e1;{linarith only[a1,a9,c,d4,e1,e2,q8,s2]};{linarith only[B,Q,a0,a1,b3,c,c3,c4,c7,d2,d4,e1,e9,gradezero,h,j,j4,l0,n,p,q8,targetBad,u]}};{rcases e1 with e1|e1;{linarith only[M,a0,d4,e1,e2,q8,u]};{rcases n9 with n9|n9;{linarith only[B,Q,V,a0,a2,a8,b0,b2,b3,b7,c,c3,c4,c7,d2,d4,e1,e9,gradezero,h,j,j4,k6,l0,n,n9,p,p7,q8,targetBad,u,w,x]};{linarith only[B,L,Q,V,W,a0,b0,b3,c,c3,c4,c7,d2,d4,d6,d9,e1,e9,gradezero,h,j,j4,l0,n,n9,p,q,q8,targetBad,u,w,x]}}}}};{rcases e1 with e1|e1;{rcases E with E|E|E;{linarith only[E,U,a0,b1,b9,e1,e2]};{linarith only[E,U,a0,b1,b9,d0,e1]};{rcases j8 with j8|j8;{linarith only[a9,d4,e1,e2,j8]};{rcases c with c|c|c;{linarith only[B,Q,W,a0,a8,b1,b7,b9,c,c4,c9,d4,e1,e2,f4,gradeone,h,h0,j,j8,k6,r,targetBad,u]};{linarith only[B,L,Q,U,W,hx62,a0,a1,a9,b1,b7,b9,c,c4,d6,e1,e2,h,h0,j,j8,k6,r,targetBad,u]};{linarith only[E,L,Q,U,V,W,hx62,a0,b1,b2,b7,b9,c,d6,e1,e2,h,h0,j,j8,k6,p7,r,targetBad,u]}}}};{rcases c with c|c|c;{linarith only[B,M,Q,a0,a8,a9,c,c3,c4,c9,d2,d4,e1,e9,f4,gradeone,h,j,n,r,targetBad,u,w]};{rcases q8 with q8|q8;{rcases e5 with e5|e5;{linarith only[B,N,U,W,a1,a7,a8,c,c4,c9,d6,e1,e5,f4,gradeone,h,l0,n,q,q8,r,s3,targetBad,u,w]};{linarith only[M,N,Q,V,W,a1,a2,a8,b1,b2,b3,b7,b9,c,e1,e5,h,h0,k6,p7,r,targetBad,u,x]}};{linarith only[B,F,M,Q,a0,a1,a2,a8,a9,b3,c,c3,c4,d2,d4,e1,e9,h,j,n,q8,targetBad,u,w]}};{rcases E with E|E|E;{linarith only[A,E,Q,U,V,a8,b0,b2,b3,c,c9,d9,f4,h,j,k6,l0,p,p7,r,targetBad,u,x]};{rcases j1 with j1|j1;{linarith only[A,E,Q,V,a0,a2,a8,b0,b2,c,c4,c9,d0,f4,gradezero,h,j,j1,n,q,r,targetBad,u]};{rcases c1 with c1|c1|c1;{linarith only[V,W,a0,a2,a8,b0,b2,c,c1,c3,d2,d4,e1,e9,j,j1,k6,l0,n,p7,targetBad,u,w,x]};{rcases e5 with e5|e5;{linarith only[B,E,N,U,W,a2,a8,b0,c,c1,c4,c9,d6,e1,e5,f4,h,j1,l0,r,s3,targetBad,u,x]};{linarith only[E,N,V,W,a2,a8,b0,b2,c,c1,c9,e1,e5,f4,h,j1,k6,l0,p7,r,targetBad,u,x]}};{linarith only[E,U,V,W,a0,a2,a8,b0,b2,c,c1,c4,c9,d0,e1,f4,h,j,l0,r,targetBad,u,x]}}};{linarith only[A,E,Q,U,V,a0,a2,a8,b2,c,c4,c9,d0,e1,e2,f4,h,j,r,targetBad,u,x]}}}}}};{rcases c with c|c|c;{rcases f4 with f4|f4;{linarith only[J,L,M,U,d6,e0,f4,u]};{rcases e1 with e1|e1;{linarith only[Q,V,W,hx62,a0,a8,a9,b1,b2,b7,b9,c,c9,d4,e1,e2,f4,h,h0,j,k6,r,targetBad,u]};{rcases c4 with c4|c4;{rcases n9 with n9|n9;{linarith only[B,M,Q,V,a0,a8,b2,b3,b7,c,c7,c9,d4,e1,f4,h,h0,j,k6,l0,n9,r,targetBad,u,x]};{linarith only[B,K,M,Q,V,a0,a8,c,c4,c7,c9,d4,e1,f4,h,j,n,n9,q,r,targetBad,u,x]}};{linarith only[B,M,Q,a0,a8,a9,b3,c,c3,c4,c9,d2,d4,e1,e9,f4,h,j,n,r,targetBad,u,w,x]}}}};{rcases c1 with c1|c1|c1;{rcases e1 with e1|e1;{linarith only[Q,V,W,hx62,a0,a1,a9,b1,b2,b7,b9,c,c1,d4,e1,e2,h0,j,k6,p,r,targetBad,u]};{rcases q8 with q8|q8;{linarith only[N,Q,U,V,W,a1,b2,b7,c,c1,d6,d9,e1,h0,k6,p,p7,q8,r,s3,targetBad,u,w,x]};{linarith only[F,M,Q,V,a1,b3,c,c1,c3,d2,d4,e1,e9,j,n,p,q8,targetBad,w]}}};{rcases e1 with e1|e1;{linarith only[U,b1,b9,c1,d0,e1,e2]};{rcases n9 with n9|n9;{linarith only[N,U,V,a1,a2,a8,b2,b3,b7,c,c1,d0,d6,e1,h,h0,k6,l0,n9,p7,r,s3,targetBad,u,x]};{linarith only[F,M,N,Q,V,W,a1,a2,a8,b2,c,c1,c3,d2,d6,d9,e1,e9,h,k6,n,n9,p7,s3,targetBad,u,w]}}};{linarith only[F,N,U,V,a0,a1,a2,a8,b1,b2,b9,c,c1,c3,d0,d2,d6,e2,e9,h,k6,n,p7,s3,targetBad,u]}};{rcases E with E|E|E;{linarith only[A,E,U,V,hx62,a0,a2,a8,b0,b2,b3,b7,c,d4,d9,h,h0,j,k6,l0,p,r,targetBad,u]};{rcases c1 with c1|c1|c1;{rcases f4 with f4|f4;{linarith only[J,L,M,U,d6,e0,f4,u]};{rcases f6 with f6|f6;{linarith only[E,Q,V,hx62,a0,a8,b0,b2,c,c1,c9,f4,f6,gradezero,j,k6,p,p7,r,targetBad,u]};{linarith only[A,E,M,V,a0,a8,b0,b2,c,c1,c9,d0,f4,f6,j,k6,n,p,p7,q,r,targetBad,u,x]}}};{rcases f4 with f4|f4;{linarith only[J,L,M,U,d6,e0,f4,u]};{rcases j1 with j1|j1;{linarith only[A,E,M,N,Q,V,a0,a8,b0,b1,b2,b9,c,c1,c9,d0,f4,h,h1,j,j1,k6,n,p,p7,q,r,targetBad,u,x]};{rcases f6 with f6|f6;{linarith only[U,V,W,b2,c1,d6,f6,j1,k6,l0,p7,s3,u]};{linarith only[E,N,V,W,hx62,a8,b0,b2,c,c1,c9,f4,f6,h,h1,j1,k6,l0,p7,r,targetBad]}}}};{linarith only[E,L,U,V,a0,a9,b0,b1,b4,b9,c,c1,c5,d0,d6,h,j,n,q,targetBad,u]}};{linarith only[E,L,Q,U,V,a0,a9,b1,b4,b9,c,c5,d0,d6,e2,h,j,n,q,targetBad,u]}}}}

private theorem branch62r_33 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (A:0≤ a+2*d-i+e-m+4*g₁) (B:0≤ -l-2*a+o-4*R+2*g-2*yr) (E:0≤ -e∨0≤ -g₁∧0≤ 2*d-o∨0≤ -1+g₁∧0≤ -1-2*d+o)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P) (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m) (J:0≤ a-o+2*R-T-2*g+uu)
 (K:0≤ 1+yy+v-g+zz) (L:0≤ 1+4*T+π₀) (M:0≤ i)
 (N:0≤ 1-z) (Q:0≤ k+2*i-m) (S:0≤ -e∨0≤ -g∧0≤ -y∨0≤ -1+g∧0≤ -1+y)
 (U:0≤ -i+e) (V:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m) (W:0≤ 1-i-H)
 (hx62:0≤ d+P) (a0:0≤ a) (a1:0≤ zd)
 (a2:0≤ -yr+uu) (a4:0≤ H) (a5:0≤ -b∨0≤ -a∨0≤ -2+a∨0≤ 1+k∨0≤ R)
 (a7:0≤ k+2*i) (a8:0≤ -a+o-2*R+T+2*g-uu) (a9:0≤ 2*o+4*g-m)
 (b0:0≤ g₁) (b1:0≤ -a+2*o+i+y) (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (b3:0≤ g) (b4:0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁) (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b9:0≤ 1-y) (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁) (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m)
 (c2:0≤ -d∨0≤ -1+d) (c3:0≤ -yy) (c4:0≤ -xr+yr∨0≤ yr)
 (c5:0≤ 2+2*a-2*o+2*i+4*R-m-2*y+4*P) (c7:0≤ -k+2*a+4*R-4*H+2*xr) (c9:0≤ yy+v-g+zz+rB)
 (d0:0≤ 1-e) (d1:0≤ z) (d2:0≤ yy+v-g+rA)
 (d4:0≤ m) (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀) (d7:0≤ 1-rA)
 (d9:0≤ -H+e) (e0:0≤ 1-rB) (e1:0≤ -1-d∨0≤ d)
 (e2:0≤ 1+2*d-o) (e5:0≤ -m∨0≤ -1+m) (e9:0≤ yy+g-rA)
 (f0:0≤ -1-d+2*g∨0≤ d-2*g) (f3:0≤ y) (f4:0≤ -2-uu+rB∨0≤ uu-rB)
 (f6:0≤ -k-2*i∨0≤ -2+k+2*i) (gradeone:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*v+4*yy) (gradezero:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+4*yy-R+2*v+P)
 (h:0≤ i-b) (h0:0≤ yy+v-g+xr-yr+zz+rC) (h1:0≤ rB)
 (h5:0≤ -a+z∨0≤ -2+a-z) (j:0≤ a-z) (j1:0≤ -i∨0≤ -1+i)
 (j4:0≤ b) (j8:0≤ -g∨0≤ -1+g) (k6:0≤ -yr-rC)
 (l0:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g) (m4:0≤ -a-o-T-4*g₁-rB∨0≤ -2+a+o+T+4*g₁+rB) (n:0≤ yy)
 (n8:0≤ -a-z∨0≤ -2+a+z) (n9:0≤ -H∨0≤ -1+H) (p:0≤ k+3*i+T)
 (p0:0≤ -e∨0≤ -1+e) (p7:0≤ rC) (q:0≤ 1+yy+v-g)
 (q4:0≤ -4-k-2*o+2*yy-2*R+2*g+2*rA∨0≤ k+2*o-2*yy+2*R-2*g-2*rA) (q8:0≤ -1-R+g∨0≤ R-g) (r:0≤ -a+o+yy-R+g-zz)
 (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁) (s2:0≤ s) (s3:0≤ 1+4*R-e+π₀)
 (s4:0≤ rA) (targetBad:83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v≤ -1) (u:0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (w:0≤ -2*d+o) (x:0≤ -d+P):False:=by
 rcases V with V|V;{exact branch62r_32 A B E F J K L M N Q U V W hx62 a0 a1 a2 a4 a5 a7 a8 a9 b0 b1 b2 b3 b4 b7 b9 c c1 c3 c4 c5 c7 c9 d0 d2 d4 d6 d9 e0 e1 e2 e5 e9 f3 f4 f6 gradeone gradezero h h0 h1 j j1 j4 j8 k6 l0 n n9 p p7 q q8 r s2 s3 targetBad u w x};{rcases e1 with e1|e1;{rcases c with c|c|c;{linarith only[F,Q,V,W,a0,a2,a8,a9,b1,b2,b7,b9,c,d4,e1,e2,h,h0,j,k6,r,targetBad,u]};{rcases j8 with j8|j8;{linarith only[a9,d4,e1,e2,j8]};{linarith only[F,Q,V,W,a0,a1,a2,a8,a9,b1,b2,b7,b9,c,e1,e2,h,h0,j,j8,k6,r,targetBad,u]}};{rcases I with I|I|I;{linarith only[A,F,I,Q,V,hx62,a0,a2,a8,a9,b1,b2,b9,c,d0,e1,e2,j,n,q,targetBad,u]};{rcases j8 with j8|j8;{linarith only[a9,d4,e1,e2,j8]};{linarith only[A,F,I,Q,V,W,a0,a2,a8,b1,b2,b7,b9,c,d0,e1,e2,h,h0,j,j8,k6,r,targetBad,u]}};{linarith only[A,F,I,U,V,hx62,a2,a8,a9,b1,b2,b9,c,d0,e1,e2,h,j,n,q,targetBad,u]}}};{rcases c with c|c|c;{linarith only[M,Q,V,a0,a2,a8,b2,b3,c,c3,d2,d4,e1,e9,gradeone,h,j,n,targetBad,u,w]};{rcases f4 with f4|f4;{linarith only[V,a2,b2,e0,f4,u]};{rcases n8 with n8|n8;{linarith only[F,M,Q,V,a1,a8,a9,c,c3,c9,d1,d2,d4,e1,e9,f4,h,j,n,n8,r,targetBad,u,w]};{rcases a5 with a5|a5|a5|a5|a5;{rcases q8 with q8|q8;{rcases d6 with d6|d6;{rcases f6 with f6|f6;{rcases j8 with j8|j8;{linarith only[N,Q,U,V,a1,a5,a8,b2,b7,c,c3,c9,d2,d6,d9,e1,e9,f4,f6,h0,j8,k6,n,q8,r,s3,targetBad,u,x]};{linarith only[M,N,Q,V,W,a1,a5,b1,b2,b7,b9,c,e1,f6,h0,j8,k6,p,r,targetBad,u,w,x]}};{linarith only[M,N,Q,V,a1,a5,a8,a9,b1,b3,b9,c,c3,c5,c9,d2,e1,e9,f4,f6,n,r,targetBad,u]}};{rcases f6 with f6|f6;{linarith only[M,N,Q,U,V,a1,a5,a8,b2,b3,b7,c,c9,d6,d9,e1,f4,f6,h0,j,k6,n8,r,s3,targetBad,u,x]};{linarith only[M,N,Q,V,a1,a5,a8,a9,b1,b3,b9,c,c3,c5,c9,d2,e1,e9,f4,f6,n,r,targetBad,u]}}};{linarith only[M,N,Q,V,a1,a5,a7,a8,b2,b3,b7,c,c9,d0,d9,e1,f4,h0,j,k6,n8,q8,r,targetBad,u,x]}};{linarith only[a5,j,n8]};{rcases f6 with f6|f6;{rcases d6 with d6|d6;{rcases n9 with n9|n9;{linarith only[N,Q,U,V,W,a1,a5,b2,b3,b7,c,d6,e1,f6,h,h0,k6,n9,p,r,s3,targetBad,u,x]};{linarith only[N,Q,V,W,a1,a5,b2,b7,c,c3,d2,d6,d9,e1,e9,f6,h,h0,k6,n,n9,p,r,s3,targetBad,u,x]}};{linarith only[N,Q,U,V,a1,a5,b2,b7,c,d0,d6,d9,e1,e2,f6,h,h0,k6,p,r,s3,targetBad,u,x]}};{linarith only[F,N,Q,U,V,a1,a9,b1,b3,b9,c,c3,d0,d2,e1,e9,f6,h,n,p,targetBad,u]}};{rcases f6 with f6|f6;{rcases j1 with j1|j1;{rcases d6 with d6|d6;{rcases q8 with q8|q8;{linarith only[N,Q,V,a1,b1,b2,b7,b9,c,d0,d6,d9,e1,f6,h,h0,j1,k6,p,q8,r,s3,targetBad,u,x]};{linarith only[M,N,Q,V,a1,a7,b3,c,c3,d2,e1,e9,f6,h,j,j1,n,n8,p,q8,targetBad,u,x]}};{linarith only[F,N,Q,U,V,a1,b2,b3,b7,c,d6,d9,e1,f6,h,h0,j,j1,k6,n8,p,r,s3,targetBad,u]}};{linarith only[a5,f6,j1]}};{linarith only[F,N,Q,U,V,a1,a9,b1,b3,b9,c,c3,d0,d2,e1,e9,f6,h,n,p,targetBad,u]}};{linarith only[M,N,Q,V,a1,a5,a8,c,c3,c9,d2,d4,e1,e9,f4,h,j,n,n8,r,targetBad,u,w,x]}}}};{rcases f4 with f4|f4;{linarith only[V,a2,b2,e0,f4,u]};{rcases r7 with r7|r7;{rcases q4 with q4|q4;{rcases j1 with j1|j1;{linarith only[Q,b1,b9,c3,d7,e1,j1,q4,u,w]};{rcases E with E|E|E;{linarith only[E,U,j1]};{rcases n8 with n8|n8;{linarith only[A,E,Q,V,W,b2,b7,c,c3,d0,d1,d4,e9,h,h0,j,j1,k6,n,n8,p,q4,r,targetBad,u,w,x]};{rcases a5 with a5|a5|a5|a5|a5;{linarith only[A,E,N,Q,U,V,W,a2,a5,a8,b0,b2,b4,b7,c,c3,d0,d2,e9,h0,j,j1,k6,n,n8,r,targetBad,u,w,x]};{linarith only[a5,j,n8]};{rcases h5 with h5|h5;{linarith only[N,a5,h5]};{linarith only[A,E,Q,U,V,W,a2,a5,a8,b0,b2,b4,b7,c,d0,gradeone,h,h0,h5,j1,k6,n,q,r,targetBad,u,w]}};{rcases I with I|I|I;{linarith only[A,E,I,N,Q,U,V,W,a2,a8,b0,b2,b4,b7,c,c3,d0,d2,e9,h0,j,j1,k6,n,n8,r,targetBad,u,w,x]};{linarith only[A,E,I,N,U,V,W,a2,a5,a8,b0,b2,b4,b7,c,d0,h,h0,j,j1,k6,n8,r,targetBad,u,w,x]};{linarith only[A,E,I,N,U,V,W,a2,a8,b0,b2,b4,b7,c,d0,h,h0,j,j1,k6,n,n8,q,r,targetBad,u,w,x]}};{linarith only[A,E,N,Q,V,W,a2,a5,a8,b2,b7,c,c3,d0,d7,h,h0,j,j1,k6,n8,q4,r,targetBad,u,w,x]}}};{rcases h5 with h5|h5;{linarith only[E,N,Q,U,c3,d0,d7,e1,h5,q4,u]};{linarith only[A,E,U,V,a2,a8,b2,b4,c,c5,d0,d1,e1,f3,h,h5,n,p,q,targetBad,u]}}}};{rcases c1 with c1|c1|c1;{rcases j1 with j1|j1;{rcases c2 with c2|c2;{rcases e5 with e5|e5;{linarith only[M,Q,V,a0,a2,a8,b0,b2,b3,c,c1,d2,e1,e5,j,j1,n,q4,r7,targetBad,u,x]};{rcases f6 with f6|f6;{linarith only[Q,e5,f6]};{rcases m4 with m4|m4;{rcases p0 with p0|p0;{linarith only[A,F,M,Q,V,a2,a8,a9,b2,c,c1,c2,d2,f6,h1,j,m4,n,p0,q4,s4,targetBad,u]};{rcases S with S|S|S;{linarith only[S,p0]};{linarith only[Q,S,V,a2,a8,a9,b2,b4,c2,e5,j1,p0,r7,u]};{rcases E with E|E|E;{linarith only[E,p0]};{linarith only[A,E,M,S,V,a2,a8,b2,b4,c,c1,c2,c5,d0,d2,j,n,p,q4,targetBad,u]};{linarith only[A,E,M,S,V,a2,a8,b2,b4,c,c1,c5,e1,j,n,p,p0,q,r7,targetBad,u]}}}};{linarith only[M,N,Q,U,V,a8,b1,b4,b9,c,c1,c2,c5,d2,e2,f4,f6,j1,m4,n,p,q4,r7,targetBad,u]}}}};{linarith only[A,N,V,a2,a8,b0,b2,b4,c,c1,c2,c5,d0,f3,j1,n,p,q,r7,targetBad,u,w]}};{linarith only[A,U,V,a0,a2,a8,b2,b4,c,c1,c5,d2,f3,j,j1,n,p,q,q4,targetBad,u,w,x]}};{rcases I with I|I|I;{rcases c2 with c2|c2;{rcases m4 with m4|m4;{rcases S with S|S|S;{linarith only[A,F,I,M,N,Q,S,V,a2,a8,a9,b0,b2,b3,c,c1,c2,c5,d2,f3,h1,m4,n,q4,s4,targetBad,u]};{linarith only[A,I,N,Q,S,U,V,a2,a8,b0,b1,b2,b4,c,c1,c2,c5,d2,e2,f3,h1,m4,n,q4,targetBad,u,x]};{rcases E with E|E|E;{linarith only[A,E,I,M,N,S,U,V,a2,a8,b0,b2,b4,c,c1,c2,c5,d2,h1,m4,n,q4,s4,targetBad,u]};{linarith only[A,E,I,M,N,S,U,V,a2,a8,b0,b2,b4,c,c1,c2,c5,d2,n,q4,s4,targetBad,u]};{linarith only[A,E,I,M,S,V,a2,a8,b2,b4,c,c1,c5,e1,h1,j,m4,n,p,q,targetBad,u]}}};{linarith only[F,I,M,N,Q,U,V,a2,a8,b2,b4,c,c1,c2,d2,d4,e0,m4,n,q4,r7,targetBad,u]}};{rcases j1 with j1|j1;{linarith only[A,I,N,Q,V,a2,a8,b2,b4,c,c1,c2,c5,f3,j1,n,q,r7,targetBad,u,w,x]};{linarith only[A,I,N,Q,U,V,a2,a8,b2,b4,c,c1,c2,c5,f3,j1,n,q,targetBad,u,w,x]}}};{linarith only[I,M,N,Q,V,a2,a8,b0,b2,b3,c,c1,d2,e1,e2,h,n,q4,targetBad,u,x]};{linarith only[A,I,N,U,V,a2,a8,b0,b2,b4,c,c1,c5,d2,f3,h,n,q,q4,targetBad,u,w]}};{linarith only[A,N,U,V,a0,a2,a8,b0,b2,b4,c,c1,c5,d2,f3,h,n,q,q4,targetBad,u,w]}}};{rcases j8 with j8|j8;{linarith only[M,U,V,a0,a2,a8,a9,b2,b4,c,c3,c5,d2,e9,f3,h,j,j8,n,p,r7,targetBad,u,w]};{rcases f0 with f0|f0;{rcases m4 with m4|m4;{linarith only[M,U,V,a0,a2,a8,b2,b4,c,c5,d2,e9,f3,h,h1,j,m4,n,p,q,r7,targetBad,u,w]};{rcases j1 with j1|j1;{rcases c2 with c2|c2;{linarith only[M,Q,V,a0,a9,c,c2,c5,d2,e2,e9,f3,h,j,n,p,q,r7,targetBad,u]};{rcases n8 with n8|n8;{linarith only[Q,U,V,a8,a9,b4,c,c2,c5,d1,d2,e9,f3,f4,h,j,j1,m4,n,n8,p,q,targetBad,u]};{linarith only[M,U,V,a2,a8,a9,b2,b4,c,c5,f0,f3,h,j,n,n8,p,q,r7,targetBad,u,w]}}};{linarith only[Q,U,V,a0,a2,a8,a9,b2,b4,c,c5,f3,h,j,j1,j8,n,q,r7,targetBad,u,w]}}};{linarith only[Q,U,V,a0,a2,a8,a9,b2,b4,c,c5,f0,f3,h,j,j8,n,q,r7,targetBad,u,w]}}}}}}}

private theorem branch62r_34 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (A:0≤ a+2*d-i+e-m+4*g₁) (B:0≤ -l-2*a+o-4*R+2*g-2*yr) (E:0≤ -e∨0≤ -g₁∧0≤ 2*d-o∨0≤ -1+g₁∧0≤ -1-2*d+o)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P) (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m) (J:0≤ a-o+2*R-T-2*g+uu)
 (K:0≤ 1+yy+v-g+zz) (L:0≤ 1+4*T+π₀) (M:0≤ i)
 (N:0≤ 1-z) (Q:0≤ k+2*i-m) (S:0≤ -e∨0≤ -g∧0≤ -y∨0≤ -1+g∧0≤ -1+y)
 (U:0≤ -i+e) (V:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m) (W:0≤ 1-i-H)
 (hx62:0≤ d+P) (a0:0≤ a) (a1:0≤ zd)
 (a2:0≤ -yr+uu) (a3:0≤ -2*l+4*i+3*m) (a4:0≤ H)
 (a5:0≤ -b∨0≤ -a∨0≤ -2+a∨0≤ 1+k∨0≤ R) (a7:0≤ k+2*i) (a8:0≤ -a+o-2*R+T+2*g-uu)
 (a9:0≤ 2*o+4*g-m) (b0:0≤ g₁) (b1:0≤ -a+2*o+i+y)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr) (b3:0≤ g) (b4:0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (b7:0≤ k-2*a-4*R+4*H-2*xr) (b9:0≤ 1-y) (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (c0:0≤ 1+yy+v-g+xr-yr+zz) (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m) (c2:0≤ -d∨0≤ -1+d)
 (c3:0≤ -yy) (c4:0≤ -xr+yr∨0≤ yr) (c5:0≤ 2+2*a-2*o+2*i+4*R-m-2*y+4*P)
 (c7:0≤ -k+2*a+4*R-4*H+2*xr) (c9:0≤ yy+v-g+zz+rB) (d0:0≤ 1-e)
 (d1:0≤ z) (d2:0≤ yy+v-g+rA) (d4:0≤ m)
 (d5:0≤ -d+4*z-P∨0≤ -2+d-4*z+P) (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀) (d7:0≤ 1-rA)
 (d9:0≤ -H+e) (e0:0≤ 1-rB) (e1:0≤ -1-d∨0≤ d)
 (e2:0≤ 1+2*d-o) (e5:0≤ -m∨0≤ -1+m) (e9:0≤ yy+g-rA)
 (f0:0≤ -1-d+2*g∨0≤ d-2*g) (f3:0≤ y) (f4:0≤ -2-uu+rB∨0≤ uu-rB)
 (f6:0≤ -k-2*i∨0≤ -2+k+2*i) (g8:0≤ -k-2*o-4*i-2*R∨0≤ -4+k+2*o+4*i+2*R) (gradeone:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*v+4*yy)
 (gradezero:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+4*yy-R+2*v+P) (h:0≤ i-b) (h0:0≤ yy+v-g+xr-yr+zz+rC)
 (h1:0≤ rB) (h5:0≤ -a+z∨0≤ -2+a-z) (j:0≤ a-z)
 (j1:0≤ -i∨0≤ -1+i) (j4:0≤ b) (j8:0≤ -g∨0≤ -1+g)
 (k6:0≤ -yr-rC) (l0:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g) (m4:0≤ -a-o-T-4*g₁-rB∨0≤ -2+a+o+T+4*g₁+rB)
 (n:0≤ yy) (n8:0≤ -a-z∨0≤ -2+a+z) (n9:0≤ -H∨0≤ -1+H)
 (p:0≤ k+3*i+T) (p0:0≤ -e∨0≤ -1+e) (p7:0≤ rC)
 (q:0≤ 1+yy+v-g) (q4:0≤ -4-k-2*o+2*yy-2*R+2*g+2*rA∨0≤ k+2*o-2*yy+2*R-2*g-2*rA) (q5:0≤ -1-d+g∨0≤ d-g)
 (q8:0≤ -1-R+g∨0≤ R-g) (r:0≤ -a+o+yy-R+g-zz) (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁)
 (s2:0≤ s) (s3:0≤ 1+4*R-e+π₀) (s4:0≤ rA)
 (targetBad:83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v≤ -1) (u:0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m) (w:0≤ -2*d+o)
 (x:0≤ -d+P):False:=by
 rcases b4 with b4|b4;{exact branch62r_31 B E F I J K L M N Q S U W hx62 a0 a1 a2 a3 a4 a5 a8 a9 b0 b1 b2 b3 b4 b7 b9 c c0 c1 c2 c3 c4 c5 c7 c9 d0 d2 d4 d5 d6 d7 d9 e0 e1 e2 e5 e9 f0 f3 f4 f6 g8 gradeone gradezero h h0 h1 j j1 j8 k6 l0 m4 n n9 p q q4 q5 q8 r r7 s2 s3 s4 targetBad u w x};{exact branch62r_33 A B E F I J K L M N Q S U V W hx62 a0 a1 a2 a4 a5 a7 a8 a9 b0 b1 b2 b3 b4 b7 b9 c c1 c2 c3 c4 c5 c7 c9 d0 d1 d2 d4 d6 d7 d9 e0 e1 e2 e5 e9 f0 f3 f4 f6 gradeone gradezero h h0 h1 h5 j j1 j4 j8 k6 l0 m4 n n8 n9 p p0 p7 q q4 q8 r r7 s2 s3 s4 targetBad u w x}

private theorem branch62r_35 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (A:0≤ a+2*d-i+e-m+4*g₁) (B:0≤ -l-2*a+o-4*R+2*g-2*yr) (C:0≤ yr-uu∨0≤ yr-zz)
 (E:0≤ -e∨0≤ -g₁∧0≤ 2*d-o∨0≤ -1+g₁∧0≤ -1-2*d+o) (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P) (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (J:0≤ a-o+2*R-T-2*g+uu) (K:0≤ 1+yy+v-g+zz) (L:0≤ 1+4*T+π₀)
 (M:0≤ i) (N:0≤ 1-z) (Q:0≤ k+2*i-m)
 (S:0≤ -e∨0≤ -g∧0≤ -y∨0≤ -1+g∧0≤ -1+y) (U:0≤ -i+e) (V:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (W:0≤ 1-i-H) (hx62:0≤ d+P) (a0:0≤ a)
 (a1:0≤ zd) (a2:0≤ -yr+uu) (a3:0≤ -2*l+4*i+3*m)
 (a4:0≤ H) (a5:0≤ -b∨0≤ -a∨0≤ -2+a∨0≤ 1+k∨0≤ R) (a7:0≤ k+2*i)
 (a8:0≤ -a+o-2*R+T+2*g-uu) (a9:0≤ 2*o+4*g-m) (b0:0≤ g₁)
 (b1:0≤ -a+2*o+i+y) (b2:0≤ l+2*a-o+4*R-2*g+2*yr) (b3:0≤ g)
 (b4:0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁) (b7:0≤ k-2*a-4*R+4*H-2*xr) (b8:0≤ 2*a+2*i+4*R+m)
 (b9:0≤ 1-y) (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁) (c0:0≤ 1+yy+v-g+xr-yr+zz)
 (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m) (c2:0≤ -d∨0≤ -1+d) (c3:0≤ -yy)
 (c4:0≤ -xr+yr∨0≤ yr) (c5:0≤ 2+2*a-2*o+2*i+4*R-m-2*y+4*P) (c7:0≤ -k+2*a+4*R-4*H+2*xr)
 (c8:0≤ a-o-yy+R-g+zz) (c9:0≤ yy+v-g+zz+rB) (d0:0≤ 1-e)
 (d1:0≤ z) (d2:0≤ yy+v-g+rA) (d4:0≤ m)
 (d5:0≤ -d+4*z-P∨0≤ -2+d-4*z+P) (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀) (d7:0≤ 1-rA)
 (d9:0≤ -H+e) (e0:0≤ 1-rB) (e1:0≤ -1-d∨0≤ d)
 (e2:0≤ 1+2*d-o) (e5:0≤ -m∨0≤ -1+m) (e6:0≤ -k+3*yy+g+rA∨0≤ -2+k-3*yy-g-rA)
 (e9:0≤ yy+g-rA) (f0:0≤ -1-d+2*g∨0≤ d-2*g) (f3:0≤ y)
 (f4:0≤ -2-uu+rB∨0≤ uu-rB) (f5:0≤ -zz∨0≤ -1+zz) (f6:0≤ -k-2*i∨0≤ -2+k+2*i)
 (g1:0≤ -g₁∨0≤ -1+g₁) (g8:0≤ -k-2*o-4*i-2*R∨0≤ -4+k+2*o+4*i+2*R) (gradeone:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*v+4*yy)
 (gradezero:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+4*yy-R+2*v+P) (h:0≤ i-b) (h0:0≤ yy+v-g+xr-yr+zz+rC)
 (h1:0≤ rB) (h3:0≤ -4-k+2*o+2*R∨0≤ k-2*o-2*R) (h5:0≤ -a+z∨0≤ -2+a-z)
 (j:0≤ a-z) (j1:0≤ -i∨0≤ -1+i) (j4:0≤ b)
 (j8:0≤ -g∨0≤ -1+g) (k6:0≤ -yr-rC) (l0:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g)
 (m4:0≤ -a-o-T-4*g₁-rB∨0≤ -2+a+o+T+4*g₁+rB) (m6:0≤ -4-k+2*z+2*rB∨0≤ k-2*z-2*rB) (n:0≤ yy)
 (n8:0≤ -a-z∨0≤ -2+a+z) (n9:0≤ -H∨0≤ -1+H) (p:0≤ k+3*i+T)
 (p0:0≤ -e∨0≤ -1+e) (p7:0≤ rC) (q:0≤ 1+yy+v-g)
 (q4:0≤ -4-k-2*o+2*yy-2*R+2*g+2*rA∨0≤ k+2*o-2*yy+2*R-2*g-2*rA) (q5:0≤ -1-d+g∨0≤ d-g) (q8:0≤ -1-R+g∨0≤ R-g)
 (r:0≤ -a+o+yy-R+g-zz) (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁) (s2:0≤ s)
 (s3:0≤ 1+4*R-e+π₀) (s4:0≤ rA) (targetBad:83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v≤ -1)
 (u:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m) (w:0≤ -2*d+o) (x:0≤ -d+P):False:=by
 rcases u with u|u;{exact branch62r_30 A B C E F I J K L M N Q U V W hx62 a0 a1 a2 a3 a4 a5 a7 a8 a9 b0 b1 b2 b3 b7 b8 b9 c c0 c1 c2 c3 c4 c5 c7 c8 c9 d0 d1 d2 d4 d6 d7 d9 e0 e1 e2 e5 e6 e9 f0 f3 f4 f5 f6 g1 gradeone gradezero h h0 h1 h3 h5 j j1 j8 k6 l0 m4 m6 n n8 n9 p p7 q q8 r r7 s2 s3 targetBad u w x};{exact branch62r_34 A B E F I J K L M N Q S U V W hx62 a0 a1 a2 a3 a4 a5 a7 a8 a9 b0 b1 b2 b3 b4 b7 b9 c c0 c1 c2 c3 c4 c5 c7 c9 d0 d1 d2 d4 d5 d6 d7 d9 e0 e1 e2 e5 e9 f0 f3 f4 f6 g8 gradeone gradezero h h0 h1 h5 j j1 j4 j8 k6 l0 m4 n n8 n9 p p0 p7 q q4 q5 q8 r r7 s2 s3 s4 targetBad u w x}

private theorem branch62r_36 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (A:0≤ a+2*d-i+e-m+4*g₁) (B:0≤ -l-2*a+o-4*R+2*g-2*yr) (C:0≤ yr-uu∨0≤ yr-zz)
 (E:0≤ -e∨0≤ -g₁∧0≤ 2*d-o∨0≤ -1+g₁∧0≤ -1-2*d+o) (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P) (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (J:0≤ a-o+2*R-T-2*g+uu) (K:0≤ 1+yy+v-g+zz) (L:0≤ 1+4*T+π₀)
 (M:0≤ i) (N:0≤ 1-z) (Q:0≤ k+2*i-m)
 (S:0≤ -e∨0≤ -g∧0≤ -y∨0≤ -1+g∧0≤ -1+y) (U:0≤ -i+e) (V:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (W:0≤ 1-i-H) (hx62:0≤ d+P) (a0:0≤ a)
 (a1:0≤ zd) (a2:0≤ -yr+uu) (a3:0≤ -2*l+4*i+3*m)
 (a4:0≤ H) (a5:0≤ -b∨0≤ -a∨0≤ -2+a∨0≤ 1+k∨0≤ R) (a7:0≤ k+2*i)
 (a8:0≤ -a+o-2*R+T+2*g-uu) (a9:0≤ 2*o+4*g-m) (b0:0≤ g₁)
 (b1:0≤ -a+2*o+i+y) (b2:0≤ l+2*a-o+4*R-2*g+2*yr) (b3:0≤ g)
 (b4:0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁) (b7:0≤ k-2*a-4*R+4*H-2*xr) (b8:0≤ 2*a+2*i+4*R+m)
 (b9:0≤ 1-y) (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁) (c0:0≤ 1+yy+v-g+xr-yr+zz)
 (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m) (c2:0≤ -d∨0≤ -1+d) (c3:0≤ -yy)
 (c4:0≤ -xr+yr∨0≤ yr) (c5:0≤ 2+2*a-2*o+2*i+4*R-m-2*y+4*P) (c7:0≤ -k+2*a+4*R-4*H+2*xr)
 (c8:0≤ a-o-yy+R-g+zz) (c9:0≤ yy+v-g+zz+rB) (d0:0≤ 1-e)
 (d1:0≤ z) (d2:0≤ yy+v-g+rA) (d4:0≤ m)
 (d5:0≤ -d+4*z-P∨0≤ -2+d-4*z+P) (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀) (d7:0≤ 1-rA)
 (d9:0≤ -H+e) (e0:0≤ 1-rB) (e1:0≤ -1-d∨0≤ d)
 (e2:0≤ 1+2*d-o) (e5:0≤ -m∨0≤ -1+m) (e6:0≤ -k+3*yy+g+rA∨0≤ -2+k-3*yy-g-rA)
 (e9:0≤ yy+g-rA∨0≤ -2-yy-g+rA) (f0:0≤ -1-d+2*g∨0≤ d-2*g) (f3:0≤ y)
 (f4:0≤ -2-uu+rB∨0≤ uu-rB) (f5:0≤ -zz∨0≤ -1+zz) (f6:0≤ -k-2*i∨0≤ -2+k+2*i)
 (g1:0≤ -g₁∨0≤ -1+g₁) (g8:0≤ -k-2*o-4*i-2*R∨0≤ -4+k+2*o+4*i+2*R) (gradeone:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*v+4*yy)
 (gradezero:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+4*yy-R+2*v+P) (h:0≤ i-b) (h0:0≤ yy+v-g+xr-yr+zz+rC)
 (h1:0≤ rB) (h3:0≤ -4-k+2*o+2*R∨0≤ k-2*o-2*R) (h5:0≤ -a+z∨0≤ -2+a-z)
 (j:0≤ a-z) (j1:0≤ -i∨0≤ -1+i) (j4:0≤ b)
 (j8:0≤ -g∨0≤ -1+g) (k6:0≤ -yr-rC) (l0:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g)
 (m4:0≤ -a-o-T-4*g₁-rB∨0≤ -2+a+o+T+4*g₁+rB) (m6:0≤ -4-k+2*z+2*rB∨0≤ k-2*z-2*rB) (n:0≤ yy)
 (n8:0≤ -a-z∨0≤ -2+a+z) (n9:0≤ -H∨0≤ -1+H) (p:0≤ k+3*i+T)
 (p0:0≤ -e∨0≤ -1+e) (p7:0≤ rC) (q:0≤ 1+yy+v-g)
 (q4:0≤ -4-k-2*o+2*yy-2*R+2*g+2*rA∨0≤ k+2*o-2*yy+2*R-2*g-2*rA) (q5:0≤ -1-d+g∨0≤ d-g) (q8:0≤ -1-R+g∨0≤ R-g)
 (r:0≤ -a+o+yy-R+g-zz) (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁) (s2:0≤ s)
 (s3:0≤ 1+4*R-e+π₀) (s4:0≤ rA) (targetBad:83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v≤ -1)
 (u:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m) (w:0≤ -2*d+o) (x:0≤ -d+P):False:=by
 rcases e9 with e9|e9;{exact branch62r_35 A B C E F I J K L M N Q S U V W hx62 a0 a1 a2 a3 a4 a5 a7 a8 a9 b0 b1 b2 b3 b4 b7 b8 b9 c c0 c1 c2 c3 c4 c5 c7 c8 c9 d0 d1 d2 d4 d5 d6 d7 d9 e0 e1 e2 e5 e6 e9 f0 f3 f4 f5 f6 g1 g8 gradeone gradezero h h0 h1 h3 h5 j j1 j4 j8 k6 l0 m4 m6 n n8 n9 p p0 p7 q q4 q5 q8 r r7 s2 s3 s4 targetBad u w x};{linarith only[b3,d7,e9,n]}

private theorem branch62r_37 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (A:0≤ a+2*d-i+e-m+4*g₁) (B:0≤ -l-2*a+o-4*R+2*g-2*yr) (C:0≤ yr-uu∨0≤ yr-zz)
 (E:0≤ -e∨0≤ -g₁∧0≤ 2*d-o∨0≤ -1+g₁∧0≤ -1-2*d+o) (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P) (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (J:0≤ a-o+2*R-T-2*g+uu) (K:0≤ 1+yy+v-g+zz) (L:0≤ 1+4*T+π₀)
 (M:0≤ i) (N:0≤ 1-z) (Q:0≤ k+2*i-m)
 (S:0≤ -e∨0≤ -g∧0≤ -y∨0≤ -1+g∧0≤ -1+y) (U:0≤ -i+e) (V:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (W:0≤ 1-i-H) (hx62:0≤ d+P) (a0:0≤ a)
 (a1:0≤ zd) (a2:0≤ uu-zz∨0≤ -yr+uu) (a3:0≤ -2*l+4*i+3*m)
 (a4:0≤ H) (a5:0≤ -b∨0≤ -a∨0≤ -2+a∨0≤ 1+k∨0≤ R) (a7:0≤ k+2*i)
 (a8:0≤ -a+o-2*R+T+2*g-uu) (a9:0≤ 2*o+4*g-m) (b0:0≤ g₁)
 (b1:0≤ -a+2*o+i+y) (b2:0≤ l+2*a-o+4*R-2*g+2*yr) (b3:0≤ g)
 (b4:0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁) (b7:0≤ k-2*a-4*R+4*H-2*xr) (b8:0≤ 2*a+2*i+4*R+m)
 (b9:0≤ 1-y) (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁) (c0:0≤ 1+yy+v-g+xr-yr+zz)
 (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m) (c2:0≤ -d∨0≤ -1+d) (c3:0≤ -yy)
 (c4:0≤ -xr+yr∨0≤ yr) (c5:0≤ 2+2*a-2*o+2*i+4*R-m-2*y+4*P) (c7:0≤ -k+2*a+4*R-4*H+2*xr)
 (c8:0≤ a-o-yy+R-g+zz) (c9:0≤ yy+v-g+zz+rB) (d0:0≤ 1-e)
 (d1:0≤ z) (d2:0≤ yy+v-g+rA) (d4:0≤ m)
 (d5:0≤ -d+4*z-P∨0≤ -2+d-4*z+P) (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀) (d7:0≤ 1-rA)
 (d9:0≤ -H+e) (e0:0≤ 1-rB) (e1:0≤ -1-d∨0≤ d)
 (e2:0≤ 1+2*d-o) (e5:0≤ -m∨0≤ -1+m) (e6:0≤ -k+3*yy+g+rA∨0≤ -2+k-3*yy-g-rA)
 (e9:0≤ yy+g-rA∨0≤ -2-yy-g+rA) (f0:0≤ -1-d+2*g∨0≤ d-2*g) (f3:0≤ y)
 (f4:0≤ -2-uu+rB∨0≤ uu-rB) (f5:0≤ -zz∨0≤ -1+zz) (f6:0≤ -k-2*i∨0≤ -2+k+2*i)
 (g1:0≤ -g₁∨0≤ -1+g₁) (g8:0≤ -k-2*o-4*i-2*R∨0≤ -4+k+2*o+4*i+2*R) (gradeone:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*v+4*yy)
 (gradezero:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+4*yy-R+2*v+P) (h:0≤ i-b) (h0:0≤ yy+v-g+xr-yr+zz+rC)
 (h1:0≤ rB) (h3:0≤ -4-k+2*o+2*R∨0≤ k-2*o-2*R) (h5:0≤ -a+z∨0≤ -2+a-z)
 (j:0≤ a-z) (j1:0≤ -i∨0≤ -1+i) (j4:0≤ b)
 (j8:0≤ -g∨0≤ -1+g) (k6:0≤ -yr-rC) (l0:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g)
 (m4:0≤ -a-o-T-4*g₁-rB∨0≤ -2+a+o+T+4*g₁+rB) (m6:0≤ -4-k+2*z+2*rB∨0≤ k-2*z-2*rB) (n:0≤ yy)
 (n8:0≤ -a-z∨0≤ -2+a+z) (n9:0≤ -H∨0≤ -1+H) (p:0≤ k+3*i+T)
 (p0:0≤ -e∨0≤ -1+e) (p7:0≤ rC) (q:0≤ 1+yy+v-g)
 (q4:0≤ -4-k-2*o+2*yy-2*R+2*g+2*rA∨0≤ k+2*o-2*yy+2*R-2*g-2*rA) (q5:0≤ -1-d+g∨0≤ d-g) (q8:0≤ -1-R+g∨0≤ R-g)
 (r:0≤ -a+o+yy-R+g-zz) (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁) (s2:0≤ s)
 (s3:0≤ 1+4*R-e+π₀) (s4:0≤ rA) (targetBad:83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v≤ -1)
 (u:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m) (w:0≤ -2*d+o) (x:0≤ -d+P):False:=by
 rcases a2 with a2|a2;{exact branch62r_21 A B C E F J K L M N Q S U W hx62 a0 a1 a2 a3 a5 a7 a8 a9 b0 b1 b2 b3 b7 b8 b9 c c3 c5 c8 d0 d2 d4 d6 d7 d9 e1 e2 e5 e9 f3 f6 gradeone gradezero h h0 h5 j j1 j8 k6 l0 n p p7 q q8 r s3 targetBad w x};{exact branch62r_36 A B C E F I J K L M N Q S U V W hx62 a0 a1 a2 a3 a4 a5 a7 a8 a9 b0 b1 b2 b3 b4 b7 b8 b9 c c0 c1 c2 c3 c4 c5 c7 c8 c9 d0 d1 d2 d4 d5 d6 d7 d9 e0 e1 e2 e5 e6 e9 f0 f3 f4 f5 f6 g1 g8 gradeone gradezero h h0 h1 h3 h5 j j1 j4 j8 k6 l0 m4 m6 n n8 n9 p p0 p7 q q4 q5 q8 r r7 s2 s3 s4 targetBad u w x}

private theorem branch62r_38 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (A:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁) (B:0≤ -l-2*a+o-4*R+2*g-2*yr) (C:0≤ yr-uu∨0≤ yr-zz)
 (E:0≤ -e∨0≤ -g₁∧0≤ 2*d-o∨0≤ -1+g₁∧0≤ -1-2*d+o) (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P) (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (J:0≤ a-o+2*R-T-2*g+uu) (K:0≤ 1+yy+v-g+zz) (L:0≤ 1+4*T+π₀)
 (M:0≤ i) (N:0≤ 1-z) (Q:0≤ k+2*i-m)
 (S:0≤ -e∨0≤ -g∧0≤ -y∨0≤ -1+g∧0≤ -1+y) (U:0≤ -i+e) (V:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (W:0≤ 1-i-H) (hx62:0≤ d+P) (a0:0≤ a)
 (a1:0≤ zd) (a2:0≤ uu-zz∨0≤ -yr+uu) (a3:0≤ -2*l+4*i+3*m)
 (a4:0≤ H) (a5:0≤ -b∨0≤ -a∨0≤ -2+a∨0≤ 1+k∨0≤ R) (a7:0≤ k+2*i)
 (a8:0≤ -a+o-2*R+T+2*g-uu) (a9:0≤ 2*o+4*g-m) (b0:0≤ g₁)
 (b1:0≤ -a+2*o+i+y) (b2:0≤ l+2*a-o+4*R-2*g+2*yr) (b3:0≤ g)
 (b4:0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁) (b7:0≤ k-2*a-4*R+4*H-2*xr) (b8:0≤ 2*a+2*i+4*R+m)
 (b9:0≤ 1-y) (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁) (c0:0≤ 1+yy+v-g+xr-yr+zz)
 (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m) (c2:0≤ -d∨0≤ -1+d) (c3:0≤ -yy)
 (c4:0≤ -xr+yr∨0≤ yr) (c5:0≤ 2+2*a-2*o+2*i+4*R-m-2*y+4*P) (c7:0≤ -k+2*a+4*R-4*H+2*xr)
 (c8:0≤ a-o-yy+R-g+zz) (c9:0≤ yy+v-g+zz+rB) (d0:0≤ 1-e)
 (d1:0≤ z) (d2:0≤ yy+v-g+rA) (d4:0≤ m)
 (d5:0≤ -d+4*z-P∨0≤ -2+d-4*z+P) (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀) (d7:0≤ 1-rA)
 (d9:0≤ -H+e) (e0:0≤ 1-rB) (e1:0≤ -1-d∨0≤ d)
 (e2:0≤ 1+2*d-o) (e5:0≤ -m∨0≤ -1+m) (e6:0≤ -k+3*yy+g+rA∨0≤ -2+k-3*yy-g-rA)
 (e9:0≤ yy+g-rA∨0≤ -2-yy-g+rA) (f0:0≤ -1-d+2*g∨0≤ d-2*g) (f3:0≤ y)
 (f4:0≤ -2-uu+rB∨0≤ uu-rB) (f5:0≤ -zz∨0≤ -1+zz) (f6:0≤ -k-2*i∨0≤ -2+k+2*i)
 (g1:0≤ -g₁∨0≤ -1+g₁) (g8:0≤ -k-2*o-4*i-2*R∨0≤ -4+k+2*o+4*i+2*R) (gradeone:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*v+4*yy)
 (gradezero:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+4*yy-R+2*v+P) (h:0≤ i-b) (h0:0≤ yy+v-g+xr-yr+zz+rC)
 (h1:0≤ rB) (h3:0≤ -4-k+2*o+2*R∨0≤ k-2*o-2*R) (h5:0≤ -a+z∨0≤ -2+a-z)
 (j:0≤ a-z) (j1:0≤ -i∨0≤ -1+i) (j4:0≤ b)
 (j8:0≤ -g∨0≤ -1+g) (k6:0≤ -yr-rC) (l0:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g)
 (m4:0≤ -a-o-T-4*g₁-rB∨0≤ -2+a+o+T+4*g₁+rB) (m6:0≤ -4-k+2*z+2*rB∨0≤ k-2*z-2*rB) (n:0≤ yy)
 (n8:0≤ -a-z∨0≤ -2+a+z) (n9:0≤ -H∨0≤ -1+H) (p:0≤ k+3*i+T)
 (p0:0≤ -e∨0≤ -1+e) (p7:0≤ rC) (q:0≤ 1+yy+v-g)
 (q4:0≤ -4-k-2*o+2*yy-2*R+2*g+2*rA∨0≤ k+2*o-2*yy+2*R-2*g-2*rA) (q5:0≤ -1-d+g∨0≤ d-g) (q8:0≤ -1-R+g∨0≤ R-g)
 (r:0≤ -a+o+yy-R+g-zz) (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁) (s2:0≤ s)
 (s3:0≤ 1+4*R-e+π₀) (s4:0≤ rA) (targetBad:83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v≤ -1)
 (u:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m) (w:0≤ -2*d+o) (x:0≤ -d+P):False:=by
 rcases A with A|A;{exact branch62r_20 A B E F I J K L M N Q S U V W a0 a1 a3 a5 a7 a8 a9 b0 b1 b2 b3 b4 b7 b8 b9 c c0 c1 c2 c3 c4 c5 c7 c9 d0 d2 d4 d6 d7 d9 e0 e1 e2 e5 e9 f3 f4 f6 g8 gradeone gradezero h h0 h1 h3 j j1 j4 k6 l0 m4 n p p7 q q8 r s3 targetBad u w x};{exact branch62r_37 A B C E F I J K L M N Q S U V W hx62 a0 a1 a2 a3 a4 a5 a7 a8 a9 b0 b1 b2 b3 b4 b7 b8 b9 c c0 c1 c2 c3 c4 c5 c7 c8 c9 d0 d1 d2 d4 d5 d6 d7 d9 e0 e1 e2 e5 e6 e9 f0 f3 f4 f5 f6 g1 g8 gradeone gradezero h h0 h1 h3 h5 j j1 j4 j8 k6 l0 m4 m6 n n8 n9 p p0 p7 q q4 q5 q8 r r7 s2 s3 s4 targetBad u w x}

private theorem branch62r_39 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (A:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁) (B:0≤ -l-2*a+o-4*R+2*g-2*yr) (C:0≤ yr-uu∨0≤ yr-zz)
 (E:0≤ -e∨0≤ -g₁∧0≤ 2*d-o∨0≤ -1+g₁∧0≤ -1-2*d+o) (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P) (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (J:0≤ a-o+2*R-T-2*g+uu) (K:0≤ 1+yy+v-g+zz) (L:0≤ 1+4*T+π₀)
 (M:0≤ i) (N:0≤ 1-z) (Q:0≤ k+2*i-m)
 (S:0≤ -e∨0≤ -g∧0≤ -y∨0≤ -1+g∧0≤ -1+y) (U:0≤ -i+e) (V:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (W:0≤ 1-i-H) (hx62:0≤ d+P) (a0:0≤ a)
 (a1:0≤ zd) (a2:0≤ uu-zz∨0≤ -yr+uu) (a3:0≤ -2*l+4*i+3*m)
 (a4:0≤ H) (a5:0≤ -b∨0≤ -a∨0≤ -2+a∨0≤ 1+k∨0≤ R) (a7:0≤ k+2*i)
 (a8:0≤ -a+o-2*R+T+2*g-uu) (a9:0≤ 2*o+4*g-m) (b0:0≤ g₁)
 (b1:0≤ -a+2*o+i+y) (b2:0≤ l+2*a-o+4*R-2*g+2*yr) (b3:0≤ g)
 (b4:0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁) (b7:0≤ k-2*a-4*R+4*H-2*xr) (b8:0≤ 2*a+2*i+4*R+m)
 (b9:0≤ 1-y) (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁) (c0:0≤ 1+yy+v-g+xr-yr+zz)
 (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m) (c2:0≤ -d∨0≤ -1+d) (c3:0≤ -yy)
 (c4:0≤ -xr+yr∨0≤ yr) (c5:0≤ i+R-g+P∨0≤ 2+2*a-2*o+2*i+4*R-m-2*y+4*P) (c7:0≤ -k+2*a+4*R-4*H+2*xr)
 (c8:0≤ a-o-yy+R-g+zz) (c9:0≤ yy+v-g+zz+rB) (d0:0≤ 1-e)
 (d1:0≤ z) (d2:0≤ yy+v-g+rA) (d4:0≤ m)
 (d5:0≤ -d+4*z-P∨0≤ -2+d-4*z+P) (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀) (d7:0≤ 1-rA)
 (d9:0≤ -H+e) (e0:0≤ 1-rB) (e1:0≤ -1-d∨0≤ d)
 (e2:0≤ 1+2*d-o) (e5:0≤ -m∨0≤ -1+m) (e6:0≤ -k+3*yy+g+rA∨0≤ -2+k-3*yy-g-rA)
 (e9:0≤ yy+g-rA∨0≤ -2-yy-g+rA) (f0:0≤ -1-d+2*g∨0≤ d-2*g) (f3:0≤ y)
 (f4:0≤ -2-uu+rB∨0≤ uu-rB) (f5:0≤ -zz∨0≤ -1+zz) (f6:0≤ -k-2*i∨0≤ -2+k+2*i)
 (g1:0≤ -g₁∨0≤ -1+g₁) (g8:0≤ -k-2*o-4*i-2*R∨0≤ -4+k+2*o+4*i+2*R) (gradeone:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*v+4*yy)
 (gradezero:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+4*yy-R+2*v+P) (h:0≤ i-b) (h0:0≤ yy+v-g+xr-yr+zz+rC)
 (h1:0≤ rB) (h3:0≤ -4-k+2*o+2*R∨0≤ k-2*o-2*R) (h5:0≤ -a+z∨0≤ -2+a-z)
 (j:0≤ a-z) (j1:0≤ -i∨0≤ -1+i) (j4:0≤ b)
 (j5:0≤ -xr∨0≤ -1+xr) (j6:0≤ k-2*a-4*g₁-2*rB∨0≤ -4-k+2*a+4*g₁+2*rB) (j8:0≤ -g∨0≤ -1+g)
 (k6:0≤ -yr-rC) (l0:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g) (m4:0≤ -a-o-T-4*g₁-rB∨0≤ -2+a+o+T+4*g₁+rB)
 (m6:0≤ -4-k+2*z+2*rB∨0≤ k-2*z-2*rB) (n:0≤ yy) (n8:0≤ -a-z∨0≤ -2+a+z)
 (n9:0≤ -H∨0≤ -1+H) (p:0≤ k+3*i+T) (p0:0≤ -e∨0≤ -1+e)
 (p7:0≤ rC) (q:0≤ 1+yy+v-g) (q4:0≤ -4-k-2*o+2*yy-2*R+2*g+2*rA∨0≤ k+2*o-2*yy+2*R-2*g-2*rA)
 (q5:0≤ -1-d+g∨0≤ d-g) (q8:0≤ -1-R+g∨0≤ R-g) (r:0≤ -a+o+yy-R+g-zz)
 (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁) (r8:0≤ -d-2*R-2*T-2*xr-2*uu-P∨0≤ -2+d+2*R+2*T+2*xr+2*uu+P) (r9:0≤ -d+2*g₁-P∨0≤ -2+d-2*g₁+P)
 (s2:0≤ s) (s3:0≤ 1+4*R-e+π₀) (s4:0≤ rA)
 (t:0≤ -k+2*o+2*R∨0≤ -4+k-2*o-2*R) (targetBad:83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v≤ -1) (u:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (w:0≤ -2*d+o) (x:0≤ -d+P):False:=by
 rcases c5 with c5|c5;{exact branch62r_16 A B C E F I J K L M N Q S U V W hx62 a0 a1 a2 a3 a4 a5 a7 a8 a9 b0 b1 b2 b3 b4 b7 b8 b9 c c0 c1 c2 c3 c4 c5 c7 c8 c9 d0 d1 d2 d4 d6 d7 d9 e0 e1 e2 e5 e6 e9 f0 f4 f6 g1 gradeone gradezero h h0 h1 h3 h5 j j1 j5 j6 j8 k6 l0 m4 m6 n n8 n9 p p0 p7 q q4 r r7 r8 r9 s2 s3 s4 t targetBad u w x};{exact branch62r_38 A B C E F I J K L M N Q S U V W hx62 a0 a1 a2 a3 a4 a5 a7 a8 a9 b0 b1 b2 b3 b4 b7 b8 b9 c c0 c1 c2 c3 c4 c5 c7 c8 c9 d0 d1 d2 d4 d5 d6 d7 d9 e0 e1 e2 e5 e6 e9 f0 f3 f4 f5 f6 g1 g8 gradeone gradezero h h0 h1 h3 h5 j j1 j4 j8 k6 l0 m4 m6 n n8 n9 p p0 p7 q q4 q5 q8 r r7 s2 s3 s4 targetBad u w x}

private theorem branch62r_40 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (A:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁) (B:0≤ -l-2*a+o-4*R+2*g-2*yr) (C:0≤ yr-uu∨0≤ yr-zz)
 (E:0≤ -e∨0≤ -g₁∧0≤ 2*d-o∨0≤ -1+g₁∧0≤ -1-2*d+o) (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P) (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (J:0≤ a-o+2*R-T-2*g+uu) (K:0≤ 1+yy+v-g+zz) (L:0≤ 1+4*T+π₀)
 (M:0≤ i) (N:0≤ 1-z) (Q:0≤ k+2*i-m)
 (S:0≤ -e∨0≤ -g∧0≤ -y∨0≤ -1+g∧0≤ -1+y) (U:0≤ -i+e) (V:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (W:0≤ 1-i-H) (hx62:0≤ d+P) (a0:0≤ a)
 (a1:0≤ zd) (a2:0≤ uu-zz∨0≤ -yr+uu) (a3:0≤ -2*l+4*i+3*m)
 (a4:0≤ H) (a5:0≤ -b∨0≤ -a∨0≤ -2+a∨0≤ 1+k∨0≤ R) (a7:0≤ k+2*i)
 (a8:0≤ -a+o-2*R+T+2*g-uu) (a9:0≤ 2*o+4*g-m) (b0:0≤ g₁)
 (b1:0≤ -a+2*o+i+y) (b2:0≤ l+2*a-o+4*R-2*g+2*yr) (b3:0≤ g)
 (b4:0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁) (b7:0≤ k-2*a-4*R+4*H-2*xr) (b8:0≤ 2*a+2*i+4*R+m)
 (b9:0≤ 1-y) (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁) (c0:0≤ 1+yy+v-g+xr-yr+zz)
 (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m) (c2:0≤ -d∨0≤ -1+d) (c3:0≤ -g∨0≤ -yy)
 (c4:0≤ -xr+yr∨0≤ yr) (c5:0≤ i+R-g+P∨0≤ 2+2*a-2*o+2*i+4*R-m-2*y+4*P) (c7:0≤ -k+2*a+4*R-4*H+2*xr)
 (c8:0≤ a-o-yy+R-g+zz) (c9:0≤ yy+v-g+zz+rB) (d0:0≤ 1-e)
 (d1:0≤ z) (d2:0≤ yy+v-g+rA) (d4:0≤ m)
 (d5:0≤ -d+4*z-P∨0≤ -2+d-4*z+P) (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀) (d7:0≤ 1-rA)
 (d9:0≤ -H+e) (e0:0≤ 1-rB) (e1:0≤ -1-d∨0≤ d)
 (e2:0≤ 1+2*d-o) (e5:0≤ -m∨0≤ -1+m) (e6:0≤ -k+3*yy+g+rA∨0≤ -2+k-3*yy-g-rA)
 (e9:0≤ yy+g-rA∨0≤ -2-yy-g+rA) (f0:0≤ -1-d+2*g∨0≤ d-2*g) (f3:0≤ y)
 (f4:0≤ -2-uu+rB∨0≤ uu-rB) (f5:0≤ -zz∨0≤ -1+zz) (f6:0≤ -k-2*i∨0≤ -2+k+2*i)
 (g1:0≤ -g₁∨0≤ -1+g₁) (g8:0≤ -k-2*o-4*i-2*R∨0≤ -4+k+2*o+4*i+2*R) (gradeone:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*v+4*yy)
 (gradezero:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+4*yy-R+2*v+P) (h:0≤ i-b) (h0:0≤ yy+v-g+xr-yr+zz+rC)
 (h1:0≤ rB) (h3:0≤ -4-k+2*o+2*R∨0≤ k-2*o-2*R) (h5:0≤ -a+z∨0≤ -2+a-z)
 (j:0≤ a-z) (j1:0≤ -i∨0≤ -1+i) (j4:0≤ b)
 (j5:0≤ -xr∨0≤ -1+xr) (j6:0≤ k-2*a-4*g₁-2*rB∨0≤ -4-k+2*a+4*g₁+2*rB) (j8:0≤ -g∨0≤ -1+g)
 (k6:0≤ -yr-rC) (l0:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g) (m4:0≤ -a-o-T-4*g₁-rB∨0≤ -2+a+o+T+4*g₁+rB)
 (m6:0≤ -4-k+2*z+2*rB∨0≤ k-2*z-2*rB) (n:0≤ yy) (n4:0≤ -k-2*a+4*d-2*rB∨0≤ -4+k+2*a-4*d+2*rB)
 (n8:0≤ -a-z∨0≤ -2+a+z) (n9:0≤ -H∨0≤ -1+H) (p:0≤ k+3*i+T)
 (p0:0≤ -e∨0≤ -1+e) (p7:0≤ rC) (q:0≤ 1+yy+v-g)
 (q4:0≤ -4-k-2*o+2*yy-2*R+2*g+2*rA∨0≤ k+2*o-2*yy+2*R-2*g-2*rA) (q5:0≤ -1-d+g∨0≤ d-g) (q8:0≤ -1-R+g∨0≤ R-g)
 (r:0≤ -a+o+yy-R+g-zz) (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁) (r8:0≤ -d-2*R-2*T-2*xr-2*uu-P∨0≤ -2+d+2*R+2*T+2*xr+2*uu+P)
 (r9:0≤ -d+2*g₁-P∨0≤ -2+d-2*g₁+P) (s2:0≤ s) (s3:0≤ 1+4*R-e+π₀)
 (s4:0≤ rA) (t:0≤ -k+2*o+2*R∨0≤ -4+k-2*o-2*R) (targetBad:83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v≤ -1)
 (u:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m) (w:0≤ -2*d+o) (x:0≤ -d+P):False:=by
 rcases c3 with c3|c3;{exact branch62r_5 E F I K L M N Q S U V W a0 a1 a2 a3 a5 a7 a8 a9 b0 b1 b2 b3 b4 b7 b8 b9 c c0 c1 c2 c3 c8 c9 d0 d2 d4 d6 d7 d9 e0 e1 e2 e5 e9 f6 gradeone gradezero h h0 h1 h3 j j1 k6 l0 n n4 p p7 q r s3 t targetBad u w x};{exact branch62r_39 A B C E F I J K L M N Q S U V W hx62 a0 a1 a2 a3 a4 a5 a7 a8 a9 b0 b1 b2 b3 b4 b7 b8 b9 c c0 c1 c2 c3 c4 c5 c7 c8 c9 d0 d1 d2 d4 d5 d6 d7 d9 e0 e1 e2 e5 e6 e9 f0 f3 f4 f5 f6 g1 g8 gradeone gradezero h h0 h1 h3 h5 j j1 j4 j5 j6 j8 k6 l0 m4 m6 n n8 n9 p p0 p7 q q4 q5 q8 r r7 r8 r9 s2 s3 s4 t targetBad u w x}

private theorem branch62r_41 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rC:ℤ}
 (A:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁) (B:0≤ -l-2*a+o-4*R+2*g-2*yr) (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m) (J:0≤ a-o+2*R-T-2*g+uu) (L:0≤ 1+4*T+π₀)
 (M:0≤ i) (N:0≤ 1-z) (Q:0≤ k+2*i-m)
 (U:0≤ -i+e) (V:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m) (W:0≤ 1-i-H)
 (hx62:0≤ d+P) (a0:0≤ a) (a1:0≤ zd)
 (a3:0≤ -2*l+4*i+3*m) (a4:0≤ H) (a5:0≤ -b∨0≤ -a∨0≤ -2+a∨0≤ 1+k∨0≤ R)
 (a7:0≤ k+2*i) (a9:0≤ 2*o+4*g-m) (b0:0≤ g₁)
 (b1:0≤ -a+2*o+i+y) (b2:0≤ l+2*a-o+4*R-2*g+2*yr) (b3:0≤ g)
 (b7:0≤ k-2*a-4*R+4*H-2*xr) (b9:0≤ 1-y) (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (c0:0≤ 1+yy+v-g+xr-yr+zz) (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m) (c3:0≤ -g∨0≤ -yy)
 (c6:0≤ -xr) (c7:0≤ -k+2*a+4*R-4*H+2*xr) (d0:0≤ 1-e)
 (d1:0≤ z) (d2:0≤ yy+v-g+rA) (d4:0≤ m)
 (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀) (d7:0≤ 1-rA) (d9:0≤ -H+e)
 (e1:0≤ -1-d∨0≤ d) (e2:0≤ 1+2*d-o) (e5:0≤ -m∨0≤ -1+m)
 (e9:0≤ yy+g-rA∨0≤ -2-yy-g+rA) (f6:0≤ -k-2*i∨0≤ -2+k+2*i) (g3:0≤ -uu+zz∨0≤ -yr+zz)
 (gradeone:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*v+4*yy) (gradezero:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+4*yy-R+2*v+P) (h:0≤ i-b)
 (h9:0≤ 1-rC) (j:0≤ a-z) (j1:0≤ -i∨0≤ -1+i)
 (k6:0≤ -2+yr+rC) (n:0≤ yy) (n2:0≤ -k-2*o-2*R∨0≤ -4+k+2*o+2*R)
 (n3:0≤ xr-yr∨0≤ xr) (n8:0≤ -a-z∨0≤ -2+a+z) (n9:0≤ -H∨0≤ -1+H)
 (p:0≤ k+3*i+T) (q:0≤ 1+yy+v-g) (q8:0≤ -1-R+g∨0≤ R-g)
 (r:0≤ -a+o+yy-R+g-zz) (s3:0≤ 1+4*R-e+π₀) (t:0≤ -k+2*o+2*R∨0≤ -4+k-2*o-2*R)
 (targetBad:83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v≤ -1) (w:0≤ -2*d+o) (x:0≤ -d+P):False:=by
 rcases d6 with d6|d6;{rcases e9 with e9|e9;{rcases c with c|c|c;{rcases e1 with e1|e1;{linarith only[Q,a0,a3,a4,b1,b9,c,c0,c6,c7,d4,e1,e2,h,h9,j,k6,p,r,targetBad,x]};{linarith only[B,M,Q,a0,a3,a4,c,c0,c6,c7,d4,e1,h,h9,j,k6,n,p,q,r,targetBad,x]}};{rcases e1 with e1|e1;{rcases c1 with c1|c1|c1;{linarith only[B,L,Q,hx62,a0,a1,a3,a4,b1,b9,c,c1,c6,c7,d4,d6,e1,e2,h9,j,k6,n,q,targetBad]};{linarith only[U,b1,b9,c1,d0,e1,e2]};{linarith only[B,L,U,hx62,a1,a3,a4,b1,b9,c,c1,c6,c7,d0,d4,d6,e1,e2,h,h9,j,k6,n,q,targetBad]}};{rcases f6 with f6|f6;{rcases a5 with a5|a5|a5|a5|a5;{rcases n8 with n8|n8;{linarith only[B,F,M,Q,a1,a3,a4,a5,a7,c,c0,c6,c7,d1,e1,h9,j,k6,n,n8,p,q,r,targetBad]};{rcases g3 with g3|g3;{rcases c3 with c3|c3;{rcases q8 with q8|q8;{linarith only[B,J,M,N,Q,U,a1,a5,a9,c,c3,d6,e2,f6,g3,h9,k6,p,q,q8,r,s3,targetBad,x]};{linarith only[B,J,M,N,a1,a5,a7,a9,b3,c,d4,e2,g3,h9,j,k6,n8,p,q,q8,r,targetBad,x]}};{linarith only[B,J,N,U,a1,a5,b3,c,c3,d0,e1,e2,f6,g3,h9,j,k6,n8,p,q,r,targetBad,x]}};{rcases j1 with j1|j1;{rcases c3 with c3|c3;{rcases q8 with q8|q8;{linarith only[B,N,Q,U,a1,a5,c,c3,d6,e2,f6,g3,h9,k6,n,p,q,q8,r,s3,targetBad,x]};{linarith only[B,M,N,a1,a5,a7,a9,b3,c,d4,e2,h9,j,k6,n,n8,p,q,q8,targetBad,x]}};{rcases n2 with n2|n2;{linarith only[F,N,Q,a1,a3,a5,b2,c,c3,e1,f6,g3,h9,j,j1,k6,n2,n8,p,q,r,targetBad]};{linarith only[M,N,Q,U,a1,a3,a5,a7,c,c3,d2,d6,e2,e9,j,n,n2,n8,p,s3,targetBad,x]}}};{linarith only[N,Q,U,a1,a3,a5,a7,a9,c,d2,d6,e1,e9,j,j1,n,n8,p,q,s3,targetBad,w,x]}}}};{linarith only[B,M,Q,a1,a3,a4,a5,a7,c,c6,c7,d4,e1,h,h9,j,k6,n,p,q,targetBad,w,x]};{rcases n3 with n3|n3;{linarith only[c6,h9,k6,n3]};{rcases n9 with n9|n9;{linarith only[Q,U,a5,b7,d6,f6,n3,n9,s3]};{linarith only[B,M,N,Q,W,a1,a3,a7,b1,b9,c,c6,c7,d6,d9,e2,h,h9,k6,n,n9,p,q,s3,targetBad,x]}}};{rcases j1 with j1|j1;{rcases g3 with g3|g3;{rcases c3 with c3|c3;{rcases q8 with q8|q8;{linarith only[B,J,M,N,Q,U,a1,a9,c,c3,d6,e2,f6,g3,h,h9,j1,k6,p,q,q8,r,s3,targetBad,x]};{linarith only[B,J,M,a0,a1,a7,b3,c,e1,e2,g3,h,h9,j,j1,k6,p,q,q8,r,targetBad,x]}};{linarith only[B,J,a0,a1,b3,c,c3,e1,e2,f6,g3,h,h9,j,j1,k6,p,q,r,targetBad,x]}};{rcases n8 with n8|n8;{linarith only[B,F,M,Q,a1,a3,a4,a7,c,c6,c7,d1,d4,e1,g3,h,h9,j,j1,k6,n,n8,p,q,r,targetBad]};{rcases n3 with n3|n3;{linarith only[c6,h9,k6,n3]};{rcases n2 with n2|n2;{rcases c3 with c3|c3;{rcases q8 with q8|q8;{linarith only[Q,b1,b7,b9,c3,d6,d9,f6,j1,n2,n3,q8,s3]};{linarith only[B,M,N,a1,a7,b3,c,e1,g3,h,h9,j,j1,k6,n2,n8,p,q,q8,r,targetBad,x]}};{linarith only[N,Q,a1,a3,b2,c,c3,e1,f6,g3,h,h9,j,j1,k6,n2,n8,p,q,r,targetBad,x]}};{linarith only[F,M,N,Q,U,a1,a3,a4,a7,c,c6,c7,d2,d6,e2,e9,h,j1,n2,p,s3,targetBad]}}}}};{linarith only[a5,f6,j1]}};{linarith only[F,M,Q,a1,a3,a5,a7,c,d2,e1,e9,h,j,p,targetBad,w]}};{linarith only[N,Q,U,a1,a3,a4,b1,b9,c,c6,c7,d0,d2,d6,e2,e9,f6,h,p,s3,targetBad,x]}}};{rcases f6 with f6|f6;{rcases a5 with a5|a5|a5|a5|a5;{rcases A with A|A;{linarith only[A,B,F,M,a0,a3,a5,a9,b0,c,d2,d4,e2,e9,f6,h9,j,k6,p,targetBad]};{rcases e1 with e1|e1;{linarith only[A,B,Q,hx62,a0,a3,a4,a5,b1,b9,c,c6,c7,d0,d4,e1,e2,f6,h9,j,k6,n,p,q,targetBad]};{linarith only[B,F,M,Q,a0,a3,a5,b0,c,d2,e1,e9,f6,h9,j,k6,n,p,q,targetBad,w]}}};{rcases A with A|A;{rcases c1 with c1|c1|c1;{linarith only[A,B,M,a0,a4,a7,a9,b0,c,c1,c6,c7,d2,d4,e2,e9,gradeone,h9,j,k6,p,targetBad]};{linarith only[a5,c1]};{linarith only[c1,d4,f6]}};{rcases e1 with e1|e1;{rcases c1 with c1|c1|c1;{linarith only[A,B,F,a0,a4,a5,b1,b9,c,c0,c1,c6,c7,d0,d4,e1,e2,f6,h9,j,k6,n,p,q,r,targetBad,w]};{linarith only[a5,c1]};{linarith only[c1,d4,f6]}};{rcases c1 with c1|c1|c1;{linarith only[B,F,M,Q,a0,a3,b0,c,c1,d2,e1,e9,f6,h9,j,k6,n,p,q,targetBad,w]};{linarith only[a5,c1]};{linarith only[c1,d4,f6]}}}};{linarith only[N,Q,U,W,a3,a5,b0,b1,b7,b9,c,c0,d0,d6,e2,f6,h,h9,k6,p,r,s3,targetBad,x]};{rcases e1 with e1|e1;{linarith only[a0,a5,b1,b9,e1,e2,f6]};{rcases j1 with j1|j1;{linarith only[B,F,M,Q,a0,a3,b0,c,d2,e1,e9,f6,h,h9,j,j1,k6,n,p,q,targetBad,w]};{linarith only[a5,f6,j1]}}};{rcases A with A|A;{linarith only[A,B,W,hx62,a0,a5,b0,b7,c,c0,c6,d2,e2,e9,f6,h,h9,j,k6,n,p,q,r,targetBad]};{rcases e1 with e1|e1;{linarith only[A,B,hx62,a0,a3,a5,b1,b9,c,d0,d4,e1,e2,f6,h,h9,j,k6,n,p,q,targetBad]};{rcases c1 with c1|c1|c1;{linarith only[B,F,M,Q,a0,a3,b0,c,c1,d2,e1,e9,f6,h9,j,k6,n,p,q,targetBad,w]};{linarith only[B,Q,U,a3,a5,b0,c,c1,d0,e1,f6,h,h9,j,k6,n,p,q,targetBad,w,x]};{linarith only[c1,d4,f6]}}}}};{linarith only[B,F,L,N,Q,U,a4,b0,b1,b9,c,c6,c7,d0,d6,e2,f6,gradeone,h,h9,j,k6,n,q,targetBad]}}};{linarith only[b3,d7,e9,n]}};{rcases n3 with n3|n3;{linarith only[c6,h9,k6,n3]};{rcases A with A|A;{rcases c with c|c|c;{linarith only[A,B,M,Q,a0,a4,c,c0,c6,c7,d4,e2,h,h9,j,k6,n,p,q,r,targetBad,x]};{rcases n8 with n8|n8;{linarith only[A,B,M,Q,a1,a4,c,c0,c6,c7,d1,d4,e2,h,h9,j,k6,n,n8,p,q,r,targetBad,x]};{rcases e5 with e5|e5;{linarith only[A,B,L,N,Q,U,a1,b7,c,c0,c6,d6,d9,e2,e5,h,h9,j,k6,n,n8,q,r,s3,targetBad,x]};{linarith only[A,B,M,N,Q,U,a1,a4,c,c0,c6,c7,d6,e2,e5,h,h9,k6,n,p,q,r,s3,targetBad,x]}}};{rcases e1 with e1|e1;{linarith only[A,a9,d4,e1,e2]};{rcases c1 with c1|c1|c1;{linarith only[A,B,M,Q,a0,a4,b0,c,c1,c6,c7,d4,e1,e2,h9,j,k6,n,p,q,targetBad,x]};{rcases f6 with f6|f6;{linarith only[A,B,Q,U,W,b0,b7,c,c0,c1,d6,e2,f6,h,h9,j,k6,n,n3,p,q,r,s3,targetBad,x]};{rcases I with I|I|I;{linarith only[A,B,I,L,M,Q,U,a4,b0,c,c0,c1,c6,c7,d6,e2,f6,h9,j,k6,n,q,r,targetBad,x]};{linarith only[A,B,I,L,U,a4,b0,c,c0,c1,c6,c7,d0,d6,e2,f6,h,h9,j,k6,n,q,r,targetBad,x]};{linarith only[A,B,I,L,U,a4,b0,c,c0,c1,c6,c7,d0,d6,e2,f6,h,h9,j,k6,n,q,r,targetBad,x]}}};{linarith only[A,B,L,U,a0,a4,b0,c,c0,c1,c6,c7,d0,d4,d6,e2,h,h9,j,k6,n,q,r,targetBad,x]}}}};{rcases e1 with e1|e1;{rcases t with t|t;{linarith only[W,a0,a7,b1,b7,b9,e1,e2,n3,t]};{rcases c with c|c|c;{linarith only[B,L,M,Q,U,hx62,a0,a3,a4,b1,b9,c,c6,c7,d6,e2,h,h9,j,k6,n,q,t,targetBad]};{linarith only[B,L,Q,U,hx62,a1,a3,a4,b1,b9,c,c6,c7,d0,d6,e1,e2,h,h9,j,k6,n,q,t,targetBad]};{linarith only[A,B,L,Q,U,hx62,a3,a4,b1,b9,c,c6,c7,d0,d6,e1,e2,h,h9,j,k6,n,q,t,targetBad]}}};{rcases c with c|c|c;{linarith only[B,M,Q,a0,a3,a4,c,c6,c7,d4,e1,gradeone,h,h9,j,k6,n,p,q,targetBad,x]};{rcases n8 with n8|n8;{linarith only[B,M,Q,a1,a3,a4,c,c0,c6,c7,d1,d4,e1,h,h9,j,k6,n,n8,p,q,r,targetBad,x]};{rcases e5 with e5|e5;{rcases n9 with n9|n9;{linarith only[B,N,U,a1,a3,a7,b7,c,d6,d9,e1,e5,h,h9,j,k6,n,n3,n8,n9,p,q,s3,targetBad,w,x]};{linarith only[B,U,W,a1,a3,a7,b7,c,d6,d9,e1,e5,h,h9,j,k6,n,n3,n8,n9,p,q,s3,targetBad,w,x]}};{linarith only[B,M,N,Q,U,a1,a3,a4,b1,b9,c,c6,c7,d6,e2,e5,h,h9,k6,n,p,q,s3,targetBad,x]}}};{rcases V with V|V;{rcases I with I|I|I;{linarith only[A,B,I,L,M,Q,V,a0,a4,b0,c,c6,c7,d6,e1,gradeone,h9,j,k6,n,p,q,targetBad,x]};{rcases c1 with c1|c1|c1;{linarith only[B,I,L,M,U,V,a0,a4,b0,c,c1,c6,c7,d6,e1,h9,j,k6,n,p,q,targetBad,w,x]};{rcases n9 with n9|n9;{linarith only[B,I,L,U,V,W,b0,b3,b7,c,c1,d6,e1,gradeone,h,h9,j,k6,n,n3,n9,q,s3,targetBad]};{linarith only[B,I,L,Q,V,W,b0,b3,c,c1,c6,c7,d6,d9,e1,gradeone,h,h9,j,k6,n,n9,q,targetBad]}};{linarith only[B,I,L,U,V,a0,a4,b0,b3,c,c1,c6,c7,d0,d6,e1,gradeone,h,h9,j,k6,n,q,targetBad]}};{linarith only[B,I,L,U,V,a0,a4,b0,b3,c,c6,c7,d0,d6,e1,e2,gradeone,h,h9,j,k6,n,q,targetBad]}};{rcases c1 with c1|c1|c1;{linarith only[A,B,L,M,Q,V,a0,a4,b0,c,c1,c6,c7,d6,e1,h9,j,k6,n,p,q,targetBad,w,x]};{rcases I with I|I|I;{linarith only[A,B,I,M,N,Q,V,a4,b0,c,c1,c6,c7,d0,e1,gradeone,h,h9,j,k6,n,p,q,targetBad,w,x]};{rcases n9 with n9|n9;{linarith only[A,B,I,L,U,V,a0,a4,b0,b7,c,c1,c6,c7,d0,d6,e1,h,h9,j,k6,n,n3,n9,q,s3,targetBad,w,x]};{linarith only[B,F,I,L,M,N,V,W,a0,a4,b0,c,c0,c1,c6,c7,d6,d9,e1,e2,gradezero,h,h9,j,k6,n,n9,p,q,r,targetBad,w,x]}};{linarith only[A,B,I,L,U,V,a0,a4,b0,c,c6,c7,d0,d6,e1,h,h9,j,k6,n,q,targetBad,w,x]}};{linarith only[A,B,L,U,V,a0,a4,b0,c,c1,c6,c7,d0,d6,e1,h,h9,j,k6,n,q,targetBad,w,x]}}}}}}}

private theorem branch62r_42 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rC:ℤ}
 (A:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁) (B:0≤ -l-2*a+o-4*R+2*g-2*yr) (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m) (J:0≤ a-o+2*R-T-2*g+uu) (L:0≤ 1+4*T+π₀)
 (M:0≤ i) (N:0≤ 1-z) (Q:0≤ k+2*i-m)
 (U:0≤ -i+e) (V:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m) (W:0≤ 1-i-H)
 (hx62:0≤ d+P) (a0:0≤ a) (a1:0≤ zd)
 (a3:0≤ -2*l+4*i+3*m) (a4:0≤ H) (a5:0≤ -b∨0≤ -a∨0≤ -2+a∨0≤ 1+k∨0≤ R)
 (a7:0≤ k+2*i) (a9:0≤ 2*o+4*g-m) (b0:0≤ g₁)
 (b1:0≤ -a+2*o+i+y) (b2:0≤ l+2*a-o+4*R-2*g+2*yr) (b3:0≤ g)
 (b7:0≤ k-2*a-4*R+4*H-2*xr) (b9:0≤ 1-y) (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (c0:0≤ 1+yy+v-g+xr-yr+zz) (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m) (c3:0≤ -g∨0≤ -yy)
 (c6:0≤ -xr∨0≤ -yr) (c7:0≤ -k+2*a+4*R-4*H+2*xr) (d0:0≤ 1-e)
 (d1:0≤ z) (d2:0≤ yy+v-g+rA) (d4:0≤ m)
 (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀) (d7:0≤ 1-rA) (d9:0≤ -H+e)
 (e1:0≤ -1-d∨0≤ d) (e2:0≤ 1+2*d-o) (e5:0≤ -m∨0≤ -1+m)
 (e9:0≤ yy+g-rA∨0≤ -2-yy-g+rA) (f6:0≤ -k-2*i∨0≤ -2+k+2*i) (g3:0≤ -uu+zz∨0≤ -yr+zz)
 (gradeone:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*v+4*yy) (gradezero:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+4*yy-R+2*v+P) (h:0≤ i-b)
 (h9:0≤ 1-rC) (j:0≤ a-z) (j1:0≤ -i∨0≤ -1+i)
 (k6:0≤ -2+yr+rC) (n:0≤ yy) (n2:0≤ -k-2*o-2*R∨0≤ -4+k+2*o+2*R)
 (n3:0≤ xr-yr∨0≤ xr) (n8:0≤ -a-z∨0≤ -2+a+z) (n9:0≤ -H∨0≤ -1+H)
 (p:0≤ k+3*i+T) (q:0≤ 1+yy+v-g) (q8:0≤ -1-R+g∨0≤ R-g)
 (r:0≤ -a+o+yy-R+g-zz) (s3:0≤ 1+4*R-e+π₀) (t:0≤ -k+2*o+2*R∨0≤ -4+k-2*o-2*R)
 (targetBad:83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v≤ -1) (w:0≤ -2*d+o) (x:0≤ -d+P):False:=by
 rcases c6 with c6|c6;{exact branch62r_41 A B F I J L M N Q U V W hx62 a0 a1 a3 a4 a5 a7 a9 b0 b1 b2 b3 b7 b9 c c0 c1 c3 c6 c7 d0 d1 d2 d4 d6 d7 d9 e1 e2 e5 e9 f6 g3 gradeone gradezero h h9 j j1 k6 n n2 n3 n8 n9 p q q8 r s3 t targetBad w x};{linarith only[c6,h9,k6]}

private theorem tree62r {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (A:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁) (B:0≤ -l-2*a+o-4*R+2*g-2*yr) (C:0≤ yr-uu∨0≤ yr-zz)
 (E:0≤ -e∨0≤ -g₁∧0≤ 2*d-o∨0≤ -1+g₁∧0≤ -1-2*d+o) (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P) (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (J:0≤ a-o+2*R-T-2*g+uu) (K:0≤ 1+yy+v-g+zz) (L:0≤ 1+4*T+π₀)
 (M:0≤ i) (N:0≤ 1-z) (Q:0≤ k+2*i-m)
 (S:0≤ -e∨0≤ -g∧0≤ -y∨0≤ -1+g∧0≤ -1+y) (U:0≤ -i+e) (V:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (W:0≤ 1-i-H) (hx62:0≤ d+P) (a0:0≤ a)
 (a1:0≤ zd) (a2:0≤ uu-zz∨0≤ -yr+uu) (a3:0≤ -2*l+4*i+3*m)
 (a4:0≤ H) (a5:0≤ -b∨0≤ -a∨0≤ -2+a∨0≤ 1+k∨0≤ R) (a7:0≤ k+2*i)
 (a8:0≤ -a+o-2*R+T+2*g-uu) (a9:0≤ 2*o+4*g-m) (b0:0≤ g₁)
 (b1:0≤ -a+2*o+i+y) (b2:0≤ l+2*a-o+4*R-2*g+2*yr) (b3:0≤ g)
 (b4:0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁) (b7:0≤ k-2*a-4*R+4*H-2*xr) (b8:0≤ 2*a+2*i+4*R+m)
 (b9:0≤ 1-y) (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁) (c0:0≤ 1+yy+v-g+xr-yr+zz)
 (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m) (c2:0≤ -d∨0≤ -1+d) (c3:0≤ -g∨0≤ -yy)
 (c4:0≤ -xr+yr∨0≤ yr) (c5:0≤ i+R-g+P∨0≤ 2+2*a-2*o+2*i+4*R-m-2*y+4*P) (c6:0≤ -xr∨0≤ -yr)
 (c7:0≤ -k+2*a+4*R-4*H+2*xr) (c8:0≤ a-o-yy+R-g+zz) (c9:0≤ yy+v-g+zz+rB)
 (d0:0≤ 1-e) (d1:0≤ z) (d2:0≤ yy+v-g+rA)
 (d4:0≤ m) (d5:0≤ -d+4*z-P∨0≤ -2+d-4*z+P) (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (d7:0≤ 1-rA) (d9:0≤ -H+e) (e0:0≤ 1-rB)
 (e1:0≤ -1-d∨0≤ d) (e2:0≤ 1+2*d-o) (e5:0≤ -m∨0≤ -1+m)
 (e6:0≤ -k+3*yy+g+rA∨0≤ -2+k-3*yy-g-rA) (e9:0≤ yy+g-rA∨0≤ -2-yy-g+rA) (f0:0≤ -1-d+2*g∨0≤ d-2*g)
 (f3:0≤ y) (f4:0≤ -2-uu+rB∨0≤ uu-rB) (f5:0≤ -zz∨0≤ -1+zz)
 (f6:0≤ -k-2*i∨0≤ -2+k+2*i) (g1:0≤ -g₁∨0≤ -1+g₁) (g3:0≤ -uu+zz∨0≤ -yr+zz)
 (g8:0≤ -k-2*o-4*i-2*R∨0≤ -4+k+2*o+4*i+2*R) (gradeone:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*v+4*yy) (gradezero:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+4*yy-R+2*v+P)
 (h:0≤ i-b) (h0:0≤ yy+v-g+xr-yr+zz+rC) (h1:0≤ rB)
 (h3:0≤ -4-k+2*o+2*R∨0≤ k-2*o-2*R) (h5:0≤ -a+z∨0≤ -2+a-z) (h9:0≤ 1-rC)
 (j:0≤ a-z) (j1:0≤ -i∨0≤ -1+i) (j4:0≤ b)
 (j5:0≤ -xr∨0≤ -1+xr) (j6:0≤ k-2*a-4*g₁-2*rB∨0≤ -4-k+2*a+4*g₁+2*rB) (j8:0≤ -g∨0≤ -1+g)
 (k6:0≤ -yr-rC∨0≤ -2+yr+rC) (l0:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g) (m4:0≤ -a-o-T-4*g₁-rB∨0≤ -2+a+o+T+4*g₁+rB)
 (m6:0≤ -4-k+2*z+2*rB∨0≤ k-2*z-2*rB) (n:0≤ yy) (n2:0≤ -k-2*o-2*R∨0≤ -4+k+2*o+2*R)
 (n3:0≤ xr-yr∨0≤ xr) (n4:0≤ -k-2*a+4*d-2*rB∨0≤ -4+k+2*a-4*d+2*rB) (n8:0≤ -a-z∨0≤ -2+a+z)
 (n9:0≤ -H∨0≤ -1+H) (p:0≤ k+3*i+T) (p0:0≤ -e∨0≤ -1+e)
 (p7:0≤ rC) (q:0≤ 1+yy+v-g) (q4:0≤ -4-k-2*o+2*yy-2*R+2*g+2*rA∨0≤ k+2*o-2*yy+2*R-2*g-2*rA)
 (q5:0≤ -1-d+g∨0≤ d-g) (q8:0≤ -1-R+g∨0≤ R-g) (r:0≤ -a+o+yy-R+g-zz)
 (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁) (r8:0≤ -d-2*R-2*T-2*xr-2*uu-P∨0≤ -2+d+2*R+2*T+2*xr+2*uu+P) (r9:0≤ -d+2*g₁-P∨0≤ -2+d-2*g₁+P)
 (s2:0≤ s) (s3:0≤ 1+4*R-e+π₀) (s4:0≤ rA)
 (t:0≤ -k+2*o+2*R∨0≤ -4+k-2*o-2*R) (u:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m) (w:0≤ -2*d+o)
 (x:0≤ -d+P):0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v:=by
 by_contra! bad
 have targetBad:83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v≤ -1:=by clear * - bad;omega
 rcases k6 with k6|k6;{exact branch62r_40 A B C E F I J K L M N Q S U V W hx62 a0 a1 a2 a3 a4 a5 a7 a8 a9 b0 b1 b2 b3 b4 b7 b8 b9 c c0 c1 c2 c3 c4 c5 c7 c8 c9 d0 d1 d2 d4 d5 d6 d7 d9 e0 e1 e2 e5 e6 e9 f0 f3 f4 f5 f6 g1 g8 gradeone gradezero h h0 h1 h3 h5 j j1 j4 j5 j6 j8 k6 l0 m4 m6 n n4 n8 n9 p p0 p7 q q4 q5 q8 r r7 r8 r9 s2 s3 s4 t targetBad u w x};{exact branch62r_42 A B F I J L M N Q U V W hx62 a0 a1 a3 a4 a5 a7 a9 b0 b1 b2 b3 b7 b9 c c0 c1 c3 c6 c7 d0 d1 d2 d4 d6 d7 d9 e1 e2 e5 e9 f6 g3 gradeone gradezero h h9 j j1 k6 n n2 n3 n8 n9 p q q8 r s3 t targetBad w x}
section
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w:ℤ}
theorem row62r (r:Cell .nr o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .nr k l s a d o i b yy P R H T v):
 0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*(a%2)+299*i-48*b+48*yy+5*P-8*R+T+24*v:=by
 have oldgrade:=row_r r pr
 have newgrade:=charge61 r pr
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
 refine tree62r (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (y:=y) (g₁:=g₁) (zd:=zd) (P:=P) (rA:=((-yy+g)%2)) (rB:=((xr)%2)) (rC:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
 ·simp only[grade61] at newgrade;linarith only[newgrade]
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
