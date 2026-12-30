import ProximityPrize.SubmissionBinaryLower.CpCell60a
import ProximityPrize.SubmissionBinaryLower.CpCell60f
import ProximityPrize.SubmissionBinaryLower.CpCell60i
import ProximityPrize.SubmissionBinaryLower.CpCell60k
import ProximityPrize.SubmissionBinaryLower.CpCell60q
import ProximityPrize.SubmissionBinaryLower.CpCell60r
import ProximityPrize.SubmissionBinaryLower.BetaReceiptDefs76
set_option Elab.async false
set_option linter.all false
section UnitCpCharge60
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
set_option maxRecDepth 9200
section
set_option maxHeartbeats 5880000
open ucs
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w:ℤ}
section
open ProximityPrize.SubmissionBinaryLower.ue5
variable {ct:Tag} (r:Cell ct o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)
include r
private theorem pc0 : 0≤ i-b:=by
 have := r.bs
 omega
private theorem pc1 : 0≤ -i+e:=by
 have := r.data.site
 omega
private theorem pc2 : 0≤ 1-e:=by
 have := r.data.site
 omega
private theorem pc3 : 0≤ H:=by
 have := r.h0
 omega
private theorem pc4 : 0≤ 1-i-H:=by
 have := r.hc
 omega
private theorem pc5 : 0≤ -H+e:=by
 have := r.hh
 omega
private theorem pc6 : 0≤ a:=by
 have := r.data.leading
 omega
private theorem pc7 : 0≤ a-(a%2):=by
 have := r.data.leading
 omega
private theorem pc8 : 0≤ (a%2):=by
 omega
private theorem pc9 : 0≤ 1-(a%2):=by
 omega
private theorem pc10 : 0≤ m:=by
 have := r.data.plane
 omega
private theorem pc11 : bZAT o g m:=by
 have := r.data.plane_upper
 have := r.data.wronskian
 omega
private theorem pc12 : 0≤ k+2*i-m:=by
 have := r.data.determinant
 omega
private theorem pc13 : 0≤ k+2*i:=by
 have := r.data.determinant
 have := r.data.plane
 omega
private theorem pc14 : 0≤ -2*d+o:=by
 have := r.data.second_source
 have := r.data.second_factor
 omega
private theorem pc15 : 0≤ 1+2*d-o:=by
 have := r.data.second_source
 have := r.data.second_factor
 omega
private theorem pc16 : 0≤ g:=by
 have := r.g0
 omega
private theorem pc17 : 0≤ yy:=by
 have := r.yr
 omega
private theorem pc18 : bZAC g yy:=by
 have := r.red
 omega
private theorem pc19 : 0≤ k+3*i+T:=by
 have := r.tp
 omega
private theorem pc20 : bZBl R e π₀:=by
 have := r.ro
 omega
private theorem pc21 : bZAh T π₀:=by
 have := r.data.fourth
 omega
private theorem pc22 : bZBx l i o g m:=by
 have := r.data.companion
 have := r.data.wronskian
 omega
private theorem pc23 : bZm l i m:=by
 have := r.data.plane_upper
 have := r.data.companion
 have := r.data.wronskian
 have := r.data.plane
 omega
private theorem pc24 : bZEc a i R m o g:=by
 have := r.data.polar_lower
 have := r.data.wronskian
 omega
private theorem pc25 : bZAK a i R m:=by
 have := r.data.plane_upper
 have := r.data.polar_lower
 have := r.data.wronskian
 have := r.data.plane
 omega
private theorem pc26 : bZAI o g m a i R:=by
 have := r.data.polar
 have := r.data.wronskian
 omega
private theorem pc27 : bZBj b a k i m:=by
 have := r.data.site
 have := r.bs
 have := r.boost
 have := r.data.leading
 omega
private theorem pc28 : bZd b m k i:=by
 have := r.data.site
 have := r.bs
 have := r.boost
 omega
private theorem pc29 : bZu b a k R:=by
 have := r.data.site
 have := r.data.determinant
 have := r.bs
 have := r.one
 have := r.data.plane
 omega
private theorem pc30 : bZI5 a i e m:=by
 have := r.data.site
 have := r.data.parity37
 have := r.data.leading
 omega
private theorem pc31 : bZD4 k a R H l o g:=by
 have := r.data.wronskian
 have := r.tr
 omega
private theorem pc32 : bZMX l o yy R T g:=by
 have := r.large
 omega
private theorem pc33 : bZGC l o yy R T g:=by
 have := r.large
 omega
private theorem pc34 : bZB6 a (a%2):=by
 omega
private theorem pc35 : bZH (a%2):=by
 omega
private theorem pc36 : bZAB R:=by
 omega
private theorem pc37 : bZDw k:=by
 have := r.ke
 omega
private theorem pc38 : bZH s:=by
 omega
private theorem pc39 : bZH d:=by
 omega
private theorem pc40 : bZH i:=by
 omega
private theorem pc41 : bZH b:=by
 omega
private theorem pc42 : bZH H:=by
 omega
private theorem pc43 : bZH e:=by
 omega
private theorem pc44 : bZH m:=by
 omega
private theorem pc45 : bZH v:=by
 omega
private theorem pc46 : bZAi k:=by
 have := r.ke
 omega
private theorem pc47 : bZAB d:=by
 omega
private theorem pc48 : 0≤ i:=by
 have := r.data.site
 omega
private theorem pc49 : 0≤ b:=by
 have := r.bs
 omega
private theorem pc50 : 0≤ s:=by
 have := r.s0
 omega
private theorem pc51 : bZAB T:=by
 omega
private theorem pc52 : bZH g:=by
 omega
private theorem pc53 : bZAB l:=by
 omega
private theorem pc54 : bZH o:=by
 omega
private theorem pc55 : bZAY a (a%2):=by
 omega
private theorem pc56 : bZAB o:=by
 omega
private theorem pc57 : bZH R:=by
 omega
private theorem pc58 : bZDT s:=by
 omega
private theorem pc59 : bZAB w:=by
 omega
private theorem pc60 : bZGt l o T g yy R:=by
 have := r.large
 omega
end
theorem row_j (r:Cell .hb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .hb k l s a d o i b yy P R H T v):
 0≤grade .hb k l s a d o (a%2) i b yy P R H T v w:=by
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
 clear * - r eu ex ey ez je na nb nc nd ne nf ng nh ni op pa pb pc pd pe previous r0 r13 r15 r18 r19 r23 r25 r27 r29 r32 r41 r42 r43 r44 r45 r47 r5 r6 r7 r8 r9 tu tw ty tz we
 refine tree_j (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%4)) (rB:=((xr)%4)) (rC:=((yr)%4)) (pc0 r) (pc1 r) (pc2 r) (pc3 r) (pc4 r) (pc5 r) (pc6 r) (pc7 r) (pc8 r) (pc9 r) (pc10 r) (pc11 r) (pc12 r) (pc13 r) (pc14 r) (pc15 r) ?_ (pc16 r) (pc17 r) (pc17 r) (pc18 r) ?_ ?_ ?_ ?_ ?_ (pc19 r) (pc20 r) (pc21 r) ?_ ?_ (pc22 r) (pc23 r) (pc24 r) (pc25 r) (pc26 r) ?_ (pc27 r) (pc28 r) (pc29 r) (pc30 r) ?_ ?_ ?_ ?_ (pc31 r) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (pc32 r) (pc33 r) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (pc34 r) (pc35 r) (pc36 r) ?_ ?_ ?_ ?_ ?_ (pc37 r) (pc38 r) (pc39 r) (pc40 r) (pc41 r) ?_ (pc42 r) (pc43 r) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (pc44 r) ?_ ?_ ?_ ?_ (pc45 r) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (pc46 r) ?_ (pc47 r) ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r45;omega
 ·clear * - r47;omega
 ·clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
 ·clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
 ·clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
 ·clear * - r18 r23 r44 r7;omega
 ·clear * - r18 r23 r44 r6 r7 r9;omega
 ·clear * - r0 r18 r27 r29 r43 r44 r7;omega
 ·clear * - r18 r25 r43;omega
 ·clear * - r18 r25 r43;omega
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
 ·clear * - ty;omega
 ·clear * - tz;omega
 ·clear * - tu;omega
 ·clear * - tw;omega
 ·clear * - ex ey je op we;omega
 ·clear * - na nb nc nd ne nf nh;omega
 ·clear * - na nb nc nd ne nf ni;omega
 ·clear * - previous;omega
 ·clear * - pa;omega
 ·clear * - pb;omega
 ·clear * - pc;omega
 ·clear * - pd;omega
 ·clear * - pe;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf nh;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf ni;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ne nf;omega
 ·clear * - ex nc;omega
 ·clear * - ex ey je op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex nc;omega
 ·clear * - ne;omega
 ·clear * - nd;omega
 ·clear * - ;omega
 ·clear * - nd ne;omega
 ·clear * - ex nc;omega
 ·clear * - na nb nc nd ne nf ng;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf ng;omega
 ·clear * - ex ey je na nb nc nd ne nf ng op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - nf;omega
 ·clear * - ex ey je na nb nc nd ne nf ng op we;omega
 ·clear * - ex nc nf;omega
 ·clear * - ex ey je op we;omega
 ·clear * - nf;omega
 ·clear * - nd;omega
 ·clear * - ex ey je op r32 we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je nf op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je op r32 we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf ng;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - nf r32;omega
 ·clear * - nb;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ex ey je op r32 we;omega
 ·clear * - ex ey je nd op we;omega
 ·clear * - na nb nc nd ne nf ng;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je nf op we;omega
 ·clear * - ex ey je nf op we;omega
 ·clear * - na nb nc nd ne nf ng;omega
 ·clear * - ex ey je na nb nc nd ne nf ng op we;omega
 ·clear * - ex na nb nc nd ne nf ng;omega
end
section
set_option maxHeartbeats 4830000
open ucs
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w:ℤ}
theorem row_b (r:Cell .pb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .pb k l s a d o i b yy P R H T v):
 0≤grade .pb k l s a d o (a%2) i b yy P R H T v w:=by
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
 obtain ⟨pb,pc⟩:=old₁ true
 obtain ⟨pa,pd⟩:=old₁ false
 simp only[Tag.route,score,ufZ,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 have pe:=old₂ (by simp[Tag.route])
 simp only[Tag.route,uey] at pe
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 have na:=he
 subst zd
 clear * - r eu ex ey ez je na op pa pb pc pd pe previous r0 r13 r15 r18 r23 r25 r27 r29 r30 r32 r43 r44 r45 r47 r5 r6 r7 r9 tv tw tx ty tz we
 refine tree_b (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R+T)%2)) (pc48 r) (pc49 r) (pc1 r) (pc2 r) (pc3 r) (pc4 r) (pc5 r) (pc6 r) (pc7 r) (pc8 r) (pc9 r) (pc10 r) (pc11 r) (pc12 r) (pc13 r) (pc14 r) (pc15 r) ?_ (pc16 r) (pc50 r) (pc17 r) (pc17 r) (pc18 r) ?_ ?_ ?_ ?_ ?_ (pc19 r) (pc20 r) (pc21 r) ?_ ?_ (pc23 r) (pc25 r) (pc26 r) ?_ (pc30 r) ?_ (pc31 r) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (pc33 r) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (pc37 r) ?_ ?_ ?_ (pc36 r) (pc51 r) (pc52 r) (pc44 r) (pc46 r) ?_ ?_ ?_ ?_ (pc53 r) (pc39 r) (pc54 r) ?_ (pc55 r) (pc34 r) ?_ (pc47 r) (pc56 r) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (pc40 r) (pc42 r) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (pc57 r) ?_ ?_ ?_ ?_ ?_ ?_ (pc58 r) ?_
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r45;omega
 ·clear * - r47;omega
 ·clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
 ·clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
 ·clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
 ·clear * - r18 r23 r44 r7;omega
 ·clear * - r18 r23 r44 r6 r7 r9;omega
 ·clear * - r0 r18 r27 r29 r43 r44 r7;omega
 ·clear * - r18 r25 r43;omega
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
 ·clear * - tv;omega
 ·clear * - tw;omega
 ·clear * - ex ey je op we;omega
 ·clear * - previous;omega
 ·clear * - pa;omega
 ·clear * - pb;omega
 ·clear * - pc;omega
 ·clear * - pd;omega
 ·clear * - pe;omega
 ·clear * - ;omega
 ·clear * - ex ey je op we;omega
 ·clear * - na;omega
 ·clear * - r18 r30 r32;omega
 ·clear * - ;omega
 ·clear * - na r18 r30;omega
 ·clear * - na r32;omega
 ·clear * - na r32;omega
 ·clear * - eu na r18 r30;omega
 ·clear * - eu na;omega
 ·clear * - r18 r30;omega
 ·clear * - ;omega
 ·clear * - r32;omega
 ·clear * - na;omega
 ·clear * - r18 r30 r32;omega
 ·clear * - eu na;omega
 ·clear * - eu na;omega
 ·clear * - ;omega
 ·clear * - r18 r30;omega
 ·clear * - eu na;omega
 ·clear * - eu na;omega
 ·clear * - na r32;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r32;omega
 ·clear * - eu na;omega
 ·clear * - eu na;omega
 ·clear * - ;omega
 ·clear * - eu na;omega
 ·clear * - eu na;omega
 ·clear * - eu na;omega
 ·clear * - na;omega
 ·clear * - na;omega
 ·clear * - eu na r18 r30;omega
 ·clear * - ;omega
 ·clear * - eu na;omega
end
section
set_option maxHeartbeats 4032000
open ucs
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w:ℤ}
theorem row_h (r:Cell .tilt o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .tilt k l s a d o i b yy P R H T v):
 0≤grade .tilt k l s a d o (a%2) i b yy P R H T v w:=by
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
 clear * - r eu ex ey ez na nb nc nd ne nf ng nh ni nj nk previous r0 r13 r15 r18 r19 r23 r25 r27 r29 r32 r41 r42 r43 r44 r45 r5 r6 r7 r8 tw ty tz
 refine tree_h (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((yr)%4)) (rB:=((xr)%4)) (rC:=((uu)%4)) (pc48 r) (pc49 r) (pc0 r) (pc1 r) (pc2 r) (pc3 r) (pc4 r) (pc5 r) (pc6 r) (pc7 r) (pc8 r) (pc9 r) (pc10 r) (pc11 r) (pc12 r) (pc13 r) (pc14 r) (pc15 r) ?_ (pc16 r) (pc50 r) (pc17 r) (pc17 r) (pc18 r) ?_ ?_ ?_ ?_ (pc19 r) ?_ (pc22 r) (pc23 r) (pc25 r) (pc26 r) ?_ (pc27 r) (pc28 r) (pc29 r) (pc30 r) ?_ ?_ ?_ ?_ (pc31 r) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (pc47 r) (pc56 r) (pc40 r) (pc36 r) (pc51 r) (pc52 r) ?_ ?_ ?_ (pc53 r) (pc54 r) (pc35 r) (pc46 r) (pc42 r) ?_ ?_ (pc59 r) ?_ ?_ ?_ (pc39 r) ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r45;omega
 ·clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
 ·clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
 ·clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
 ·clear * - r18 r23 r44 r7;omega
 ·clear * - r0 r18 r27 r29 r43 r44 r7;omega
 ·clear * - r18 r25 r43;omega
 ·clear * - r18 r25 r43;omega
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
 ·clear * - ty;omega
 ·clear * - tz;omega
 ·clear * - tw;omega
 ·clear * - na nb nc nd ne nf ni;omega
 ·clear * - na nb nc nd ne nf nj;omega
 ·clear * - na nb nc nd ne nf nk;omega
 ·clear * - previous;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf ni;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf nj;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf nk;omega
 ·clear * - ne;omega
 ·clear * - nd;omega
 ·clear * - na nb nc nd ne nf nh;omega
 ·clear * - na nb nc nd ne nf ng;omega
 ·clear * - nf;omega
 ·clear * - ne;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex nc;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - nc;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - nc r32;omega
 ·clear * - ex ey nc nd;omega
 ·clear * - ex nc nf;omega
 ·clear * - na nb nc nd ne nf ng;omega
end
section
set_option maxHeartbeats 4494000
open ucs
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w:ℤ}
theorem row_c (r:Cell .qa o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .qa k l s a d o i b yy P R H T v):
 0≤grade .qa k l s a d o (a%2) i b yy P R H T v w:=by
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
 clear * - r eu ex ey ez je nb nd ne op previous r0 r13 r15 r18 r23 r25 r27 r29 r32 r43 r44 r45 r47 r5 r6 r7 r9 tv tw tx ty tz we
 refine tree_c (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%2)) (rB:=((xr+uu)%2)) (rC:=((xr)%2)) (rD:=((yr)%2)) (pc48 r) (pc49 r) (pc1 r) (pc2 r) (pc3 r) (pc4 r) (pc5 r) (pc6 r) (pc7 r) (pc8 r) (pc10 r) (pc11 r) (pc12 r) (pc13 r) (pc14 r) (pc15 r) ?_ (pc16 r) (pc50 r) (pc17 r) (pc17 r) ?_ ?_ ?_ ?_ (pc19 r) (pc20 r) ?_ ?_ (pc22 r) (pc23 r) (pc24 r) (pc25 r) (pc26 r) ?_ ?_ ?_ (pc31 r) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (pc60 r) (pc32 r) (pc33 r) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (pc37 r) ?_ ?_ ?_ ?_ (pc38 r) (pc47 r) (pc56 r) (pc40 r) (pc36 r) (pc42 r) (pc52 r) ?_ ?_ ?_ ?_ ?_ ?_ (pc46 r) ?_ (pc59 r) ?_ ?_ ?_ (pc53 r) (pc39 r) ?_ ?_ (pc57 r) ?_ ?_ ?_ ?_ ?_ ?_ (pc58 r) ?_ ?_ ?_
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r45;omega
 ·clear * - r47;omega
 ·clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
 ·clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
 ·clear * - r18 r23 r44 r7;omega
 ·clear * - r18 r23 r44 r6 r7 r9;omega
 ·clear * - r0 r18 r27 r29 r43 r44 r7;omega
 ·clear * - r18 r25 r43;omega
 ·clear * - r18 r25 r43;omega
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
 ·clear * - tv;omega
 ·clear * - tw;omega
 ·clear * - nb;omega
 ·clear * - nd;omega
 ·clear * - previous;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - nb;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - nd;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ne;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ex;omega
 ·clear * - ;omega
 ·clear * - r32;omega
 ·clear * - ;omega
 ·clear * - ex ey je op we;omega
 ·clear * - r32;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - eu ex;omega
 ·clear * - eu ex ey je op we;omega
 ·clear * - eu ex ey je op we;omega
 ·clear * - ;omega
 ·clear * - eu ex ey je op we;omega
 ·clear * - r32;omega
 ·clear * - r32;omega
 ·clear * - ;omega
end
section
set_option maxHeartbeats 3600000
open ucs
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w:ℤ}
section
theorem row_g (r:Cell .eb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .eb k l s a d o i b yy P R H T v):
 0≤grade .eb k l s a d o (a%2) i b yy P R H T v w:=by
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
 clear * - r eu ex ey ez je na nb nc nd ne nf ng nh op pc pd pe previous r0 r13 r15 r18 r19 r23 r25 r27 r29 r41 r42 r43 r44 r45 r47 r5 r6 r7 r8 tu tv tz we
 refine tree_g (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%4)) (pc48 r) (pc49 r) (pc1 r) (pc2 r) (pc3 r) (pc4 r) (pc5 r) (pc6 r) (pc7 r) (pc9 r) (pc10 r) (pc11 r) (pc12 r) (pc13 r) (pc14 r) (pc15 r) ?_ (pc16 r) (pc50 r) (pc17 r) (pc17 r) (pc18 r) ?_ ?_ ?_ ?_ (pc19 r) (pc20 r) (pc21 r) ?_ (pc22 r) (pc23 r) (pc24 r) (pc25 r) (pc26 r) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (pc47 r) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (pc42 r) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r45;omega
 ·clear * - r47;omega
 ·clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
 ·clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
 ·clear * - r18 r23 r44 r7;omega
 ·clear * - r0 r18 r27 r29 r43 r44 r7;omega
 ·clear * - r18 r25 r43;omega
 ·clear * - r18 r19 r41 r43 r8;omega
 ·clear * - r18 r19 r42 r43;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - ez;omega
 ·clear * - tz;omega
 ·clear * - tu;omega
 ·clear * - tv;omega
 ·clear * - ex ey je op we;omega
 ·clear * - previous;omega
 ·clear * - pc;omega
 ·clear * - pd;omega
 ·clear * - pe;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ex ey je na nb nc nd ne nf ng nh op we;omega
 ·clear * - ex ey je na nb nc nd ne nf ng nh op we;omega
 ·clear * - ex ey je na nb nc nd ne nf ng nh op we;omega
 ·clear * - ex ey je na nb nc nd ne nf ng nh op we;omega
 ·clear * - ex ey je na nb nc nd ne nf ng nh op we;omega
 ·clear * - ex ey je na nb nc nd ne nf ng nh op we;omega
 ·clear * - ex ey je na nb nc nd ne nf ng nh op we;omega
 ·clear * - ex ey je na nb nc nd ne nf ng nh op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je na nb nc nd ne nf ng nh op we;omega
 ·clear * - ex ey je na nb nc nd ne nf ng nh op we;omega
 ·clear * - ex ey je na nb nc nd ne nf ng nh op we;omega
 ·clear * - ex ey je na nb nc nd ne nf ng nh op we;omega
 ·clear * - ex ey je na nb nc nd ne nf ng nh op we;omega
 ·clear * - ex ey je na nb nc nd ne nf ng nh op we;omega
 ·clear * - ex ey je na nb nc nd ne nf ng nh op we;omega
 ·clear * - ex ey je na nb nc nd ne nf ng nh op we;omega
end
section
theorem row_l (r:Cell .eight o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .eight k l s a d o i b yy P R H T v):
 0≤grade .eight k l s a d o (a%2) i b yy P R H T v w:=by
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
 clear * - r eu ex ey ez je op pa pb pc pd pe previous r0 r13 r15 r18 r19 r23 r25 r27 r29 r32 r41 r43 r44 r45 r47 r5 r6 r7 r8 r9 tv we
 suffices hsol:0≤7*k-l-7*s+2*a+3*d-o-(a%2)+23*i-8*b+R+H by simp only[grade];clear * - hsol;omega
 refine tree_l (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (pc49 r) (pc0 r) (pc1 r) (pc2 r) (pc3 r) (pc4 r) (pc5 r) (pc6 r) (pc7 r) (pc8 r) (pc9 r) (pc10 r) (pc11 r) (pc12 r) (pc13 r) (pc14 r) (pc15 r) ?_ (pc16 r) (pc17 r) (pc17 r) (pc18 r) ?_ ?_ ?_ (pc19 r) (pc20 r) (pc21 r) ?_ ?_ (pc22 r) (pc23 r) (pc24 r) (pc25 r) (pc26 r) ?_ (pc28 r) (pc29 r) ?_ ?_ ?_ (pc31 r) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (pc60 r) ?_ ?_ ?_ ?_ ?_ ?_ (pc37 r) ?_ (pc47 r) (pc40 r) (pc41 r) (pc43 r) ?_ (pc39 r) ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r45;omega
 ·clear * - r47;omega
 ·clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
 ·clear * - r18 r23 r44 r7;omega
 ·clear * - r18 r23 r44 r6 r7 r9;omega
 ·clear * - r0 r18 r27 r29 r43 r44 r7;omega
 ·clear * - r18 r25 r43;omega
 ·clear * - r18 r25 r43;omega
 ·clear * - r18 r19 r41 r43 r8;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - tv;omega
 ·clear * - previous;omega
 ·clear * - pa;omega
 ·clear * - pd;omega
 ·clear * - pb;omega
 ·clear * - pc;omega
 ·clear * - pe;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ex ey je op r32 we;omega
 ·clear * - ex ey je op r32 we;omega
 ·clear * - ex ey je op r32 we;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ex ey je op we;omega
end
section
theorem row_d (r:Cell .qb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .qb k l s a d o i b yy P R H T v):
 0≤grade .qb k l s a d o (a%2) i b yy P R H T v w:=by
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
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨na,nb,⟨nc,nd⟩⟩:=he
 subst zd
 clear * - r eu ex ey ez je nc nd op pa pb previous r0 r13 r15 r18 r19 r23 r25 r27 r29 r42 r43 r44 r45 r5 r6 r7 tu tw ty we
 refine tree_d (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rB:=((xr)%2)) (rC:=((yr)%2)) (pc48 r) (pc0 r) (pc1 r) (pc2 r) (pc3 r) (pc4 r) (pc6 r) (pc7 r) (pc8 r) (pc9 r) (pc10 r) (pc11 r) (pc12 r) (pc13 r) (pc14 r) (pc15 r) ?_ (pc16 r) (pc50 r) (pc17 r) (pc17 r) (pc18 r) ?_ ?_ ?_ ?_ (pc19 r) (pc21 r) ?_ (pc23 r) (pc25 r) (pc26 r) ?_ (pc27 r) (pc28 r) ?_ ?_ (pc31 r) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (pc33 r) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (pc37 r) ?_ ?_ (pc38 r) (pc47 r) (pc40 r) (pc42 r) ?_ ?_ ?_ (pc55 r) (pc45 r) ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r45;omega
 ·clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
 ·clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
 ·clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
 ·clear * - r18 r23 r44 r7;omega
 ·clear * - r0 r18 r27 r29 r43 r44 r7;omega
 ·clear * - r18 r25 r43;omega
 ·clear * - r18 r19 r42 r43;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - ez;omega
 ·clear * - ty;omega
 ·clear * - tu;omega
 ·clear * - tw;omega
 ·clear * - ex ey je op we;omega
 ·clear * - nc;omega
 ·clear * - nd;omega
 ·clear * - previous;omega
 ·clear * - pa;omega
 ·clear * - pb;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - nc;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ;omega
 ·clear * - ex;omega
end
end
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
set_option maxRecDepth 6400
set_option maxHeartbeats 1700000
open ucs
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w:ℤ}
section
set_option maxHeartbeats 3900000 in
theorem row_e (r:Cell .lg o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w):
 0≤grade .lg k l s a d o (a%2) i b yy P R H T v w:=by
 simp only[grade]
 have r0:=r.data.site
 have r3:=r.bs
 have r5:=r.data.leading
 have r6:=r.data.middle
 have r7:=r.data.factor
 have r8:=r.data.wronskian
 have r9:=r.data.plane
 have r11:=r.data.determinant
 have r12:=r.data.companion
 have r17:=r.data.denominator
 have r23:=r.data.quartic
 have r25:=r.data.second_companion
 have r27:=r.g0
 have r29:=r.node
 have r30:=r.par
 have r32:=r.ke
 have r34:=r.h0
 have r38:=r.tp
 have r39:=r.ro
 obtain ⟨r43,r44,r45,r46,r47,dy⟩:=r.ze rfl
 obtain ⟨J,W,r48,r49,op⟩:=loc_old r.raw rfl
 simp only[Tag.route,Route.point] at op
 obtain ⟨r50,r51,r52⟩:=op
 have r53:=r.tr
 have r54:=r.hh
 subst zd
 clear * - r0 r11 r12 r17 r23 r25 r27 r29 r3 r30 r32 r34 r38 r39 r44 r45 r48 r49 r5 r51 r52 r53 r54 r6 r7 r8 r9
 grind (liaSteps:=96465) (splits:=44) -ring
end
section
theorem row_p (r:Cell .np o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w):
 0≤grade .np k l s a d o (a%2) i b yy P R H T v w:=by
 simp only[grade]
 have r0:=r.data.site
 have r6:=r.data.middle
 have r7:=r.data.factor
 have r8:=r.data.wronskian
 have r9:=r.data.plane
 have r10:=r.data.plane_upper
 have r12:=r.data.companion
 have r13:=r.data.source
 have r15:=r.data.second_source
 have r18:=r.data.second_factor
 have r23:=r.data.quartic
 have r24:=r.data.fourth
 have r38:=r.tp
 have r39:=r.ro
 obtain ⟨r43,r44,r45,r46⟩:=r.nz rfl
 have r47:=r.tr
 have r48:=r.hh
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,t1,t2,spec⟩:=r.raw.atPlace
 have ext₀:=spec.prod rfl
 clear * - ex ext₀ r0 r10 r12 r13 r15 r18 r23 r24 r38 r39 r43 r44 r45 r46 r47 r48 r6 r7 r8 r9
 grind -ring
end
section
theorem row_s (r:Cell .ns o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w):
 0≤grade .ns k l s a d o (a%2) i b yy P R H T v w:=by
 simp only[grade]
 have r3:=r.bs
 have r5:=r.data.leading
 have r6:=r.data.middle
 have r8:=r.data.wronskian
 have r9:=r.data.plane
 have r10:=r.data.plane_upper
 have r11:=r.data.determinant
 have r12:=r.data.companion
 have r18:=r.data.second_factor
 have r20:=r.data.polar
 have r30:=r.par
 obtain ⟨r43,r44,r45,r46⟩:=r.nz rfl
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,t1,t2,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨hg,hh,hx,hy,hu,hz⟩:=he
 clear * - ex hg hh hu hx hy hz r10 r11 r12 r18 r20 r3 r30 r44 r46 r5 r6 r8 r9
 grind -ring
end
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
theorem charge {c:Tag} {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w:ℤ} (r:Cell c o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)
 (p:Prior c k l s a d o i b yy P R H T v):0≤grade c k l s a d o (a%2) i b yy P R H T v w:=by
 cases c with
 | pa=>exact row_a r p
 | pb=>exact row_b r p
 | qa=>exact row_c r p
 | qb=>exact row_d r p
 | lg=>exact row_e r
 | ea=>exact row_f r p
 | eb=>exact row_g r p
 | tilt=>exact row_h r p
 | ha=>exact row_i r p
 | hb=>exact row_j r p
 | four=>exact row_k r p
 | eight=>exact row_l r p
 | np=>exact row_p r
 | nq=>exact row_q r p
 | nr=>exact row_r r p
 | ns=>exact row_s r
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
local notation "∂" => rationalDerivative
local notation "deg" => spatialDegree
attribute [local irreducible] Ndom
private theorem nz38 (p:K[X]) (pn:p≠0):planeMap p≠0:=
 fun z=> pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
variable {D:ubN} {s:ubh D} {p q:K[X]} {R T:E} {r:K[X]}
 {A:NativeAlphaData s p q R T} {c:Tag} {v w:G}
theorem uCNg (A:NativeAlphaData s p q R T) (bn:D.gj 1≠0):
 4*(height A+(A.layer.den.natDegree:ℤ))≤ ((D.gj 2).natDegree:ℤ)+(((D.gj 1).natDegree:ℤ)-2097152)-
  2*deg A.layer.next:=by
 have Mn:Ndom≠0:=by
  intro z
  have d:=udu
  rw[z,natDegree_zero] at d
  omega
 have Yne:planeMap A.Y≠0 :=
  nz38 _ (uic (c:=C A.eta) A.layer.coprime).ne_zero
 have fac:udN D=A.layer.next^2*planeMap A.Y:=A.layer.factor
 have degree:=congrArg spatialDegree fac
 unfold udN at degree
 rw[ufz (nz38 _ (mul_ne_zero D.ucc bn)) (nz38 _ Mn),
   uc8 (pow_ne_zero 2 A.layer.next_ne) Yne,udA A.layer.next_ne,
   spatialDegree_algebraMap,spatialDegree_algebraMap,spatialDegree_algebraMap,
   natDegree_mul D.ucc bn,udu] at degree
 have ybound38:4*max A.layer.num.natDegree A.layer.den.natDegree≤ A.Y.natDegree :=
  uAZZ (C A.eta) A.layer.num A.layer.den (natDegree_C _) A.layer.den_ne
 unfold height
 omega
private theorem uAFs (A:NativeAlphaData s p q R T):524288≤A.nu.natDegree:=by
 let U:=((Polynomial.X:K[X])+(C A.eta)^2*Polynomial.X^2)
 have right:((C A.gamma)^4*U).natDegree≤2:=by
  have t:U.natDegree≤2:=by
   have a:=natDegree_add_le (Polynomial.X:K[X]) ((C A.eta)^2*Polynomial.X^2)
   have b:=natDegree_mul_le (p:=(C A.eta)^2) (q:=(Polynomial.X:K[X])^2)
   simp only[natDegree_pow,natDegree_C,natDegree_X,mul_zero,zero_add,mul_one] at a b
   exact a.trans (max_le (by decide) b)
  have d:=natDegree_mul_le (p:=(C A.gamma)^4) (q:=U)
  rw[natDegree_pow,natDegree_C,mul_zero,zero_add] at d
  exact d.trans t
 have form:Ndom=A.nu^4+(C A.gamma)^4*U:=A.loc
 have d:=natDegree_add_le (A.nu^4) ((C A.gamma)^4*U)
 rw[←form,udu,natDegree_pow] at d
 omega
theorem exactT (A:NativeAlphaData s p q R T) (Rn:R≠0) (Tn:T≠0)
  (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (large:NativeAlphaData.bound4 D s-2097152<4*spatialDegree R)
  (ts:spatialDegree T+524288 ≤ spatialDegree R):
  deg R=deg T+524288:=by
 have pair:=A.u2l Tn norm
 have exactHigh:A.nu.natDegree=524288:=by
  have hb:=uAFs A
  let U:=((Polynomial.X:K[X])+(C A.eta)^2*Polynomial.X^2)
  have right:((C A.gamma)^4*U).natDegree≤2:=by
   have t:U.natDegree≤2:=by
    have a:=natDegree_add_le (Polynomial.X:K[X]) ((C A.eta)^2*Polynomial.X^2)
    have b:=natDegree_mul_le (p:=(C A.eta)^2) (q:=(Polynomial.X:K[X])^2)
    simp only[natDegree_pow,natDegree_C,natDegree_X,mul_zero,zero_add,mul_one] at a b
    exact a.trans (max_le (by decide) b)
   have d:=natDegree_mul_le (p:=(C A.gamma)^4) (q:=U)
   rw[natDegree_pow,natDegree_C,mul_zero,zero_add] at d
   exact d.trans t
  have form:Ndom=A.nu^4+(C A.gamma)^4*U:=A.loc
  have hi:((C A.gamma)^4*U).natDegree<(A.nu^4).natDegree:=by rw[natDegree_pow]; omega
  have d:=natDegree_add_eq_left_of_natDegree_lt hi
  rw[←form,udu,natDegree_pow] at d
  omega
 have nn:planeMap A.nu≠0:=by
  intro z
  have nu:A.nu=0:=(IsFractionRing.injective K[X] E) (by simpa [planeMap] using z)
  rw[nu,natDegree_zero] at exactHigh
  omega
 have lo:spatialDegree R ≤ spatialDegree T+524288:=by
  by_contra! h
  have hi:spatialDegree (planeMap A.nu*T)<spatialDegree R:=by
   rw[uc8 nn Tn,spatialDegree_algebraMap,exactHigh]
   omega
  obtain ⟨un,eq⟩:=usV (mul_ne_zero nn Tn) Rn hi
  rw[add_comm] at un eq
  have low:=pair.2.resolve_left un
  omega
 exact le_antisymm lo ts
theorem uAzp
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (hp:A.P=0):height A=(max B.num.natDegree B.den.natDegree:ℤ)-A.layer.den.natDegree:=by
 obtain ⟨u,un,hd,hn,_⟩:=A.u1t B hp
 have mult (p:K[X]):(C u*p).natDegree=p.natDegree:=by
  by_cases h:p=0
  ·rw[h,mul_zero]
  rw[natDegree_mul (C_ne_zero.mpr un) h,natDegree_C,zero_add]
 rw[hd,hn,mult,mult]
 rfl
theorem Pass.old (j:Pass A r c v w)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q):
 A.P=0→v≠0 ∧
   spatialDegree v≤c.route.cap ((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)
    ((max B.num.natDegree B.den.natDegree:ℤ)-A.layer.den.natDegree) (spatialDegree R) ∧
   ∀ x:L,
    let o:=ord x (ext A.layer.next)
    let l:= -ord x (ext (ud5 s q r))
    let a:=ord x (ext (planeMap (D.gj 2)))
    let g:=ord x (ext (planeMap A.G))
    let z:=ord x (ext (planeMap B.den))
    let H:=ord x (ext (udG p q r))
    ∃ J W:ℤ,2*J=o-l+2*z-2*a∧2*W=H-2*a ∧
     c.route.point (g-z) J W (ord x (ext R)) (ord x (ext T)) (ord x v):=by
 intro hp
 refine ⟨j.vn,by rw[←uAzp B hp];exact j.vc,?_⟩
 intro x
 obtain ⟨u,un,hd,_⟩:=A.u1t B hp
 have eq:ord x (ext (planeMap B.den))=ord x (ext (planeMap A.layer.den)):=by
  rw[hd,map_mul,map_mul,ord_mul x ((_root_.map_ne_zero ext).mpr (nz38 _ (C_ne_zero.mpr un)))
   ((_root_.map_ne_zero ext).mpr (nz38 _ A.layer.den_ne)),uiZ,zero_add]
 dsimp only
 rw[eq]
 exact loc_old (j.atSite x) (j.same.mpr hp)
theorem uBly (A:NativeAlphaData s p q R T)
  (p0:s.P0≠0) (qn:q≠0) (r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4) (o:ℤ)
  (fo:o=deg A.layer.next+2*(A.layer.den.natDegree:ℤ))
  (dq:(q.natDegree:ℤ)=1048576+o):
  2*distance A=deg (planeMap q*ud5 s q r)-2*o:=by
 have pn:=A.phi_ne r p0 p2 q2 r2 norm
 have un:=ukT s p0 q r q2 r2
 rw[uc8 (nz38 _ qn) un,spatialDegree_algebraMap,A.shifted_eq r p2 q2 r2 norm,
   uc8 A.layer.next_ne (pow_ne_zero 2 pn),udA pn]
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
private theorem nz (p:K[X]) (pn:p≠0):planeMap p≠0:=
 fun z=> pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
attribute [local irreducible] Ndom
private noncomputable def support (u:G):Finset L:=
 (ratModel u).num.roots.toFinset∪(ratModel u).denom.roots.toFinset
private theorem ujZ (u:E) (un:u≠0) (s:Finset L) (h:support (ext u)⊆s):
  (∑ x∈s,ord x (ext u))=spatialDegree u:=by
 rw[ujp _ _ (Finset.subset_union_left.trans h) (Finset.subset_union_right.trans h)]
 exact uec jK u un
theorem collect {D:ubN} {s:ubh D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0) (r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Rn:R≠0) (Tn:T≠0) (Φn:A.secondPhi B≠0)
  (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<531380)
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
  0≤grade c k l pole a d o z i b y (spatialDegree A.P) (spatialDegree R) D.n3 (spatialDegree T)
   (c.route.cap ((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T) (height A) (spatialDegree R))
   (slit72 c (c.limit (NativeAlphaData.bound4 D s) (distance A) (height A))
    (a+2*spatialDegree R-(k+4*(D.n3:ℤ))/2) (height A+spatialDegree R-distance A)):=by
 let k:=udG p q r
 let u:=ud5 s q r
 let a:=planeMap (D.gj 2)
 let Φ:=ext (A.secondPhi B)
 let pΦ:=(ratModel Φ).denom.roots.toFinset
 let S₁:=support (ext k)∪support (ext u)
 let S₂:=support (ext B.next)∪(support (ext A.P)∪support (ext a))
 let lead:=((D.gj 2).map jK).roots.toFinset
 let S₃:=(pΦ∪uil D)∪((ui8 D∪lead)∪support (ext A.layer.next))
 let den:=planeMap A.layer.den
 let S₄:=support (ext den)∪(support v∪((support (ext R)∪support (ext T))∪support w))
 let set:=(S₁∪S₂)∪(S₃∪S₄)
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
 have c₃:S₃⊆set:=Finset.subset_union_left.trans Finset.subset_union_right
 have c₄:S₄⊆set:=Finset.subset_union_right.trans Finset.subset_union_right
 have cd:support (ext den)⊆set:=Finset.subset_union_left.trans c₄
 have cv:support v⊆set:=Finset.subset_union_left.trans (Finset.subset_union_right.trans c₄)
 have crt:support (ext R)∪support (ext T)⊆set:=
  Finset.subset_union_left.trans (Finset.subset_union_right.trans (Finset.subset_union_right.trans c₄))
 have cw:support w⊆set:=
  Finset.subset_union_right.trans (Finset.subset_union_right.trans (Finset.subset_union_right.trans c₄))
 have cr:support (ext R)⊆set:=Finset.subset_union_left.trans crt
 have tsT:=ujZ T Tn set (Finset.subset_union_right.trans crt)
 have rs:=ujZ R Rn set cr
 have ct:pΦ⊆set:=Finset.subset_union_left.trans (Finset.subset_union_left.trans c₃)
 have cc:uil D⊆set:=Finset.subset_union_right.trans (Finset.subset_union_left.trans c₃)
 have co:ui8 D∪lead⊆set:=Finset.subset_union_left.trans (Finset.subset_union_right.trans c₃)
 have cl:support (ext A.layer.next)⊆set:=Finset.subset_union_right.trans (Finset.subset_union_right.trans c₃)
 have ks:=ujZ k (ukF s p q r p2 q2 r2) set ck
 have us:=ujZ u (ukT s p0 q r q2 r2) set cu
 have fs:=ujZ B.next B.next_ne set cf
 have ts:=uxK Φ set ct
 have three:=uo9 D cap set cc
 have slots:=umP D set
 have asum:=ujZ a (nz _ D.ucc) set ca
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
 have bs:(∑ x∈set,b x)=(D.n1:ℤ):=urE D set (Finset.subset_union_left.trans co)
 have ls:=ujZ A.layer.next A.layer.next_ne _ cl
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
  have h:=ujZ den (nz _ A.layer.den_ne) set cd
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
  exact ujZ A.P h set cp
 have row (x:L) (_:x∈set):
   0≤grade c (val x) (-ord x (ext u)) (pole x) (ord x (ext a)) (ord x (ext B.next))
    (ord x (ext A.layer.next)) (odd x) (ucY D x) (b x) (ord x (ext den))
    (ord x (ext A.P)) (ord x (ext R)) (udQ D x) (ord x (ext T)) (ord x v) (ord x w):=by
  obtain ⟨e,m,π₀,rw₀⟩:=site A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive x j
  rw[pn]
  exact charge rw₀ (prior A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive x j)
 have cost:=Finset.sum_nonneg row
 have form:=uCMo c set val (fun x=> -ord x (ext u)) pole (fun x=> ord x (ext a))
    (fun x=>ord x (ext B.next)) (fun x=>ord x (ext A.layer.next)) odd (ucY D) b
    (fun x=>ord x (ext den)) (fun x=>ord x (ext A.P)) (fun x=>ord x (ext R)) (udQ D)
    (fun x=>ord x (ext T)) (fun x=>ord x v) (fun x=>ord x w)
 rw[form,vs,Finset.sum_neg_distrib,us,zs,asum',fs,ls,osum,bs,ds,ps,rs,three,tsT,dv,dw] at cost
 exact uCMn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cost slots j.vc (by simpa only[sub_add_cancel] using j.lc72)
end
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end UnitCpTotal60
