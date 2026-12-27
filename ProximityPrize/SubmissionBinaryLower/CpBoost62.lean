import ProximityPrize.SubmissionBinaryLower.BoostArithmeticR62
import ProximityPrize.SubmissionBinaryLower.BoostArithmeticQ62
import ProximityPrize.SubmissionBinaryLower.BoostArithmeticI62
import ProximityPrize.SubmissionBinaryLower.BoostArithmeticK62
import ProximityPrize.SubmissionBinaryLower.CpBonus61
set_option Elab.async false

set_option linter.all false

open ProximityPrize.SubmissionBinaryLower.IntSum67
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
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 4 (.leaf a) (.branch 5 (.leaf d) (.leaf o)))) (.branch 9 (.branch 7 (.leaf z) (.branch 8 (.leaf i) (.leaf b))) (.branch 10 (.leaf yy) (.branch 11 (.leaf R) (.leaf H))))) (.branch 18 (.branch 15 (.branch 13 (.leaf T) (.branch 14 (.leaf w) (.leaf g))) (.branch 16 (.leaf e) (.branch 17 (.leaf m) (.leaf π₀)))) (.branch 21 (.branch 19 (.leaf xr) (.branch 20 (.leaf yr) (.leaf uu))) (.branch 23 (.branch 22 (.leaf zz) (.leaf rA)) (.branch 24 (.leaf rB) (.leaf rC))))))
  (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 1 row68_79 (.branch 2 row68_33 row68_45)) (.branch 4 row68_43 (.branch 5 row68_80 row68_22))) (.branch 9 (.branch 7 row68_0 (.branch 8 row68_8 row68_13)) (.branch 10 row68_453 (.branch 11 row68_227 row68_24)))) (.branch 18 (.branch 15 (.branch 13 row68_5 (.branch 14 row68_2 row68_3)) (.branch 16 row68_108 (.branch 17 row68_26 row68_114))) (.branch 21 (.branch 19 row68_70 (.branch 20 row68_28 (.leaf (.le (.num 0) (.add (.mulL 2 (.var 13)) (.var 22)))))) (.branch 22 row68_123 (.branch 23 row68_260 row68_10))))) (.branch 36 (.branch 30 (.branch 27 (.branch 25 row68_37 (.branch 26 row68_19 row68_55)) (.branch 28 row68_9 (.branch 29 row68_63 row68_52))) (.branch 33 (.branch 31 row68_628 (.branch 32 row68_536 row68_399)) (.branch 34 row68_180 (.branch 35 row68_27 row68_17)))) (.branch 42 (.branch 39 (.branch 37 row68_651 (.branch 38 row68_35 row68_23)) (.branch 40 row68_29 (.branch 41 row68_7 row68_4))) (.branch 45 (.branch 43 row68_397 (.branch 44 row68_533 row68_6)) (.branch 47 (.branch 46 row68_60 row68_1) (.branch 48 (.leaf (.lt (.add (.add (.sub (.add (.add (.sub (.var 0) (.var 1)) (.mulL 2 (.var 3))) (.mulL 2 (.var 4))) (.mulL 4 (.var 6))) (.mulL 7 (.var 7))) (.var 13)) (.num 0))) (.leaf (.le (.add (.add (.sub (.add (.add (.sub (.var 0) (.var 1)) (.mulL 2 (.var 3))) (.mulL 2 (.var 4))) (.mulL 4 (.var 6))) (.mulL 7 (.var 7))) (.var 13)) (.neg (.num 1))))))))))
  (.step 2 (.sum 15 7 0x5179e290c48188990730022402) (.step 22 (.sum 14 7 0x200480b0c443121c525182458) (.step 28 (.step 31 (.step 15 (.sum 14 9 0x804302081e508082c30ba83820f8c46) (.sum 18 12 0xd178145a07148a44a071203c443c0fbe03814078a410210208004)) (.step 0 (.sum 15 8 0x4000304920c141c207c9148a307458) (.step 10 (.step 15 (.step 3 (.sum 14 14 0xa011006302140a5030c124051c182078c4c9149460b16145c) (.step 18 (.step 42 (.sum 16 12 0x8004e41830241c2e1c32244424481c4e6450c05444602458) (.step 17 (.step 29 (.sum 15 14 0x18022006281090306091022484c40b201d144c88a58150a306458) (.step 30 (.sum 16 15 0x700460065408a40c0c1210226426102c4436403c4442144c205414606458) (.sum 16 17 0x10046006b408440c941c5024642624286c2ea03a203c6c46444c2c4e545244604458))) (.sum 15 12 0x600850212060c124028506100f1022886c9148a306458))) (.sum 15 14 0x2802400668119030609201428308092213142e288c5130a302458))) (.step 21 (.sum 16 12 0x8004240c1c1220146418141a301e102a342e645234609458) (.step 32 (.sum 16 12 0x345e2c521c481c4420404430242e202a241c841820044000) (.sum 16 16 0x68042c08540c0c10181e5426282b102c28400c4c0c4e24506c5224601456b458)))) (.sum 15 9 0x20001824805120c141c207c9148a307458)))) (.sum 14 7 0x200490620383110c487149460))))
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
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf k) (.leaf l)) (.branch 3 (.leaf s) (.branch 4 (.leaf a) (.leaf d)))) (.branch 8 (.branch 6 (.leaf o) (.branch 7 (.leaf z) (.leaf i))) (.branch 9 (.leaf b) (.branch 10 (.leaf yy) (.leaf R))))) (.branch 17 (.branch 14 (.branch 12 (.leaf H) (.branch 13 (.leaf T) (.leaf v))) (.branch 15 (.leaf g) (.branch 16 (.leaf e) (.leaf m)))) (.branch 20 (.branch 18 (.leaf π₀) (.branch 19 (.leaf xr) (.leaf yr))) (.branch 21 (.leaf uu) (.branch 22 (.leaf zz) (.leaf rA))))))
  (.branch 18 (.branch 9 (.branch 4 (.branch 2 (.branch 1 row68_19 row68_7) (.branch 3 row68_206 row68_6)) (.branch 6 (.branch 5 row68_27 row68_180) (.branch 7 row68_13 (.branch 8 row68_81 row68_5)))) (.branch 13 (.branch 11 (.branch 10 row68_258 row68_622) (.branch 12 row68_79 row68_11)) (.branch 15 (.branch 14 row68_60 row68_448) (.branch 16 row68_90 (.branch 17 row68_24 row68_283))))) (.branch 27 (.branch 22 (.branch 20 (.branch 19 row68_40 row68_17) (.branch 21 row68_15 row68_25)) (.branch 24 (.branch 23 row68_8 row68_2) (.branch 25 row68_28 (.branch 26 row68_18 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.add (.add (.sub (.add (.sub (.mulL 253 (.var 0)) (.mulL 254 (.var 2))) (.mulL 260 (.var 3))) (.mulL 180 (.var 4))) (.mulL 234 (.var 5))) (.mulL 180 (.var 6))) (.mulL 660 (.var 7))) (.mulL 240 (.var 8))) (.mulL 50 (.var 9))) (.mulL 100 (.var 11))) (.mulL 100 (.var 13))))))))) (.branch 31 (.branch 29 (.branch 28 row68_652 row68_226) (.branch 30 row68_0 row68_1)) (.branch 33 (.branch 32 row68_396 row68_10) (.branch 34 row68_33 (.branch 35 (.leaf (.lt (.add (.add (.add (.sub (.add (.sub (.mulL 2 (.var 0)) (.var 2)) (.var 3)) (.var 4)) (.var 5)) (.mulL 6 (.var 7))) (.mulL 2 (.var 13))) (.num 0))) (.leaf (.le (.add (.add (.add (.sub (.add (.sub (.mulL 2 (.var 0)) (.var 2)) (.var 3)) (.var 4)) (.var 5)) (.mulL 6 (.var 7))) (.mulL 2 (.var 13))) (.neg (.num 1))))))))))
  (.step 2 (.step 9 (.sum 18 13 0x4400280130408f204bcc18310716c2c530b90438410f2e446111008c42) (.step 9 (.step 10 (.sum 16 13 0x140020042406240a0c0c801220143c26142e2438643a24464440) (.step 15 (.sum 18 17 0xa4004801104081b031a01228050441c78079e42483098242c450b9e430290e0a43e7911a4440) (.sum 17 17 0xc0050020f03200241418100f05080284424244213050a8c858b42e2a19090e2088c5440))) (.step 11 (.sum 12 2 0x812816) (.sum 12 7 0x813816c18c2ac32c36c46)))) (.step 11 (.step 7 (.sum 20 16 0x170040440816c0c1600e70016504180241a0842207c285042a2242c6c42e2a432164381643c86446) (.step 15 (.sum 26 20 0x11f900847b8042b2102028ec0c04ea039683016336906027501e07d7088275424050d0a0a6542a01730b145b42e09d50c01b5c32002f0d027543800d90ea021446) (.sum 22 18 0x12c010244081730301b80eaf005a2b4180490686e01e0dd080324221b9090284287d10a8fb42ca610b90c4321b90e32a446))) (.step 9 (.sum 12 7 0x812816c18c2ec32c36c46) (.step 9 (.step 7 (.sum 20 16 0x170040440816c0c1600e70012504180241a0842207c285042a2242c6c42e2a432164381643c86446) (.sum 26 18 0x15e100845500434810201e5c0c073a0381f941058280482bc0162c9d06019342205850a078a42a4da90b800e4341ce90e073a43c800111806f440)) (.sum 12 7 0x813816c18c2ac32c36c46)))))
  ⟨⟨⟨⟨⟨G,J⟩,⟨K,N⟩⟩,⟨⟨P,Q⟩,⟨V,⟨hx62,a0⟩⟩⟩⟩,⟨⟨⟨a1,a3⟩,⟨a5,a7⟩⟩,⟨⟨b1,b2⟩,⟨b4,⟨c2,d1⟩⟩⟩⟩⟩,⟨⟨⟨⟨d2,d3⟩,⟨d5,d7⟩⟩,⟨⟨d8,e0⟩,⟨e2,⟨extra5,gradeone⟩⟩⟩⟩,⟨⟨⟨gradezero,h⟩,⟨p,r⟩⟩,⟨⟨t,w⟩,⟨y,⟨bad,targetBad⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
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
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf k) (.leaf l)) (.branch 3 (.leaf s) (.branch 4 (.leaf a) (.leaf d)))) (.branch 7 (.branch 6 (.leaf o) (.leaf z)) (.branch 8 (.leaf i) (.branch 9 (.leaf b) (.leaf yy))))) (.branch 15 (.branch 12 (.branch 11 (.leaf R) (.leaf H)) (.branch 13 (.leaf T) (.branch 14 (.leaf g) (.leaf e)))) (.branch 18 (.branch 16 (.leaf m) (.branch 17 (.leaf π₀) (.leaf xr))) (.branch 19 (.leaf yr) (.branch 20 (.leaf uu) (.leaf zz))))))
  (.branch 27 (.branch 13 (.branch 6 (.branch 3 (.branch 1 row68_2 (.branch 2 row68_5 row68_401)) (.branch 4 row68_195 (.branch 5 row68_132 row68_4))) (.branch 9 (.branch 7 row68_263 (.branch 8 row68_211 row68_311)) (.branch 11 (.branch 10 row68_239 row68_289) (.branch 12 row68_1 row68_649)))) (.branch 20 (.branch 16 (.branch 14 row68_140 (.branch 15 row68_8 row68_348)) (.branch 18 (.branch 17 row68_85 row68_143) (.branch 19 row68_55 row68_650))) (.branch 23 (.branch 21 row68_33 (.branch 22 row68_0 row68_158)) (.branch 25 (.branch 24 row68_86 row68_166) (.branch 26 row68_45 row68_157))))) (.branch 40 (.branch 33 (.branch 30 (.branch 28 row68_3 (.branch 29 row68_279 row68_230)) (.branch 31 row68_648 (.branch 32 row68_241 row68_212))) (.branch 36 (.branch 34 row68_65 (.branch 35 row68_27 row68_168)) (.branch 38 (.branch 37 row68_6 row68_59) (.branch 39 (.leaf (.le (.num 0) (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mulL 7 (.var 0)) (.var 1)) (.mulL 7 (.var 2))) (.mulL 2 (.var 3))) (.mulL 3 (.var 4))) (.var 5)) (.var 6)) (.mulL 23 (.var 7))) (.mulL 8 (.var 8))) (.var 10)) (.var 11)))) row68_69)))) (.branch 47 (.branch 43 (.branch 41 row68_647 (.branch 42 row68_133 row68_128)) (.branch 45 (.branch 44 row68_260 row68_385) (.branch 46 (.leaf (.alt (.le (.num 0) (.neg (.var 17))) (.le (.num 0) (.neg (.var 18))))) row68_9))) (.branch 50 (.branch 48 row68_441 (.branch 49 row68_35 row68_7)) (.branch 52 (.branch 51 row68_547 row68_141) (.branch 53 (.leaf (.lt (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.mulL 10 (.var 0)) (.mulL 6 (.var 1))) (.mulL 3 (.var 3))) (.mulL 4 (.var 4))) (.mulL 6 (.var 5))) (.mulL 11 (.var 6))) (.mulL 49 (.var 7))) (.mulL 21 (.var 8))) (.mulL 2 (.var 10))) (.mulL 9 (.var 11))) (.num 0))) (.leaf (.le (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.mulL 10 (.var 0)) (.mulL 6 (.var 1))) (.mulL 3 (.var 3))) (.mulL 4 (.var 4))) (.mulL 6 (.var 5))) (.mulL 11 (.var 6))) (.mulL 49 (.var 7))) (.mulL 21 (.var 8))) (.mulL 2 (.var 10))) (.mulL 9 (.var 11))) (.neg (.num 1))))))))))
  (.step 43 (.sum 22 10 0x330181342e04b1081844c925139460560951a8b34603f11881f466) (.step 31 (.step 9 (.step 25 (.sum 14 7 0xc0a3068c2880c9c363148856) (.step 8 (.sum 19 12 0x8080426040c0090441c15844200c8a81f38444c489c091a8623016462) (.step 44 (.sum 20 14 0x3940a098101f01200c223742813430720320103e1544e2c056920581b45c0146a0fc60) (.step 50 (.sum 18 15 0x124021102858108c04814222d0c080323f1099448a9138b058091a91c6008190fc66) (.sum 18 12 0x81008c012090700c22100c8a83e71113144e051a864602d1889864))))) (.step 25 (.sum 14 7 0xc0a3068c2880c9c363148856) (.step 9 (.step 8 (.step 18 (.sum 19 14 0x26201068103002437088c0120842830854610d8d81f30444b489c091a862302e462) (.step 10 (.step 47 (.sum 19 16 0x80804110384c0810012080282b0888215044362a07ca1121522704452048d410178423016462) (.step 47 (.sum 18 17 0x344020903848104004840141f089042a110d8f03e71122a44e11148246a081788460791888466) (.sum 20 17 0x9c4020840e15810180121801416c221842a080322d03e50444ce44e084520646a0805e0c4603a46210466))) (.sum 18 15 0x24402020408012200503c2220090842a410c0703e21113244e091a84460791890466))) (.step 42 (.sum 20 15 0x6640219810320120ec22114283242a33430320321d03e67444bb44e310540845c0446a31c60) (.step 18 (.sum 18 14 0x6700930121508a0024230a1342a670d8a03e17111044e341500c6a0d1818c62) (.step 10 (.step 50 (.sum 17 15 0x1700950215012180a170893851542aaa182b0d9c8898c4e7e2e031a958c0b064) (.sum 21 14 0x1a8d02e8640ca30445138628903b83e0821b1010c00a85c06c222800a08004020814e7402)) (.sum 19 16 0x2800cd00804080c012190281308870120c42a34860240f84a224844e068d4191815a3119466))))) (.step 6 (.step 8 (.step 18 (.sum 19 15 0x131008c006068103002437088c0120842830860610d8d81f30444b489c091a862302e462) (.sum 18 14 0x91008800c020418012410583c222009184301c0f88444c9138246a31181e462)) (.step 44 (.sum 18 15 0x1440217029300c4c0485422390a13430780c8a03e35128ac4ea81600c6a0d1818c62) (.step 18 (.step 42 (.sum 19 16 0x44804200303c0808012068445d0c040190603e13884951127a271f0541e0b0091a89e3009c66) (.sum 18 15 0x19c024c03130121508a0024230a13430670d8a03e17111044e341500c6a0d1818c62)) (.sum 20 15 0x684021a00c018104b0123141609c221a024014284e4301303e144449244e0646a25c6056462)))) (.step 2 (.step 45 (.sum 18 12 0x4b009080407028300c0d0580c220b0ba444e041682c6a331811462) (.step 30 (.step 15 (.sum 20 16 0x3400644025900403c0a0d00c0c01e00c2c0f42e01c340683c03c40c2c4e0705a0dc6a4b4604cc62) (.step 19 (.sum 17 14 0x218040c0a10060a078404c0c2e081e03110188c144cf627091a978c0d462) (.sum 19 16 0x6c8042c0485a0b0441a0283807088581308c2a0e0640c0f816235fc4e088a4171a90a302b462))) (.sum 19 16 0xc800e9009780200c0a120180d05832150842e140640c0f01a206ec4e0c0b41f1a942302bc62))) (.sum 17 10 0x1c8049004060504030282c244cc627071a8e8c0bc62)))))) (.step 16 (.step 45 (.sum 17 11 0x7c0801845903ede2111132a0ada05a1a353918328c5bc66) (.step 28 (.step 47 (.sum 17 14 0x88104c0a2607050baa0704c3a401f1510990ac5c5c0a3512178a8c05466) (.step 25 (.sum 14 7 0xc0a3068c2880c9c363148856) (.step 47 (.sum 21 18 0x10481003c0e3220c0750a0168584843017a1a23d0db1a0700743a8201f209102648905d0568202d0e51a8070bcfa460) (.sum 19 15 0x63018e6040640e20830200c8721b7c0380c874e40fa32240e056188d418179423024c66)))) (.step 25 (.sum 14 7 0xc0a3068c2880c9c363148856) (.step 28 (.sum 23 16 0x2f08101e70286621403ac2c5b28603cc0c857c1c2f003e2d98804b311024a2660e0565b20b56bf17006e350ffc60) (.sum 14 6 0x3018c0820e103e815a45c))))) (.step 16 (.sum 12 3 0xc0a820856) (.step 28 (.step 47 (.sum 17 14 0x88104c0a2607050baa0704c3a401f1510990ac5c5c0a3512178a8c05466) (.step 25 (.sum 14 7 0xc0a3068c2880c9c363148856) (.step 47 (.step 45 (.sum 15 11 0x3020a050c0e507c514b02b185aa8b82179a312466) (.sum 21 18 0x10481003c0e3220c0750a0168584843017a1a23d0db1a0700743a8201f209102648905d0568202d0e51a8070bcfa460)) (.sum 19 15 0x63018e6040640e20830200c8721b7c0380c874e40fa32240e056188d418179423024c66)))) (.step 28 (.step 25 (.sum 14 7 0xc0a3068c2880c9c363148856) (.step 45 (.step 16 (.step 47 (.sum 14 10 0x3020c0e208103e3108c52815a45c2178c66) (.step 47 (.sum 14 10 0x3020c0e408183840f9452815a45c2178c66) (.sum 14 11 0xc08303882030a083840f8c52815a45c2178c66))) (.step 16 (.sum 13 4 0x41020fa0ac85a) (.sum 15 9 0xc0828148080c1f144280ac216922e1466))) (.sum 23 16 0x2f08101e70286621403ac2c5b28603cc0c857c1c2f003e2d98804b311024a2660e0565b20b56bf17006e350ffc60))) (.sum 14 6 0x3018c0820e103e815a45c)))))))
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
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 4 (.leaf a) (.branch 5 (.leaf d) (.leaf o)))) (.branch 9 (.branch 7 (.leaf z) (.branch 8 (.leaf i) (.leaf b))) (.branch 11 (.branch 10 (.leaf yy) (.leaf R)) (.branch 12 (.leaf H) (.leaf T))))) (.branch 19 (.branch 16 (.branch 14 (.leaf w) (.branch 15 (.leaf g) (.leaf e))) (.branch 17 (.leaf m) (.branch 18 (.leaf π₀) (.leaf xr)))) (.branch 22 (.branch 20 (.leaf yr) (.branch 21 (.leaf uu) (.leaf zz))) (.branch 24 (.branch 23 (.leaf rA) (.leaf rB)) (.branch 25 (.leaf rC) (.leaf rD))))))
  (.branch 13 (.branch 6 (.branch 3 (.branch 1 row68_1 (.branch 2 row68_11 row68_36)) (.branch 4 row68_3 (.branch 5 row68_205 row68_15))) (.branch 9 (.branch 7 row68_9 (.branch 8 row68_18 row68_8)) (.branch 11 (.branch 10 row68_178 row68_63) (.branch 12 row68_69 (.leaf (.le (.num 0) (.add (.add (.var 17) (.mulL 4 (.var 12))) (.num 1)))))))) (.branch 20 (.branch 16 (.branch 14 row68_13 (.branch 15 row68_189 row68_25)) (.branch 18 (.branch 17 row68_33 row68_17) (.branch 19 row68_258 (.leaf (.alt (.le (.num 0) (.neg (.var 8))) (.alt (.le (.num 0) (.sub (.var 3) (.num 1))) (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.num 1))))))))) (.branch 23 (.branch 21 (.leaf (.alt (.le (.num 0) (.neg (.var 8))) (.alt (.le (.num 0) (.neg (.var 16))) (.le (.num 0) (.sub (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)) (.num 1)))))) (.branch 22 (.leaf (.alt (.le (.num 0) (.sub (.sub (.var 3) (.var 6)) (.num 2))) (.le (.num 0) (.sub (.var 6) (.var 3))))) row68_114)) (.branch 25 (.branch 24 row68_10 row68_6) (.branch 26 (.leaf (.lt (.add (.sub (.add (.add (.add (.mulL 2 (.var 0)) (.var 4)) (.var 6)) (.mulL 7 (.var 7))) (.mulL 2 (.var 8))) (.mulL 2 (.var 12))) (.num 0))) (.leaf (.le (.add (.sub (.add (.add (.add (.mulL 2 (.var 0)) (.var 4)) (.var 6)) (.mulL 7 (.var 7))) (.mulL 2 (.var 8))) (.mulL 2 (.var 12))) (.neg (.num 1)))))))))
  (.step 19 (.sum 14 6 0x50c98263058c12503a400) (.step 20 (.sum 14 6 0x900140e3048c1660a1434) (.step 18 (.sum 14 7 0x14326092416304940e700a400) (.step 19 (.step 21 (.step 10 (.sum 15 8 0x880070192072814882c30804132434) (.step 18 (.sum 15 9 0x44005804b03a20b2c1e184060944152434) (.step 4 (.step 22 (.sum 17 13 0x4402220207018a011040c2e073a050882c141806100e0a880582434) (.sum 18 14 0x2f01850081102a040c2f03948145105854181b0810024060a8802c310b8a434)) (.step 4 (.step 20 (.step 22 (.sum 17 14 0x1280444040e03140220818ac0e740a1105828300c20a014220a880582434) (.sum 17 15 0x5008780c1008120541030981cc814220b050605840802450140a0a880582434)) (.sum 14 9 0x143280a141e3062416304940e2021c02)) (.step 20 (.step 22 (.sum 17 14 0x880444040e031402208185c0e740a1105828305c2050140e0a880582434) (.sum 17 14 0x780c1008120541030781cc814220b05060784080244014060a880582434)) (.step 22 (.sum 16 14 0x240224044c065008840c6c0e3814c41634186c20a028082a202c6434) (.sum 16 14 0x24005c062808140a840c640e2014c4162c18542040248028202c6434))))))) (.sum 15 9 0x44005804701a20b2c1e1840a0990152434)) (.step 14 (.sum 13 4 0xa01207283c826) (.step 4 (.sum 18 10 0x69000dc060a021240e0904244160b060a01c130812434) (.step 4 (.step 20 (.sum 14 10 0x30088085038c129058c18207182680a1434) (.sum 14 9 0x143280a141e3062416304940e2021c02)) (.step 20 (.sum 15 11 0x9000e030808481d105860c101c284040988142434) (.sum 15 10 0x12001c061010903a20b0c18203850808142434)))))))))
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
