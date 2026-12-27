import ProximityPrize.SubmissionBinaryLower.IntSum67
import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option linter.all false
set_option Elab.async false
section ProofsCompanionLg72
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree72lg {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rB rC:ℤ}
 (b0:0≤ i)
 (f:0≤ i-b)
 (b1:0≤ -i+e)
 (y:0≤ H)
 (t:0≤ 1-i-H)
 (P:0≤ a)
 (a8:0≤ a-z)
 (E:0≤ z)
 (b8:0≤ m)
 (b2:0≤ 2*o+4*g-m)
 (d6:0≤ k+2*i-m)
 (Q:0≤ -2*d+o)
 (u:0≤ -a-2*d+3*o+i)
 (a5:0≤ yy)
 (j:0≤ -l+2*s-o)
 (A:0≤ k+3*i+T)
 (r:0≤ -2*l+4*i+3*m)
 (e5:0≤ 2*a+2*i+4*R+m)
 (B:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m)
 (q:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (V:0≤ -k+2*a+4*R-4*H+2*xr)
 (D:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b4:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (a0:0≤ 1-rB)
 (L:0≤ -k+2*z-2*rB∨0≤ -4+k-2*z+2*rB)
 (xv:0≤ v-xr+rB+yr)
 (vv:0≤ v+1)
 (logscore:0≤ k-l+d+5*i-b+yy+v)
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug26:0≤ 1-i)
 (pluscut2:0≤ (0)-(yy+g)∨0≤ (yy+g)-(2))
 (plushb:0≤ e-H)
 (plusintO:0≤ -o-1∨0≤ o)
 (plusparK:0≤ -k-2∨0≤ k):
 0≤2*k-2*l-1*s+3*a-4*d+3*o-1*z+11*i-4*b+2*yy-3*H+2*v:=by
 by_contra! bad62
 exact IntSum67.sumFalse
  (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 4 (.leaf a) (.branch 5 (.leaf d) (.leaf o)))) (.branch 9 (.branch 7 (.leaf z) (.branch 8 (.leaf i) (.leaf b))) (.branch 10 (.leaf yy) (.branch 11 (.leaf R) (.leaf H))))) (.branch 18 (.branch 15 (.branch 13 (.leaf T) (.branch 14 (.leaf v) (.leaf g))) (.branch 16 (.leaf e) (.branch 17 (.leaf m) (.leaf π₀)))) (.branch 21 (.branch 19 (.leaf xr) (.branch 20 (.leaf yr) (.leaf uu))) (.branch 22 (.leaf zz) (.branch 23 (.leaf rB) (.leaf rC))))))
  (.branch 17 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.var 7))) (.leaf (.le (.num 0) (.sub (.var 7) (.var 8))))) (.branch 3 (.leaf (.le (.num 0) (.add (.neg (.var 7)) (.var 15)))) (.leaf (.le (.num 0) (.var 11))))) (.branch 6 (.branch 5 (.leaf (.le (.num 0) (.sub (.sub (.num 1) (.var 7)) (.var 11)))) (.leaf (.le (.num 0) (.var 3)))) (.branch 7 (.leaf (.le (.num 0) (.sub (.var 3) (.var 6)))) (.leaf (.le (.num 0) (.var 6)))))) (.branch 12 (.branch 10 (.branch 9 (.leaf (.le (.num 0) (.var 16))) (.leaf (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 14))) (.var 16))))) (.branch 11 (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)))) (.leaf (.le (.num 0) (.add (.mulL (-2) (.var 4)) (.var 5)))))) (.branch 14 (.branch 13 (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 3)) (.mulL 2 (.var 4))) (.mulL 3 (.var 5))) (.var 7)))) (.leaf (.le (.num 0) (.var 9)))) (.branch 15 (.leaf (.le (.num 0) (.sub (.add (.neg (.var 1)) (.mulL 2 (.var 2))) (.var 5)))) (.branch 16 (.leaf (.le (.num 0) (.add (.add (.var 0) (.mulL 3 (.var 7))) (.var 12)))) (.leaf (.le (.num 0) (.add (.add (.mulL (-2) (.var 1)) (.mulL 4 (.var 7))) (.mulL 3 (.var 16)))))))))) (.branch 26 (.branch 21 (.branch 19 (.branch 18 (.leaf (.le (.num 0) (.add (.add (.add (.mulL 2 (.var 3)) (.mulL 2 (.var 7))) (.mulL 4 (.var 10))) (.var 16)))) (.leaf (.alt (.le (.num 0) (.neg (.var 8))) (.alt (.le (.num 0) (.add (.neg (.num 1)) (.var 3))) (.le (.num 0) (.sub (.add (.add (.neg (.num 1)) (.var 0)) (.mulL 2 (.var 7))) (.var 16))))))) (.branch 20 (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.alt (.le (.num 0) (.sub (.sub (.neg (.var 2)) (.var 9)) (.var 10))) (.le (.num 0) (.sub (.sub (.neg (.var 2)) (.var 12)) (.var 14)))))) (.leaf (.le (.num 0) (.add (.sub (.add (.add (.neg (.var 0)) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18))))))) (.branch 23 (.branch 22 (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.sub (.neg (.var 1)) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 14))) (.mulL 2 (.var 19))))) (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mulL 15 (.var 0)) (.mulL 20 (.var 2))) (.mulL 3 (.var 3))) (.mulL 6 (.var 4))) (.mulL 2 (.var 5))) (.var 6)) (.mulL 50 (.var 7))) (.mulL 2 (.var 8)))))) (.branch 24 (.leaf (.le (.num 0) (.sub (.num 1) (.var 22)))) (.branch 25 (.leaf (.alt (.le (.num 0) (.sub (.add (.neg (.var 0)) (.mulL 2 (.var 6))) (.mulL 2 (.var 22)))) (.le (.num 0) (.add (.sub (.add (.neg (.num 4)) (.var 0)) (.mulL 2 (.var 6))) (.mulL 2 (.var 22)))))) (.leaf (.le (.num 0) (.add (.add (.sub (.var 13) (.var 18)) (.var 22)) (.var 19)))))))) (.branch 30 (.branch 28 (.branch 27 (.leaf (.le (.num 0) (.add (.var 13) (.num 1)))) (.leaf (.le (.num 0) (.add (.add (.sub (.add (.add (.sub (.var 0) (.var 1)) (.var 4)) (.mulL 5 (.var 7))) (.var 8)) (.var 9)) (.var 13))))) (.branch 29 (.leaf (.alt (.le (.num 0) (.neg (.var 15))) (.alt (.le (.num 0) (.neg (.var 14))) (.le (.num 0) (.sub (.sub (.var 5) (.mulL 2 (.var 4))) (.num 1)))))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 7)))))) (.branch 32 (.branch 31 (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.add (.var 9) (.var 14)))) (.le (.num 0) (.sub (.add (.var 9) (.var 14)) (.num 2))))) (.leaf (.le (.num 0) (.sub (.var 15) (.var 11))))) (.branch 33 (.leaf (.alt (.le (.num 0) (.sub (.neg (.var 5)) (.num 1))) (.le (.num 0) (.var 5)))) (.branch 34 (.leaf (.alt (.le (.num 0) (.sub (.neg (.var 0)) (.num 2))) (.le (.num 0) (.var 0)))) (.leaf (.lt (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.sub (.mulL 2 (.var 0)) (.mulL 2 (.var 1))) (.mulL 1 (.var 2))) (.mulL 3 (.var 3))) (.mulL 4 (.var 4))) (.mulL 3 (.var 5))) (.mulL 1 (.var 6))) (.mulL 11 (.var 7))) (.mulL 4 (.var 8))) (.mulL 2 (.var 9))) (.mulL 3 (.var 11))) (.mulL 2 (.var 13))) (.num 0)))))))))
  (.step 24 (.step 19 (.step 28 (.sum 14 10 0x5029c163030c04311140250da03870f8826) (.step 28 (.sum 16 17 0x1c2a1830140a44161c28441a540c1c128c102444741484022c1c9038702614343432) (.sum 13 9 0x140a6065001889402a1b60e104dc08))) (.step 19 (.step 33 (.step 18 (.sum 15 13 0x40246815905920d240c68209111e0a0c22886ce1090136408) (.step 18 (.sum 15 13 0x3024c82c90692061410488870506114402886c61090136408) (.sum 13 4 0x4123042874842))) (.step 28 (.sum 17 16 0x2e05270594834440c2e021111048282422520109070c86d1838621f2009838302434) (.step 28 (.sum 18 17 0xe42a300c22416390a0442e7106a440c07048242c391134402350722038601080c20710c8e406) (.step 32 (.sum 15 15 0x1902aa0d240c48885050a1154022838d0d8c1c6840804d902220c1434) (.sum 15 15 0x902aa0d240c88009110a0a1422a8045071a1b58383081009b2041434))))) (.step 33 (.step 18 (.sum 18 14 0xa8092540af9058541a4b0301c2c3d04144443d050541c8d0da0842f10205434) (.step 18 (.sum 18 13 0x25024f9058541a4b0301c2c51112a402150723436310e91842f10205434) (.sum 13 4 0x4123042874842))) (.step 28 (.sum 20 19 0x1e41e0f42a0f03030c0a6cc160f4281e41a4440c6cc040242c284446a4020f41c32436a88383c43e1e02602c181e432) (.step 28 (.sum 18 17 0xe42a300c22416390a0442e7106a440c07048242c391134402350722038601080c20710c8e406) (.sum 19 18 0xf20f0f42a1e060c30287a141e41a88818090b142226a4021e838c90db641c30c3a3c04cf1020160c1e432)))))) (.step 19 (.step 28 (.sum 14 10 0x5029c163030c04311140250da03870f8826) (.step 28 (.sum 17 17 0x342a7207240c1b8147c161a14610b8c8352c0022223900868382436301c2809838306432) (.sum 13 9 0x140a6065001889402a1b60e104dc08))) (.step 19 (.step 30 (.sum 18 17 0xe42a31038c0309102a2416390a3442ef90681c12090b0e444d1008d41c880f00c20710c8e406) (.step 28 (.sum 17 16 0x2e05270594834440c2e021111048282422520109070c86d1838621f2009838302434) (.step 28 (.sum 17 19 0xd0a9681c78304205150586851542e5a001111078283c228201150738071603c70130d06048686432) (.step 32 (.sum 15 15 0x1902aa0d240c48885050a1154022838d0d8c1c6840804d902220c1434) (.sum 15 15 0x902aa0d240c88009110a0a1422a8045071a1b58383081009b2041434))))) (.step 30 (.sum 18 17 0xe42a31038c0309102a2416390a3442ef90681c12090b0e444d1008d41c880f00c20710c8e406) (.step 18 (.sum 14 17 0x341ea09142ab029c1650a242e506940c5111c02507103cc098c1890c9406) (.step 18 (.sum 15 17 0x341e504850a8e0b1428485c5068a0614448804507161d103c604c30612191406) (.step 28 (.sum 15 18 0x1a0f142a58147058a14242e2834503160214448804507141c103c604c30612191406) (.step 28 (.sum 18 18 0x1e090a42a1903878306d0297416290a2342e050b0a44499008541ca00e0343a500f02c20510c8a406) (.sum 16 18 0x641e3024342a8c0a3428642e641a440c4444e402141c243688388c3a602614200c186432)))))))))
  ⟨⟨⟨⟨⟨b0,f⟩,⟨b1,y⟩⟩,⟨⟨t,P⟩,⟨a8,E⟩⟩⟩,⟨⟨⟨b8,b2⟩,⟨d6,Q⟩⟩,⟨⟨u,a5⟩,⟨j,⟨A,r⟩⟩⟩⟩⟩,⟨⟨⟨⟨e5,B⟩,⟨q,V⟩⟩,⟨⟨D,b4⟩,⟨a0,⟨L,xv⟩⟩⟩⟩,⟨⟨⟨vv,logscore⟩,⟨plusaug0,plusaug26⟩⟩,⟨⟨pluscut2,plushb⟩,⟨plusintO,⟨plusparK,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r72lg (r:Cell .lg o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .lg k l s a d o i b yy P R H T v):
 0≤2*k-2*l-1*s+3*a-4*d+3*o-1*(a%2)+11*i-4*b+2*yy-3*H+2*v:=by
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
 obtain ⟨na,nb,nc⟩:=op
 obtain ⟨previous,Ext,old₁,old₂⟩:=pr.2 rfl
 obtain ⟨pa,pc⟩:=old₁ true
 obtain ⟨pb,pd⟩:=old₁ false
 simp only[Tag.route,score,bonus43,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 subst zd
 refine tree72lg (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rB:=((xr)%2)) (rC:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r3;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r35;omega
 ·clear * - r5;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r17;omega
 ·clear * - r45;omega
 ·clear * - r38;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r0 r3 r33 r5;omega
 ·clear * - r18 r25 r43;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - previous;omega
 ·clear * - ;omega
 ·clear * - ex;omega
 ·clear * - nb we je ex ey;omega
 ·clear * - nc;omega
 ·clear * - pa;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r0;omega
 ·clear * - r32 r30 na nb nc ex ey we je;omega
 ·clear * - hh;omega
 ·clear * - ;omega
 ·clear * - r32;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
end ProofsCompanionLg72

section ProofsCompanionNrRoot72
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree72NrRoot {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB rC Pay rem67:ℤ}
 (M:0≤ i)
 (U:0≤ -i+e)
 (d0:0≤ 1-e)
 (a4:0≤ H)
 (a0:0≤ a)
 (j:0≤ a-z)
 (d1:0≤ z)
 (N:0≤ 1-z)
 (d4:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (Q:0≤ k+2*i-m)
 (w:0≤ -2*d+o)
 (e2:0≤ 1+2*d-o)
 (b9:0≤ 1-y)
 (b1:0≤ -a+2*o+i+y)
 (b3:0≤ g)
 (s2:0≤ s)
 (n:0≤ yy)
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (p:0≤ k+3*i+T)
 (L:0≤ 1+4*T+π₀)
 (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (a3:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m)
 (A:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (c7:0≤ -k+2*a+4*R-4*H+2*xr)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (J:0≤ a-o+2*R-T-2*g+uu)
 (a8:0≤ -a+o-2*R+T+2*g-uu)
 (c8:0≤ a-o-yy+R-g+zz)
 (r:0≤ -a+o+yy-R+g-zz)
 (c4:0≤ -xr+yr∨0≤ yr)
 (c6:0≤ -xr∨0≤ -yr)
 (a2:0≤ uu-zz∨0≤ -yr+uu)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (q:0≤ 1+yy+v-g)
 (c0:0≤ 1+yy+v-g+xr-yr+zz)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (h1:0≤ rB)
 (e0:0≤ 1-rB)
 (c9:0≤ yy+v-g+zz+rB)
 (l5:0≤ -k+2*z-2*rB∨0≤ -4+k-2*z+2*rB)
 (f4:0≤ -2-uu+rB∨0≤ uu-rB)
 (q0:0≤ -2-xr+rB∨0≤ xr-rB)
 (m6:0≤ -4-k+2*z+2*rB∨0≤ k-2*z-2*rB)
 (r1:0≤ -d-P∨0≤ -2+d+P)
 (g5:0≤ -4-k-2*o-4*i-2*T∨0≤ k+2*o+4*i+2*T)
 (g8:0≤ -k-2*o-4*i-2*R∨0≤ -4+k+2*o+4*i+2*R)
 (score61:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug78:0≤ -(m)+(1)∨0≤ (m)-(2))
 (plusaug8:0≤ 1+o)
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (pluseq67b22:0≤ 2-(P+d)∨0≤ (P+d)-(4))
 (plusparK:0≤ -k-2∨0≤ k)
 (plusparK2:0≤ -k∨0≤ k-2)
 (plusrcap:0≤ Pay-R+T+rem67)
 (plusrhi:0≤ 2-rem67)
 (plusrr4:0≤ Pay-(0)∨0≤ (-2)-R+T)
 (plusrr6:0≤ Pay-(4)∨0≤ (2)-R+T):
 0≤6*k-1*s+5*a+3*d+1*o-4*z+32*i-10*b+2*yy+4*P-1*R+8*H+10*T+1*v+5*Pay:=by
 by_contra! bad62
 exact IntSum67.sumFalse
  (.branch 15 (.branch 7 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 5 (.branch 4 (.leaf a) (.leaf d)) (.branch 6 (.leaf o) (.leaf z)))) (.branch 11 (.branch 9 (.branch 8 (.leaf i) (.leaf b)) (.branch 10 (.leaf yy) (.leaf R))) (.branch 13 (.branch 12 (.leaf H) (.leaf T)) (.branch 14 (.leaf v) (.leaf g))))) (.branch 23 (.branch 19 (.branch 17 (.branch 16 (.leaf e) (.leaf m)) (.branch 18 (.leaf π₀) (.leaf xr))) (.branch 21 (.branch 20 (.leaf yr) (.leaf uu)) (.branch 22 (.leaf zz) (.leaf y)))) (.branch 27 (.branch 25 (.branch 24 (.leaf g₁) (.leaf zd)) (.branch 26 (.leaf P) (.leaf rA))) (.branch 29 (.branch 28 (.leaf rB) (.leaf rC)) (.branch 30 (.leaf Pay) (.leaf rem67))))))
  (.branch 34 (.branch 17 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.var 7))) (.leaf (.le (.num 0) (.add (.neg (.var 7)) (.var 15))))) (.branch 3 (.leaf (.le (.num 0) (.sub (.num 1) (.var 15)))) (.leaf (.le (.num 0) (.var 11))))) (.branch 6 (.branch 5 (.leaf (.le (.num 0) (.var 3))) (.leaf (.le (.num 0) (.sub (.var 3) (.var 6))))) (.branch 7 (.leaf (.le (.num 0) (.var 6))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 6))))))) (.branch 12 (.branch 10 (.branch 9 (.leaf (.le (.num 0) (.var 16))) (.leaf (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 14))) (.var 16))))) (.branch 11 (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)))) (.leaf (.le (.num 0) (.add (.mulL (-2) (.var 4)) (.var 5)))))) (.branch 14 (.branch 13 (.leaf (.le (.num 0) (.sub (.add (.num 1) (.mulL 2 (.var 4))) (.var 5)))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 22))))) (.branch 15 (.leaf (.le (.num 0) (.add (.add (.add (.neg (.var 3)) (.mulL 2 (.var 5))) (.var 7)) (.var 22)))) (.branch 16 (.leaf (.le (.num 0) (.var 14))) (.leaf (.le (.num 0) (.var 2)))))))) (.branch 25 (.branch 21 (.branch 19 (.branch 18 (.leaf (.le (.num 0) (.var 9))) (.leaf (.le (.num 0) (.add (.neg (.var 4)) (.var 25))))) (.branch 20 (.leaf (.le (.num 0) (.add (.var 4) (.var 25)))) (.leaf (.le (.num 0) (.add (.add (.var 0) (.mulL 3 (.var 7))) (.var 12)))))) (.branch 23 (.branch 22 (.leaf (.le (.num 0) (.add (.add (.num 1) (.mulL 4 (.var 12))) (.var 17)))) (.leaf (.alt (.le (.num 0) (.sub (.add (.add (.var 3) (.mulL 3 (.var 7))) (.mulL 2 (.var 16))) (.var 17))) (.le (.num 0) (.sub (.add (.sub (.mulL 4 (.var 7)) (.var 15)) (.mulL 4 (.var 16))) (.var 17)))))) (.branch 24 (.leaf (.le (.num 0) (.add (.add (.mulL (-2) (.var 1)) (.mulL 4 (.var 7))) (.mulL 3 (.var 16))))) (.leaf (.le (.num 0) (.add (.add (.add (.mulL 2 (.var 3)) (.mulL 2 (.var 7))) (.mulL 4 (.var 10))) (.var 16))))))) (.branch 29 (.branch 27 (.branch 26 (.leaf (.alt (.le (.num 0) (.neg (.var 8))) (.alt (.le (.num 0) (.add (.neg (.num 1)) (.var 3))) (.le (.num 0) (.sub (.add (.add (.neg (.num 1)) (.var 0)) (.mulL 2 (.var 7))) (.var 16)))))) (.leaf (.alt (.le (.num 0) (.neg (.var 14))) (.le (.num 0) (.add (.sub (.add (.sub (.add (.var 3) (.mulL 2 (.var 4))) (.var 7)) (.var 15)) (.var 16)) (.mulL 4 (.var 23))))))) (.branch 28 (.leaf (.le (.num 0) (.add (.sub (.add (.add (.neg (.var 0)) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18))))) (.leaf (.le (.num 0) (.sub (.add (.sub (.sub (.var 0) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18))))))) (.branch 31 (.branch 30 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.var 1) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 14))) (.mulL 2 (.var 19))))) (.leaf (.le (.num 0) (.add (.sub (.sub (.add (.sub (.var 3) (.var 5)) (.mulL 2 (.var 10))) (.var 12)) (.mulL 2 (.var 14))) (.var 20))))) (.branch 32 (.leaf (.le (.num 0) (.sub (.add (.add (.sub (.add (.neg (.var 3)) (.var 5)) (.mulL 2 (.var 10))) (.var 12)) (.mulL 2 (.var 14))) (.var 20)))) (.branch 33 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.sub (.var 3) (.var 5)) (.var 9)) (.var 10)) (.var 14)) (.var 21)))) (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.neg (.var 3)) (.var 5)) (.var 9)) (.var 10)) (.var 14)) (.var 21)))))))))) (.branch 51 (.branch 42 (.branch 38 (.branch 36 (.branch 35 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 18)) (.var 19))) (.le (.num 0) (.var 19)))) (.leaf (.alt (.le (.num 0) (.neg (.var 18))) (.le (.num 0) (.neg (.var 19)))))) (.branch 37 (.leaf (.alt (.le (.num 0) (.sub (.var 20) (.var 21))) (.le (.num 0) (.add (.neg (.var 19)) (.var 20))))) (.leaf (.alt (.le (.num 0) (.sub (.var 19) (.var 20))) (.le (.num 0) (.sub (.var 19) (.var 21))))))) (.branch 40 (.branch 39 (.leaf (.le (.num 0) (.sub (.add (.add (.num 1) (.var 9)) (.var 13)) (.var 14)))) (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.add (.num 1) (.var 9)) (.var 13)) (.var 14)) (.var 18)) (.var 19)) (.var 21))))) (.branch 41 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mulL 6 (.var 0)) (.mulL 4 (.var 1))) (.mulL 2 (.var 2))) (.var 3)) (.mulL 11 (.var 4))) (.mulL 4 (.var 5))) (.var 6)) (.mulL 28 (.var 7))) (.mulL 6 (.var 8))) (.mulL 3 (.var 25))))) (.leaf (.le (.num 0) (.var 27)))))) (.branch 46 (.branch 44 (.branch 43 (.leaf (.le (.num 0) (.sub (.num 1) (.var 27)))) (.leaf (.le (.num 0) (.add (.add (.sub (.add (.var 9) (.var 13)) (.var 14)) (.var 21)) (.var 27))))) (.branch 45 (.leaf (.alt (.le (.num 0) (.sub (.add (.neg (.var 0)) (.mulL 2 (.var 6))) (.mulL 2 (.var 27)))) (.le (.num 0) (.add (.sub (.add (.neg (.num 4)) (.var 0)) (.mulL 2 (.var 6))) (.mulL 2 (.var 27)))))) (.leaf (.alt (.le (.num 0) (.add (.sub (.neg (.num 2)) (.var 20)) (.var 27))) (.le (.num 0) (.sub (.var 20) (.var 27))))))) (.branch 48 (.branch 47 (.leaf (.alt (.le (.num 0) (.add (.sub (.neg (.num 2)) (.var 18)) (.var 27))) (.le (.num 0) (.sub (.var 18) (.var 27))))) (.leaf (.alt (.le (.num 0) (.add (.add (.sub (.neg (.num 4)) (.var 0)) (.mulL 2 (.var 6))) (.mulL 2 (.var 27)))) (.le (.num 0) (.sub (.sub (.var 0) (.mulL 2 (.var 6))) (.mulL 2 (.var 27))))))) (.branch 49 (.leaf (.alt (.le (.num 0) (.sub (.neg (.var 4)) (.var 25))) (.le (.num 0) (.add (.add (.neg (.num 2)) (.var 4)) (.var 25))))) (.branch 50 (.leaf (.alt (.le (.num 0) (.sub (.sub (.sub (.sub (.neg (.num 4)) (.var 0)) (.mulL 2 (.var 5))) (.mulL 4 (.var 7))) (.mulL 2 (.var 12)))) (.le (.num 0) (.add (.add (.add (.var 0) (.mulL 2 (.var 5))) (.mulL 4 (.var 7))) (.mulL 2 (.var 12)))))) (.leaf (.alt (.le (.num 0) (.sub (.sub (.sub (.neg (.var 0)) (.mulL 2 (.var 5))) (.mulL 4 (.var 7))) (.mulL 2 (.var 10)))) (.le (.num 0) (.add (.add (.add (.add (.neg (.num 4)) (.var 0)) (.mulL 2 (.var 5))) (.mulL 4 (.var 7))) (.mulL 2 (.var 10))))))))))) (.branch 59 (.branch 55 (.branch 53 (.branch 52 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mulL 4 (.var 0)) (.var 1)) (.mulL 5 (.var 2))) (.var 3)) (.var 4)) (.mulL 2 (.var 5))) (.var 6)) (.mulL 16 (.var 7))) (.mulL 4 (.var 8))) (.var 25)) (.var 10)) (.mulL 2 (.add (.var 13) (.mulL 2 (.var 9))))))) (.leaf (.le (.num 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mulL 83 (.var 0)) (.mulL 15 (.var 1))) (.mulL 93 (.var 2))) (.mulL 22 (.var 3))) (.mulL 27 (.var 4))) (.mulL 13 (.var 5))) (.mulL 22 (.var 6))) (.mulL 299 (.var 7))) (.mulL 48 (.var 8))) (.mulL 48 (.var 9))) (.mulL 5 (.var 25))) (.mulL 8 (.var 10))) (.var 12)) (.mulL 24 (.var 13)))))) (.branch 54 (.leaf (.le (.num 0) (.sub (.num 1) (.var 7)))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 8)))))) (.branch 57 (.branch 56 (.leaf (.alt (.le (.num 0) (.neg (.var 8))) (.le (.num 0) (.sub (.var 7) (.num 1))))) (.leaf (.alt (.le (.num 0) (.neg (.var 15))) (.alt (.le (.num 0) (.sub (.var 23) (.num 1))) (.le (.num 0) (.add (.neg (.var 5)) (.mulL 2 (.var 4)))))))) (.branch 58 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 16)) (.num 1))) (.le (.num 0) (.sub (.var 16) (.num 2))))) (.leaf (.le (.num 0) (.add (.num 1) (.var 5))))))) (.branch 63 (.branch 61 (.branch 60 (.leaf (.alt (.le (.num 0) (.sub (.sub (.var 25) (.var 4)) (.mulL 2 (.var 14)))) (.le (.num 0) (.sub (.sub (.var 25) (.var 4)) (.mulL 2 (.var 23)))))) (.leaf (.alt (.le (.num 0) (.sub (.num 2) (.add (.var 25) (.var 4)))) (.le (.num 0) (.sub (.add (.var 25) (.var 4)) (.num 4)))))) (.branch 62 (.leaf (.alt (.le (.num 0) (.sub (.neg (.var 0)) (.num 2))) (.le (.num 0) (.var 0)))) (.leaf (.alt (.le (.num 0) (.neg (.var 0))) (.le (.num 0) (.sub (.var 0) (.num 2))))))) (.branch 65 (.branch 64 (.leaf (.le (.num 0) (.add (.add (.sub (.var 29) (.var 10)) (.var 12)) (.var 30)))) (.leaf (.le (.num 0) (.sub (.num 2) (.var 30))))) (.branch 66 (.leaf (.alt (.le (.num 0) (.sub (.var 29) (.num 0))) (.le (.num 0) (.add (.sub (.neg (.num 2)) (.var 10)) (.var 12))))) (.branch 67 (.leaf (.alt (.le (.num 0) (.sub (.var 29) (.num 4))) (.le (.num 0) (.add (.sub (.num 2) (.var 10)) (.var 12))))) (.leaf (.lt (.add (.add (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.mulL 6 (.var 0)) (.mulL 1 (.var 2))) (.mulL 5 (.var 3))) (.mulL 3 (.var 4))) (.mulL 1 (.var 5))) (.mulL 4 (.var 6))) (.mulL 32 (.var 7))) (.mulL 10 (.var 8))) (.mulL 2 (.var 9))) (.mulL 4 (.var 25))) (.mulL 1 (.var 10))) (.mulL 8 (.var 11))) (.mulL 10 (.var 12))) (.mulL 1 (.var 13))) (.mulL 5 (.var 29))) (.num 0))))))))))
  (.step 44 (.step 65 (.step 55 (.step 49 (.step 50 (.sum 24 23 0x44dc142de42655840600f412b6341c01e43a01e43845cc30b6341a0ba48603c44e04e4562c88628c90643a04526aa40a1f7058cd34286e406e3a208208a442002468073416) (.sum 22 23 0x2bc40e4d709aac4060130480f43a0310780f4380130c05d4860791382745633c188d7864cb9149f740a6aa1636e428dc81b9d147e745200454420051a039c24)) (.step 62 (.sum 22 23 0x135c261ed022ac40603d0e82741e03d0e05d4860791381e4560461897c40a03c16009422d950a37206e66e1f01947e065201b80820251303c4420051a039c24) (.step 50 (.sum 23 22 0x37420014840e1b48284d709956203007c1201e87403d0e070e1805d48603c89c09d158e84311cb06407a81404e161b903710007c3a210411510800a34039c24) (.step 22 (.step 36 (.step 46 (.sum 19 26 0x2e1567c003181c2d0508613020487c80c090f80a1d054860489c170d80a2b0582c010c423028382c024225c0dc6c1f0ca3f194801a0b8051080a3302c24) (.step 56 (.step 26 (.sum 25 23 0x35c00d2ca48001fb40e0f9e0a3a1012156080ce8443e01e21d00f10e03e786017448603c22738311009ac8302ed0641bea053c81089b900dc24f87c3a204102711300088d05bc424) (.step 59 (.sum 25 24 0x3f21553610002fa81c271c146460242ac101991887c03c43a01e21c05d70c02e890c07844e60a22001f80b09ac8302ed0641fda0534a1089b900dc5bc0760e8c3e1d10208138898004468) (.sum 24 27 0x16f0341ae42aa7940017640e1ed41408a0483f640608a43e01e43a076c380ba48603c44e04e4401ae02c0fc4180bf0640b145214640a0d84226e406e16f0702de07609387c3a208204e44c0b105c002468))) (.step 56 (.step 59 (.sum 25 24 0x3f21553610002fa81c271c146460242ac101991887c03c43a01e21c05d70c02e890c07844e60a22001f80b09ac8302ed0641fda0534a1089b900dc5bc0760e8c3e1d10208138898004468) (.sum 23 24 0x6b6800a550384502455840611487c0790e80f21c0ba48607889c13910135a0c16886201c0c8e2d149d92051c58581b0844f9d0a3720375bc0705bc0ece8820827226002468)) (.sum 24 25 0x35c42a69c40065a40e6b841411404850e40611443e03c43a1a4c3817448607844e09c44035c02c2ed064a8c4526d940a3dd8581b0422dc806e4d607074408209c44c2d105c0044685bc424)))) (.step 46 (.sum 24 25 0xdb42aec140038540e1b641426b42601e04891640601e43e01e43a0ba48601e44e0d1c3606c4560db02c00b06216440a1168586e406e3dd07c3a247e3a24801c105c08a442002468073424) (.step 45 (.sum 24 24 0xb1c5038442aaa640e61f4140634265980480fa43e0e94122cc43a30243818148617545638402c49e05a163064b6f452624c0a5bf058ac906e78508260405c175442006466386c24) (.step 56 (.step 26 (.sum 27 23 0x5ba00d0947a1553df4004a3c8280b401222e02030cdc43e02d087422e121833c22b128f02c3a0883028301684a60320a414524efa8140d5a162958037017487c573010419e110800c2342268424) (.step 59 (.sum 27 23 0x4a3d0aa9efa00251e41405a0091170101866e21f016843a117090c19e11589478161d0441814180b42530190520a29277d40a06ad0b14ac01b85ba03b017487c573010419e110800c23416f4424) (.sum 24 27 0x16f0341c1c2aa8cc00162c0e21441403c04844440603c43e01e43a0634380ba48604e4561c182c0fc418098064078452159c0a03c4226e406e16f0702de0760a707c3a208203c44c0c605c04e442002468))) (.step 56 (.step 59 (.sum 27 23 0x4a3d0aa9efa00251e41405a0091170101866e21f016843a117090c19e11589478161d0441814180b42530190520a29277d40a06ad0b14ac01b85ba03b017487c573010419e110800c23416f4424) (.sum 24 26 0x38342a6c34005e540e7064140780485aa40607843e03c43a17dc3817448609c45638302c4d641829f0649cc45270040a3b6858078422dc806eb780705bc07674408207844c2fb05c09c442004468)) (.sum 24 25 0x38342a6c34005e540e7064140780485aa40607843e03c43a17dc3817448609c45638302c29f0649cc45270040a3b6858078422dc806e4d607074408207844c2fb05c09c4420044685bc424)))))) (.step 36 (.step 57 (.sum 24 26 0x1bbc2af4fc001bbc0226b42603c04855840603c43e01e43a01e4380ba48603c44e04e4561bb82c00c06200e0640f645240040a0a205803c4226e406e6ee07242007c3a208204e442002468073424) (.step 26 (.sum 25 23 0x35c00d2ca48001fb40e0f9e0a3a1012156080ce8443e01e21d00f10e03e786017448603c22738311009ac8302ed0641bea053c81089b900dc24f87c3a204102711300088d05bc424) (.step 59 (.sum 25 23 0x42dd0001fe81c24b4146460242ac101991887c03c43a01e21c05d70c02e890c07844e60a22013590605da0c847940a69421107e10a1b900dc0d58722de03b1d10208138898004468) (.step 37 (.step 56 (.step 48 (.step 46 (.sum 24 27 0x1d303404e04a86b4004e940e3794140d804891640608a43e01e43a0ba48608a44e0d1c3604e4401604180f10621168580d84221344286e406e1d307054c0723a60763a247e3a248022d05c0c8060002468) (.sum 23 26 0x19781a02704ad5481c1b012022a1f00f43a17487017521822a270274408ba8303c8188ae83267b45254c0b01b1088bc21437206e65e0e0cbc1cb2f03b1d108225e0b995a18000a34167c24)) (.sum 22 23 0x45400acd03845048ab10184543e03d0e80f4381752181e44e09d10007064cb9149d940a65c1606c422d710a37206e7442082744c5a2180014680cd05806c24)) (.step 56 (.sum 23 24 0x6b6800a550384502455840611487c0790e80f21c0ba48607889c13910135a0c16886201c0c8e2d149d92051c58581b0844f9d0a3720375bc0705bc0ece8820827226002468) (.step 48 (.sum 22 24 0x9c12aaa4000b70506c0489790184543e03d0e822c381752184544e09d101ae0620b8190a2452801028510581b108b7206eddc1c02d87274420a418600051a3b0c24) (.sum 22 23 0x45400acd03845048ab10184543e03d0e80f4381752181e44e09d10007064cb9149d940a65c1606c422d710a37206e7442082744c5a2180014680cd05806c24)))) (.step 56 (.step 48 (.step 46 (.sum 24 27 0x1d303404e04a86b4004e940e37941408a04891640608a43e01e43a0ba48608a44e0d1c3604e4401604180f10621168580d84221344286e406e1d307054c0723a60763a247e3a248022d05c0c8060002468) (.sum 23 26 0x19781a02704ad5481c11412022a1f00f43a17487017521822a270274408ba8303c8188ae83267b45254c0b01b1088bc21437206e65e0e0cbc1cb2f03b1d108225e0b995a18000a34167c24)) (.sum 22 23 0x45400acd03845048ab10184543e03d0e80f4381752181e44e09d10007064cb9149d940a65c1606c422d710a37206e7442082744c5a2180014680cd05806c24)) (.step 56 (.sum 23 24 0x6b6800a550384502455840611487c0790e80f21c0ba48607889c13910135a0c16886201c0c8e2d149d92051c58581b0844f9d0a3720375bc0705bc0ece8820827226002468) (.step 48 (.sum 22 24 0x9c12aaa4000b7050450489790184543e03d0e822c381752184544e09d101ae0620b8190a2452801028510581b108b7206eddc1c02d87274420a418600051a3b0c24) (.sum 22 23 0x45400acd03845048ab10184543e03d0e80f4381752181e44e09d10007064cb9149d940a65c1606c422d710a37206e7442082744c5a2180014680cd05806c24)))))))) (.step 57 (.sum 24 26 0x1bbc2af8bc001bbc0226b42601e04859440601e43e01e43a00f4380ba48601e44e06c4561bb82c00b0620d845240040a0a20586e406e6ee07243e07c02047e02048038208208a442002468073424) (.step 48 (.step 66 (.sum 18 22 0xa10390c26910180c12050e8143815218244e051580c10bd149b40a6016314280d1aae46c051f81480602103442051982c24) (.step 34 (.step 26 (.sum 24 24 0x7040342aa4003e5c143910489ce40639143e00f43a05d4863730441b9c3604545637741805d45220040a05105837206e3e587201047e0104801c10820454422418600014683b0c24) (.step 59 (.sum 24 24 0x2aa4003e5c143910489ce40639143e00f43a05d4863730441b9c3604545637741805d45220040a05105837206e3e587238207601047e0104801c108204544224186000146802ec24) (.step 45 (.sum 19 23 0xa90015a07334142184c64122b2030143e0287415218b8220bc36068ac601681a050d8585c0dccc1c8ca3f19480301080d1080a3302c24) (.step 46 (.sum 19 23 0xb10014a07324142184d590180a1f0143a0a90c091385e1b01456020b40d028642c2e06e640e4651f8ca4018084320b80d1080a3302c24) (.step 56 (.sum 23 26 0x1ab01a6aa40e03c0900790f807a1d0ba4380ba90c09d15a6920c1190622ba0c9a651495302c01e4222a2850dc81b9ab038356072d580ec7442080f22617405c04e885bca18000a341b5c24) (.step 56 (.sum 26 23 0x3c640e00f012044640600f10f803c43a075b0e017448600f11380d845652f90607240620d44190c584522dc50284df85837201bab4807056901d87440820dc41701144423fa0180004468) (.sum 19 22 0x6a07010481c80c050f80a1d06c380a90c05138122b18862170c8ad1493a05108585c0dd201c0c8410c05c06884de1800a334ac24))))))) (.step 26 (.sum 18 22 0xd40d01c5078120142e61019e43e0d048843a0d218e044b1060c86445149bc0a221603422541b8507c3c208344cb01833c24) (.step 59 (.sum 18 22 0x7141e048050b98406790f83412210e8348638112c4183219114526f02888580d089506e6a1d8507c3c208344cb01819424) (.step 56 (.step 46 (.sum 24 24 0x62c40061640e74941426b42601e048c8240601e43e01e43a0ba48601e44e1acc3606c45600b06208940a1f18586e406e7490723a247e3a248036c08437705c08a442002468073424) (.sum 23 26 0x1ab01a6aa40e03c0900790f807a1d0ba4380ba90c09d15a6920c1190622ba0c9a651495302c01e4222a2850dc81b9ab038356072d580ec7442080f22617405c04e885bca18000a341b5c24)) (.step 56 (.sum 24 24 0x23e40002dc1400f04825e40600f43e00f43a022c3805d48604544e0360443e34181c906202e0640d845223640a06c05837206e83907002d87241c8761d10820454422ad860001468) (.sum 23 23 0x8f900016e0a00f0484bc80c03d0f807a1d022c380ba90c1151381b0221c906205c0c83611491b20506c0586e40dcf8c1c016c391d108208a884ab618000a3441cc24))))))) (.sum 22 23 0x764009c10381e048ba10181e43e03d0e85d48609d15acd4527890297a05807908b55428dc81b82e47e0b9201a30820791302744253e180014680690581fc24)))))))) (.step 66 (.sum 18 22 0xa10390c26910180c12050e8143815218244e051580c10bd149b40a6016314280d1aae46c051f81480602103442051982c24) (.step 22 (.step 36 (.step 49 (.sum 13 7 0x30aa828c1c60d20b20c5474) (.step 50 (.sum 21 22 0x5c81c27c1431a13361018098240643a0321c0b10c03c90c0c44e2fc31178190888140642236a144511b2d80dc96082032260311080c8cc0f424) (.sum 22 24 0x514084c2a0b7039094142d7098230486310182343e03d0e80f4380e52181e44e0151008482c00a188098642ab028284228211b28486e4742080544c02d19820c24))) (.step 49 (.sum 13 7 0x30aa828c1c60d20b20c5474) (.step 50 (.sum 21 21 0x2640e1060a18d09818090f04060621f0070480c874224300f243152188a00c84c40a092111dd0a2288d96406e4b0410491300c8cc0f424) (.step 46 (.step 61 (.step 25 (.sum 18 21 0x10c2619020104899018143e050e80c3815218144eb80c82456550281058c10a1587a051f81480602083442051982c24) (.step 25 (.sum 18 21 0x10c26041226406050f8143a030e054860513880320915824544d02b0428b91b1687a051f81480602083442051982c24) (.sum 13 4 0x41930428d487a))) (.sum 20 24 0x1040e10c2602048544060243e0143a054860b4360145617454008620340a024222e46c8e06e2487a1947e19480160840244c1605c014420146602c24)) (.sum 20 25 0x2442a0b40e484142fc26060486a4060643e0343a03c380f486034562402c0241802864044522e40a064228a46caa06e4b0820644c0705c034420346609c24))))) (.step 36 (.step 26 (.sum 20 23 0x610341740e1341431c265e0486c4065e43e034120343a03438164300f4860644e584402240a61422384288a46cb606e4b0820344c0346607c24) (.step 47 (.step 49 (.sum 14 9 0x140e507141a418940a216085e90a346a) (.step 50 (.sum 21 22 0x5c81c27c1431a13361018098240643a0321c0b10c03c90c0c44e2fc31178190888140642236a144511b2d80dc96082032260311080c8cc0f424) (.step 61 (.sum 20 20 0xc5031c261a4080a0486c4060a43e0543a05438104860a44e038643cc0a0a422964280e46a9146c4d87a50082034660a424) (.step 59 (.sum 25 23 0x3fd0382eb828c8c04855820332310f807887403c4380bae1805d12180f089cc1444026b20c0bb41908f2814d284220fc21437211b24c40dc5bc07606ac3d1d10208138898004468) (.step 48 (.step 46 (.sum 22 28 0x280d002c2a115038384260301213e4060310f80443a0512180844e09f0d80444001f0100282c15d1500406201d028104222e11b23006e0501d88b87a1911f8644801182100444c15c17004466) (.sum 26 27 0x183a034183b0a946240e08a012022843e01e10e85d04380ba12180f044e04e110122bc04183a0b166e418054c188ae806404f902855805e0d81089b9046c8af01bb07407608941e8e8808204e1130ab005c93f0180008468)) (.sum 25 24 0xacc207003505045009156040611421f01e10e80f087000d43017424303c113827088001e0647572051956160cab0bc360422d702146e411b04b80dce8808209c2262de01800108d01cc416)))))) (.step 35 (.sum 20 24 0x12c260240803048544060343e0143a054860244e180460b436014403740c4a4522505e044222e46c9006e1947e19480160840144c014660241600c24) (.step 37 (.sum 20 24 0x6004a2642603c08c40484a4066443e2ec1c0243a01c382ec1a0a4860344e61046be440034563f40c624523285ec44225c46cf186e320820246605416) (.sum 20 24 0x6004a2642603c08640484a4066443e2ec1c0243a01c382ec1a0a4860344e61046be440034563f40c624523285ec44225c46cf186e320820246605416))))) (.step 47 (.step 49 (.sum 14 9 0x140e507141a418940a216085e90a346a) (.step 46 (.step 61 (.step 25 (.sum 18 21 0x10c2619020104899018143e050e80c3815218144eb80c82456550281058c10a1587a051f81480602083442051982c24) (.step 25 (.sum 18 21 0x10c26041226406050f8143a030e054860513880320915824544d02b0428b91b1687a051f81480602083442051982c24) (.sum 13 4 0x41930428d487a))) (.sum 20 24 0x1040e10c2602048544060243e0143a054860b4360145617454008620340a024222e46c8e06e2487a1947e19480160840244c1605c014420146602c24)) (.step 35 (.sum 19 21 0x4e40e4284c0812252030243e04874070e052430244ec408c11159ba052f85ec4850191aae23632082c60b819108123305424) (.step 50 (.sum 21 21 0x2640e1060a18d09818090f04060621f0070480c874224300f243152188a00c84c40a092111dd0a2288d96406e4b0410491300c8cc0f424) (.step 57 (.sum 17 24 0x12281b0a8881c6c024024210f90874441e421c11219008c682c30326902900bc44223214711b150dda072a0411113200b8a424) (.step 45 (.step 34 (.sum 12 4 0x84884485a85c) (.sum 12 4 0x848844c5485a)) (.step 37 (.sum 13 8 0x825503982904682d217a8d4872) (.sum 19 24 0xa609541038d60a10c265887c050e8521c05486aa08d4d101602d03062250c80d029002f564225c8d8141b8d4391908206898501700a3302c24)))))))) (.step 35 (.sum 21 24 0x11a1301502008090aa4060221f0090e81490c2d0460b61b009158de818934522542f011088b88d92006e1923f0c92005c1080444c012210091980482c03424) (.step 57 (.sum 19 24 0x178542f00886131a40802090a10180a1f0143a0a90c041181a2b2140c17058c5148d02f2e46cdb0dcb81c81a3f034802c1040d1080a3302c24) (.step 26 (.step 25 (.sum 16 19 0x50340c5040488406443e0c12243a0c30148670323c0a14223428806e347e34802082144c2c24) (.step 25 (.step 50 (.sum 19 21 0x68034048a03412102030d43e2f824210e84e18044860608c11158b0320a4520e0bc6d0a0e2363c06e1c0e45020822210a424) (.step 48 (.step 34 (.sum 20 24 0x600342841431048864063143e0143a054861b0322f04417c360345630418104520985e2e46c4006e280720147e0148018082034421f8600146632c24) (.sum 20 24 0xbc0340445008c2a08c022e048404062e43e224121043a08486320320e0440882c5e4180a0641c4520e05e084223846c4e86e280820844c5e06072424)) (.sum 20 22 0xf4145040601c120243a0441e10c300a4860b03204046264521305e06422124285c46cab06e3247e32480200840644c260600246605416))) (.step 62 (.sum 13 4 0x41951a90e487c) (.step 48 (.sum 20 25 0xaf0340b42a0b40202048284060243e2c4120143a054860b02c56418054521840a02858034222e46c6f06e1c87c0447e04480150820344c458600146658c24) (.sum 20 22 0x5040601c120243a0441e154300a4861383204046244520240a1205e064225c46ccf06e0e87c3247e32480320840644c260600246605416))))) (.step 50 (.step 49 (.step 25 (.sum 21 22 0x2d8284c42650203015048088741bc300a2432e00c81008c0206415a290850282b0bc0c4221f2144a81b8c88fc6448013042031130088cc0a416) (.step 25 (.sum 13 9 0xc14e0e30c38348324314192850c6a) (.sum 16 13 0x242a2402841c3c30841ab832202c406270641452140a08586474))) (.sum 21 21 0x2640e1060a18d09818090f04060621f0070480c874224300f243152188a00c84c40a092111dd0a2288d96406e4b0410491300c8cc0f424)) (.step 59 (.step 48 (.step 25 (.sum 16 18 0xc5040488406443e0c12243a0c30148670323c0a14223428806e2876347e34802082144c) (.step 25 (.step 34 (.sum 20 24 0x2841431048864063143e0143a054861b0322f04417c360345630418104520985e2e46c4006e28072300760147e0148018082034421f8600146602c24) (.sum 19 24 0x88a0230a846012e0488080cb90f912091043a1090cc80c870220882cbc83028190e2290e05e10844e11b274375e0765010421132f03014424)) (.step 62 (.sum 13 4 0x41951a90e487c) (.sum 19 25 0xb42a168040812142030243e58824050e82a430b02cac83015148c2050285806844b91b3783757876390f8111f822401508206899161800a3301424)))) (.step 25 (.sum 16 18 0xc5040488406443e0c12243a0c30148670323c0a14223428806e2876347e34802082144c) (.step 25 (.sum 20 22 0xf4145040601c120243a0441e10c300a4860b03204046264521305e06422124285c46cab06e3247e32480200840644c260600246605416) (.sum 21 25 0xd42a06a010181214080c0643e0221d0210783d86014486294190081181a0582b45210a0505617818844b846c9b8371911f8c89002a08406226130180088cc0a416)))) (.step 56 (.sum 12 3 0xc0286e870) (.step 56 (.sum 25 23 0xcf05174080c06341201e21d025b0c02e890c07804626b20c0b181900628a454740a00c42f04510888b4850dc846c80d0372de01c0b780ec74447e3a22400b98210228898004468) (.step 48 (.sum 20 26 0x3403406c2a02048504060243e0243a0a48602046064562dc040682c21064204521305e5c46cb606e420701a072680763247e324801608406442550600246613424) (.step 25 (.sum 25 22 0x375828ba0406025a0900f10e80c083c205c300ba24337200c80f008c30f452134a05061e17822884442a428aeb0371d111f8e8890031608408a22616f01800088d00e6416) (.step 25 (.sum 20 22 0xf4145040601c120243a0441e10c300a4860b03204046264521305e06422124285c46cab06e3247e32480200840644c260600246605416) (.sum 21 25 0xd42a06a010181214080c0643e0221d0210783d86014486294190081181a0582b45210a0505617818844b846c9b8371911f8c89002a08406226130180088cc0a416)))))))))))))))) (.step 55 (.step 47 (.step 46 (.sum 20 22 0x6d4001b40e39c141a42686406014120243a084860444e11c363ac10274540340a4806e2847e28480280822705c04442024200246604424) (.sum 23 24 0xf80801281039b8a0a26b42601e82402d0700f21d17443863d86002d0685d24303c44e09c8ac1870403d20512f05edc80dce891f9d12403a00825580b822910801234073424)) (.sum 24 23 0xc76400271c1428142655840600f41201e43a01e4381c8c300ba48603c44e04e4560b84101ff45206f40a12685e6e406e3a247e3a24803a008208a44200246801641605d424)) (.sum 20 21 0x2140e314142142600c2e4440601c120343a0343818c300a4860644e18c100540a5c46c8b06e3247e3248032082064420246605424))) (.step 22 (.step 35 (.step 55 (.step 46 (.step 66 (.sum 19 23 0x630abb60004c0e608288509a42030141204874090e052430444e048ac620b0322a1dc0a040b1701b8123f024806010819108123305424) (.sum 21 23 0x30aa3d8002142602e042a1018028240243a052430111382c86c02456372060020b18c8a84a0582e0370c91f864900300841802e019108048cc05424)) (.sum 20 23 0xcc2acac00184142142611c0878406014120243a0a4860444e660460a436024562640c0c82c260585c06e3247e324804e05c064420246605424)) (.sum 20 25 0xcc2a17c142242610c087640601c120243a0a4860444e1704609c362640c0c82c4c45426058024225c46ccb86e3247e324800244c04442024660141604424)) (.step 55 (.step 65 (.step 49 (.sum 13 7 0x30aa828c1c60d20b20c5474) (.step 50 (.sum 23 21 0x134509168002ad098012041d04060698241410e81a61803a48614008c39d030dc22a1220622480c8370160192111c206e2441040c913002233069416) (.step 34 (.step 46 (.step 66 (.sum 19 23 0x630abb60004c0e608288509a42030141204874090e052430444e048ac620b0322a1dc0a040b1701b8123f024806010819108123305424) (.sum 21 23 0x30aa3d8002142602e042a1018028240243a052430111382c86c02456372060020b18c8a84a0582e0370c91f864900300841802e019108048cc05424)) (.sum 20 23 0xcc2acac00184142142611c0878406014120243a0a486660446a0460a436064562640c0c82c260585c06e3247e324805205c064420246605424)) (.step 36 (.step 37 (.sum 25 23 0x1ff412b5ac8005bc42604fa0441c81212f080c87543e01e21d02290e02e890c11444e3b08233d7910019a818645454183c3102e01906450b10724226e40371d102080088d00e6416) (.sum 25 23 0x1ff412b5ac8005bc42604fa0421d41212f080c87543e01e21d02290e02e890c11444e3b08233d7910019a818645454183c3102e01906450b10724226e40371d102080088d00e6416)) (.step 45 (.sum 12 4 0x848844c5485a) (.step 37 (.sum 20 24 0x4c04a1143c1042ac040015414214260b408504060b4120243a0a486500461540c1002c3b05a018621d858064225c06e3247e324800644c0246605424) (.sum 21 23 0x34812b048004c42603a04241018da87c0443a0221c0512181089cd2046632200111583a8186d05a16c31008190690b0d24225c037190208088cc0a416))))))) (.sum 24 22 0x254508e7400149426008408390406066c1209c43a066c300724861380461c140c35c4541ae05806242237606e23a47e23a48023a08206244c0084660c5416008424)) (.sum 23 23 0x451402e615084c141ca84c19302128203034c120988741292184c02305440c0b905858d15058c2c03a4224bc8d93161b8b923f17248007489802119830a0b008424))) (.step 35 (.step 50 (.sum 14 10 0xd002406507141a4118c36d0334544191858) (.step 65 (.step 55 (.step 36 (.step 26 (.sum 25 23 0x35c00d3c4080037d40874202449f9019d0887c03c43a0ba24301e11387ce08c1b7c367062201bd50318da8a84d641817683218da161e40844dc806e3a204102711300088d05bc424) (.step 37 (.step 46 (.step 66 (.sum 25 25 0xc304a9ec60000cb038c1784c21c0489ea20305650f814583804b43a05160d07452182b289c153436061a200ffd150d4781421c42254d21444e81b8c648fc6324801718420ffc17000a8d011fc24) (.sum 25 24 0x270254f990004d684c08940806c0242ea901811487c01e43a05d24302291382ed86c04e44038da0635391500820c84eb85806c2111b901b87448fc3a248018b0420ddc1700048d0073424)) (.step 59 (.sum 25 24 0xf102000df502191809127e40664621f00f10e82e890c07844e82a02306df0d98288806f540c26b20c0bb4190c6d0b0d284226e403716f01d83f08fc1f84802a604102711318da0b8004468) (.sum 25 29 0x2de03405be1579b100048c81011404891620304510f82fc83803c43a0bf20d05d12180f089cf400460d1a1b027110044d80860a40c05bc1607e1060b820b01b04221a721437201b8b780ec74447e3a224002711317040b8004468))) (.step 46 (.step 66 (.sum 25 25 0xc304a9ec60000cb038c1784c1590489ea20305650f814583804b43a05160d07452182b289c153436061a200ffd150d4781421c42254d21444e81b8c648fc6324801718420ffc17000a8d011fc24) (.sum 25 24 0x270254f990004d684c0894080450242ea901811487c01e43a05d24302291382ed86c04e44038da0635391500820c84eb85806c2111b901b87448fc3a248018b0420ddc1700048d0073424)) (.step 59 (.sum 25 24 0xf102000df502191809127e40664621f00f10e82e890c07844e82a02306df0d98288806f540c26b20c0bb4190c6d0b0d284226e403716f01d83f08fc1f84802a604102711318da0b8004468) (.sum 25 29 0x2de03405be1579b100048c81011404891620304510f82fc83803c43a0bf20d05d12180f089cf400460d1a1b027110044d80860a40c05bc1607e1060b820b01b04221a721437201b8b780ec74447e3a224002711317040b8004468))))) (.step 34 (.step 26 (.sum 25 23 0x16300d270a8001fa4081948243a8901865287c01e43a05d2430bb41102f808c234c36415a062b9d1504d683057385804521101dd0a0dc80dc3a247e1d124002291300048d02de424) (.step 37 (.step 45 (.step 66 (.sum 22 24 0x8770000bc0e2950985e0488910181943e01f0700a43a01f06832486128110254361151504505a2cb0281e4224a50a1cc06e2c91f8b24801202101e44c02919819424) (.sum 21 23 0x4690004284c06408178242990180a87c0243a052430ac1102b86c6a40c5d22a0a8168030c848058032111701b8648fc3248016842019130048cc05424)) (.step 46 (.step 66 (.sum 22 24 0x8770000bc0e295098140488910181943e01f0700a43a01f068324860950d845454014168b2c0a079089294287301b8b247e2c9200480840791304a05c02919819424) (.sum 25 23 0x13812a97c80026b426044a04320901803c87c01e43a05d243022913835986c7f340c71322a01b01680160c85578583720370e891f87449003820841f182e02291080048d0073424)) (.step 59 (.sum 25 23 0x4e150003f481003c0487512030ca50f803c8740ba48663182308d30d905681826b41817682d15ce1601148440774283720370b181d87448fc3a24800452261fe81700048d0018424) (.sum 21 28 0x1301a0270ab2680021408040243e10181487c1141c0221d0450682890cbe0460b21b073010908180982c0e20c008168940b00c4221a2142e01b8980ec6447e32240031131240b804466)))) (.step 46 (.step 66 (.sum 25 25 0x21c04a9ec60000cb038c1784c1590489ea20305650f814583804b43a05160d07452182b289c153436061a200ffd150d4781421c42254d21444e81b8c648fc6324801718420ffc17000a8d011fc24) (.sum 25 24 0x6c0254f990004d684c0894080450242ea901811487c01e43a05d24302291382ed86c04e44038da0635391500820c84eb85806c2111b901b87448fc3a248018b0420ddc1700048d0073424)) (.step 59 (.sum 25 23 0x305012b070800479408646024421901991887c03c43a0ba24309cc11827386cc14440104a061e051509ac8302ed0641e042c34a10883f0850dc806e2de03b1d10208228898004468) (.sum 25 29 0x2de03404e02502df0abcd880024640808a02448b101822887c17e41c01e21d05f90682e890cec80460d1a1b027110044d80860a40c05bc1607e1060b820b01b04221a721437201b8b780ec74447e3a224004511317040b8004468))))) (.step 26 (.sum 25 23 0x16300d270a8001fa4081948243a8901865287c01e43a05d2430bb41108d208c234c36415a062b9d1504d683057385804521101dd0a0dc80dc3a247e1d124002291300048d02de424) (.step 37 (.step 45 (.sum 12 4 0x848844c5485a) (.step 59 (.sum 25 23 0x4e150003f481003c0487512030ca50f803c8740ba48623482308d30d90568187fa454135a0c0bb4168ae70b008a42203ba141b901b858c0ec3a247e1d124002291300048d0018424) (.step 48 (.step 56 (.sum 26 27 0x107203404e012841cc2ad6b100013e4084bc101807843e01e10e81144380ba121822844e066903041c82c2b69150ea641806c016877f0641914161b9006e31561c20e407630791f8c1e48009a820822844255b0180008468) (.step 56 (.sum 25 28 0x9d01a009c12809d85445a40812f203003d0f890c83800f43a01161c12190680ba90c04544e075e02013a0b165c83003605a08b43204a10280360b00874281b9037516c1c19430ec1d147e0e8a4001151096650c0001468) (.sum 24 27 0x38203404e04a0e0c2ac364000b64084bc40601e43e01e43a0454380ba48608a44e2a1c040e082c21c45406c05a22d06403440a1440586e406e4440707040763a247e3a248008a44255b060002468135424))) (.sum 24 23 0xb334001d340803c04891640606343e01e43a0ba4861a30460d1c3626e45402705a02740a14a85808a42233d4286e406e3a247e3a248008a44c2c606000246805b416018424)))) (.step 59 (.sum 25 23 0x305012b070800479408646024421901991887c03c43a0ba24309cc11827386cc14440104a061e051509ac8302ed0641e042c34a10883f0850dc806e2de03b1d10208228898004468) (.step 48 (.step 56 (.sum 26 28 0x3b080d036004a0ec30ab5ac40004f90202280484bc101822843e01e10e81144380ba121822844e04e110019a40c0ec20b0c8a45433d906077f06419141603604226e401b8b1187076101d8c1e47e307920026a0824830180008468) (.step 56 (.sum 26 28 0x7480d00d804a01d30a87dc40802281204bc40602290f886a41c00790e804543821a90680ba486022913804e440057701007482c52b106022d0640af10280d842205110a06e406e9a681c16f10760e891f83a2480504c180002468) (.sum 24 28 0x3160340d804a0c5c2ac364000b640808a0484bc40608a43e01e43a0454380ba48608a44e04e440250c040c582c28845422d06403440a1440580d84226e406e3d807062c0763a247e3a2480483060002468135424))) (.sum 25 24 0x4e0255c5100076a81011404890720304510f807887417448619b823066f0d813888002140c2cca2a003c1905990b01b042231621437201b8e888fc74448008a22616f01800088d00e6416))))))) (.step 46 (.sum 22 26 0x70a801c0222109844408761018064120210e828486041138264360060b0c44540c102834058021088c24285c11b23586e3211f8c84800211305c05c0411080846601105810424) (.sum 21 24 0x6150030088484c24408782030090480887414486042271a01182886c0445600416061028340b0624285c2364621b8c88fc644801c02e031108088cc0a424))) (.sum 20 23 0x8c40010c2603408524060143a0341e054860244e170460ac363440c474540106423858014222e46c1947e19480190820144c024420146602c24))) (.step 65 (.step 55 (.step 49 (.step 26 (.sum 16 8 0x80340c2a0c000c022412082c20622428) (.step 50 (.sum 15 11 0x7050a04441c38611068a06145420c4c19042c2428) (.step 66 (.step 36 (.sum 19 23 0x11143aa0012c265a091a10196a1f1541c22874550686a43220465a880bd029c21132428cc0dc8d1f91a401e0841689805198120b14c24) (.step 59 (.sum 16 18 0xc50840040488406443e0c12243a0c3014863c0a14223428706e2876347e34802084144c) (.step 60 (.sum 20 26 0x3803400c500e42ab4c000dc0e0a048804060a43e1ac1c0543a1ac1a104862a4040e02c2e4182f40a0a422514289106e70076348780d47e0d480430840a44c03466) (.sum 18 21 0x3450d5000540e381230406390f80c12310e80c3019218a046410286422490a2a06e3c1e1c47e71200208419130f416)))) (.sum 13 3 0x21890c9084)))) (.step 50 (.sum 23 21 0x134509168002ad098012041d04060698241410e81a61803a48614008c39d030dc22a1220622480c8370160192111c206e2441040c913002233069416) (.step 45 (.step 34 (.step 36 (.sum 21 23 0x3142508003bc26036042a8120d880c5a43e02a1d0150e02090c0a44e5022003b031368a85005a1183100e1904b0b0aa42248837140208068cc0a416) (.step 66 (.sum 25 23 0x4b770001918102000488ae20303df0f80968741d14860b502202d50d82118a860bc1808442d0dde188dac81415942234261444e81b87748fc3ba4802ad842056513000a8d072b424) (.sum 21 23 0x4690004284c06408178242990180a87c0243a052430ac1102b86c6a40c5d22a0a8168030c848058032111701b8648fc3248016842019130048cc05424))) (.step 36 (.sum 21 23 0x3142508003bc26036042a8120d880c5a43e02a1d0150e02090c0a44e5022003b031368a85005a1183100e1904b0b0aa42248837140208068cc0a416) (.sum 12 4 0x848844c5485a))) (.step 37 (.step 26 (.step 66 (.sum 16 20 0x10340c5084008406343e243a14864046305a106234523c0a14222428706e347e34802084144c2c24) (.step 48 (.sum 20 22 0xbb0340204a624001a408284063243e174120143a1743005486040462140c5c4183405a1a058034222e06e190820344c4b860014665ec24) (.sum 24 23 0x57904a05443cfbd400123c145d040604fc1201e43a03041e1734300ba4865b504626940c52505a29285808a4226e406e3a247e3a24803f408408a44c2de060002468073416))) (.step 59 (.step 66 (.sum 16 20 0xc5084008406343e243a14864046305a106234523c0a14222428706e0876347e34802084144c2424) (.step 48 (.sum 19 22 0x10256240034810a1019921f17412028745d0c02a43040464281971061a02d1a05806844b81baec3b19082068992e1800a3301424) (.sum 24 23 0x57904a05443cfbd400123c145d040604fc1201e43a03041e1734300ba4865b504626940c52505a29285808a4226e406e3a247e3a24803f408408a44c2de060002468073416))) (.step 66 (.sum 28 26 0x16be03402ca45005afc2a92f14000fdd40e6c90406123343e0c7243a0d9248618e4046110ec0405af82c03db418123305a0adb062123345221bd40a0b824222eb342872d806e2d7c0761a4447e1a4448029960840b8244c0016468) (.step 48 (.sum 22 26 0x2d80d0de04a0b70ab24400039021404060510f80843a0a1218ee0462230105a40c0b60b0a24183c8168570621e4160184225c01b96c0760611f8184802c02081844c35018008466) (.sum 24 23 0x57904a05443cfbd400123c145d040604fc1201e43a03041e1734300ba4865b504626940c52505a29285808a4226e406e3a247e3a24803f408408a44c2de060002468073416))))) (.sum 21 23 0x34812b048004c42603a04241018da87c0443a0221c0512181089cd2046632200111583a8186d05a16c31008190690b0d24225c037190208088cc0a416))))) (.step 50 (.sum 13 9 0xc14a0e30c283540ca2a41910b106e) (.step 66 (.step 26 (.sum 27 23 0xe90c0d006ae28049942a012681c126500a0d4203126441208c887420d5218464023049902c2b86830777f028342a11266742893628d965001b8c9aa3f19354801fa81081a151300092341df9c24) (.step 59 (.sum 27 23 0x35714024ca15009340e093280506a1018932209046443a106a90c232011824c81615c34183bbf8141a15089333a1449b146cb2800dc74861d8c9aa3f19354801fa81081a1513000923400d8424) (.sum 27 24 0x18f806800811401cce15096440e6a8080c07a90480e421d06a8486072008c238b0101ccc1608a84180b340c83f5102820c2111c7642879608d93d301b8c7c03b17b447e2f68900265021020c2260148466))) (.sum 24 22 0x23c500d6c2606fc0844040606941209b43a069430088486136046199c0c3894540628641c485806e42244746c9f206e2a847e2a84802a808406e44c00d4660d2424)))) (.step 50 (.sum 19 23 0x1714356002840616824a7070b21d0b43053834152196023054567b81945151483226058228d8651f8ca40190820a88419080aa0b03c24) (.sum 21 21 0x9c50d42000850986b810e84061421d1a50783a90c50046056061cd150670c8398580ca113851b1228fc9148048841065130048cc34c24))))))
  ⟨⟨⟨⟨⟨⟨M,U⟩,⟨d0,a4⟩⟩,⟨⟨a0,j⟩,⟨d1,N⟩⟩⟩,⟨⟨⟨d4,a9⟩,⟨Q,w⟩⟩,⟨⟨e2,b9⟩,⟨b1,⟨b3,s2⟩⟩⟩⟩⟩,⟨⟨⟨⟨n,x⟩,⟨rowX63,p⟩⟩,⟨⟨L,d6⟩,⟨a3,b8⟩⟩⟩,⟨⟨⟨c1,A⟩,⟨c7,b7⟩⟩,⟨⟨b2,J⟩,⟨a8,⟨c8,r⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨c4,c6⟩,⟨a2,C⟩⟩,⟨⟨q,c0⟩,⟨F,h1⟩⟩⟩,⟨⟨⟨e0,c9⟩,⟨l5,f4⟩⟩,⟨⟨q0,m6⟩,⟨r1,⟨g5,g8⟩⟩⟩⟩⟩,⟨⟨⟨⟨score61,score62⟩,⟨plusaug20,plusaug23⟩⟩,⟨⟨plusaug24,plusaug42⟩,⟨plusaug78,plusaug8⟩⟩⟩,⟨⟨⟨pluscross67,pluseq67b22⟩,⟨plusparK,plusparK2⟩⟩,⟨⟨plusrcap,plusrhi⟩,⟨plusrr4,⟨plusrr6,bad62⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r72NrRoot (r:Cell .nr o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .nr k l s a d o i b yy P R H T v)
 (Pay:ℤ) (rootLoc:R-T-(R-T)%4≤Pay)
 (common67:d+2*min g g₁≤P)
 (strong67:e=1→i=0→a=1→∀ j:ℤ,h=4*j→2*j<m→m≤1):
 0≤6*k-1*s+5*a+3*d+1*o-4*(a%2)+32*i-10*b+2*yy+4*P-1*R+8*H+10*T+1*v+5*Pay:=by
 have score61:=row_r61 r pr
 have score62:=row62r r pr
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
 refine tree72NrRoot (Pay:=Pay) (rem67:=((R-T)%4)) (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (y:=y) (g₁:=g₁) (zd:=zd) (P:=P) (rA:=((-yy+g)%2)) (rB:=((xr)%2)) (rC:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r5;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r15 r18;omega
 ·clear * - r13;omega
 ·clear * - r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r31;omega
 ·clear * - yr0;omega
 ·clear * - r43;omega
 ·clear * - r44;omega
 ·clear * - r38;omega
 ·clear * - r24;omega
 ·clear * - r23 r6 r7 r9;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r0 r3 r33 r5;omega
 ·clear * - r18 r19 r42;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - ez;omega
 ·clear * - ty;omega
 ·clear * - tz;omega
 ·clear * - tu;omega
 ·clear * - tw;omega
 ·clear * - ext₀;omega
 ·clear * - nd;omega
 ·clear * - nonzero;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - nc;omega
 ·clear * - ex;omega
 ·clear * - nb;omega
 ·clear * - ;omega
 ·clear * - ex;omega
 ·clear * - r45;omega
 ·clear * - eu ex nb;omega
 ·clear * - eu ex na nb;omega
 ·simp only[grade61] at score61;linarith only[score61]
 ·clear * - score62;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r29 r18 r0;omega
 ·clear * - rootLoc r32 r30 r18 r45 na nb;omega
 ·clear * - r0 r7 r6 r5 r13;omega
 ·clear * - common67;omega
 ·clear * - r45;omega
 ·clear * - r32;omega
 ·clear * - r32;omega
 ·clear * - rootLoc;omega
 ·clear * - rootLoc na;omega
 ·clear * - rootLoc na;omega
 ·clear * - rootLoc na;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
end ProofsCompanionNrRoot72
