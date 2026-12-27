import ProximityPrize.SubmissionBinaryLower.IntSum67
import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option Elab.async false
set_option linter.all false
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
