import ProximityPrize.SubmissionBinaryLower.CompanionLg70
import ProximityPrize.SubmissionBinaryLower.Mask71
set_option autoImplicit false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option maxRecDepth 19000
set_option maxHeartbeats 320000000 in
private theorem tree72lg {k l s a d o z i b yy R H T v g e m pi xr yr uu zz rB rC:ℤ}
 (h72b0:0≤ i)
 (h72y:0≤ H)
 (h72a8:0≤ a-z)
 (h72e1:0≤ 1-z)
 (h72b8:0≤ m)
 (h72d6:0≤ k+2*i-m)
 (h72Q:0≤ -2*d+o)
 (h72a3:0≤ g)
 (h72a5:0≤ yy)
 (h72j:0≤ -l+2*s-o)
 (h72d7:0≤ -d+o-z+i)
 (h72A:0≤ k+3*i+T)
 (h72r:0≤ -2*l+4*i+3*m)
 (h72V:0≤ -k+2*a+4*R-4*H+2*xr)
 (h72D:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (h72b4:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (h72a0:0≤ 1-rB)
 (h72c5:0≤ -4-k+2*z+2*rB∨0≤ k-2*z-2*rB)
 (h72a7:0≤ -k-2*a-2*rB∨0≤ -4+k+2*a+2*rB)
 (h72xv:0≤ v-xr+rB+yr)
 (h72vv:0≤ v+1)
 (h72old62:0≤ k-l+5*i+yy+v)
 (h72plusea:0≤ -g∨0≤ g-1)
 (h72plusintI:0≤ -i∨0≤ i-1)
 (h72plusnnB:0≤ b)
 (h72existing:0≤3*k-4*l+2*s+6*a-6*d+2*o-9*z+15*i+3*yy+2*H+2*v)
 (h72x72q1:0≤ yr-xr∨0≤ yr)
 (h72x72q3:0≤ yr-uu∨0≤ yr-zz)
 (h72x72Q0:0≤ xr-yr∨0≤ xr)
 (h72x72Q1:0≤ -xr∨0≤ -yr)
 (h72x72Rlim:0≤ 4*R+2*a+2*i-m∨0≤ 2*R+a+i-o-2*g+m)
 (h72x72loss:0≤ -l+2*i∨0≤ -l+2*i+2*m-o-2*g)
 (h72x72L:0≤ l+2*a-o+4*R-2*g+2*yr)
 (h72x72V:0≤ a-o+2*R-T-2*g+uu)
 (h72x72W:0≤ a-o-yy+R-g+zz)
 (h72x72X:0≤ -a+o+yy-R+g-zz)
 (h72x72ha:0≤ z)
 (h72x72hc:0≤ 1-H-i)
 (h72x72p0:0≤ s)
 (h72x72aodd:0≤ -a∨0≤ a-2∨0≤ z-1)
 (h72x72middle:0≤ -a-2*d+3*o+i)
 : 0≤15*k-28*l+26*s+31*a-48*d+11*o-39*z+75*i+1*b+15*yy+1*R-12*H+11*v:=by
 by_contra! h72goal
 exact IntSum67.M71.sumFalse
  (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 4 (.leaf a) (.branch 5 (.leaf d) (.leaf o)))) (.branch 9 (.branch 7 (.leaf z) (.branch 8 (.leaf i) (.leaf b))) (.branch 10 (.leaf yy) (.branch 11 (.leaf R) (.leaf H))))) (.branch 18 (.branch 15 (.branch 13 (.leaf T) (.branch 14 (.leaf v) (.leaf g))) (.branch 16 (.leaf e) (.branch 17 (.leaf m) (.leaf pi)))) (.branch 21 (.branch 19 (.leaf xr) (.branch 20 (.leaf yr) (.leaf uu))) (.branch 22 (.leaf zz) (.branch 23 (.leaf rB) (.leaf rC))))))
  (.branch 21 (.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.var 7))) (.leaf (.le (.num 0) (.var 11)))) (.branch 3 (.leaf (.le (.num 0) (.sub (.var 3) (.var 6)))) (.branch 4 (.leaf (.le (.num 0) (.sub (.num 1) (.var 6)))) (.leaf (.le (.num 0) (.var 16)))))) (.branch 7 (.branch 6 (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL (2) (.var 7))) (.var 16)))) (.leaf (.le (.num 0) (.add (.mulL (-2) (.var 4)) (.var 5))))) (.branch 8 (.leaf (.le (.num 0) (.var 14))) (.branch 9 (.leaf (.le (.num 0) (.var 9))) (.leaf (.le (.num 0) (.sub (.add (.neg (.var 1)) (.mulL (2) (.var 2))) (.var 5)))))))) (.branch 15 (.branch 12 (.branch 11 (.leaf (.le (.num 0) (.add (.sub (.add (.neg (.var 4)) (.var 5)) (.var 6)) (.var 7)))) (.leaf (.le (.num 0) (.add (.add (.var 0) (.mulL (3) (.var 7))) (.var 12))))) (.branch 13 (.leaf (.le (.num 0) (.add (.add (.mulL (-2) (.var 1)) (.mulL (4) (.var 7))) (.mulL (3) (.var 16))))) (.branch 14 (.leaf (.le (.num 0) (.add (.sub (.add (.add (.neg (.var 0)) (.mulL (2) (.var 3))) (.mulL (4) (.var 10))) (.mulL (4) (.var 11))) (.mulL (2) (.var 18))))) (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.sub (.neg (.var 1)) (.mulL (2) (.var 3))) (.var 5)) (.mulL (4) (.var 10))) (.mulL (2) (.var 14))) (.mulL (2) (.var 19)))))))) (.branch 18 (.branch 16 (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mulL (15) (.var 0)) (.mulL (20) (.var 2))) (.mulL (3) (.var 3))) (.mulL (6) (.var 4))) (.mulL (2) (.var 5))) (.var 6)) (.mulL (50) (.var 7))) (.mulL (2) (.var 8))))) (.branch 17 (.leaf (.le (.num 0) (.sub (.num 1) (.var 22)))) (.leaf (.alt (.le (.num 0) (.add (.add (.sub (.neg (.num 4)) (.var 0)) (.mulL (2) (.var 6))) (.mulL (2) (.var 22)))) (.le (.num 0) (.sub (.sub (.var 0) (.mulL (2) (.var 6))) (.mulL (2) (.var 22)))))))) (.branch 19 (.leaf (.alt (.le (.num 0) (.sub (.sub (.neg (.var 0)) (.mulL (2) (.var 3))) (.mulL (2) (.var 22)))) (.le (.num 0) (.add (.add (.add (.neg (.num 4)) (.var 0)) (.mulL (2) (.var 3))) (.mulL (2) (.var 22)))))) (.branch 20 (.leaf (.le (.num 0) (.add (.add (.sub (.var 13) (.var 18)) (.var 22)) (.var 19)))) (.leaf (.le (.num 0) (.add (.var 13) (.num 1))))))))) (.branch 31 (.branch 26 (.branch 23 (.branch 22 (.leaf (.le (.num 0) (.add (.add (.add (.sub (.var 0) (.var 1)) (.mulL (5) (.var 7))) (.var 9)) (.var 13)))) (.leaf (.alt (.le (.num 0) (.neg (.var 14))) (.le (.num 0) (.sub (.var 14) (.num 1)))))) (.branch 24 (.leaf (.alt (.le (.num 0) (.neg (.var 7))) (.le (.num 0) (.sub (.var 7) (.num 1))))) (.branch 25 (.leaf (.le (.num 0) (.var 8))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.sub (.add (.sub (.add (.add (.sub (.mulL (3) (.var 0)) (.mulL (4) (.var 1))) (.mulL (2) (.var 2))) (.mulL (6) (.var 3))) (.mulL (6) (.var 4))) (.mulL (2) (.var 5))) (.mulL (9) (.var 6))) (.mulL (15) (.var 7))) (.mulL (3) (.var 9))) (.mulL (2) (.var 11))) (.mulL (2) (.var 13)))))))) (.branch 28 (.branch 27 (.leaf (.alt (.le (.num 0) (.sub (.var 19) (.var 18))) (.le (.num 0) (.var 19)))) (.leaf (.alt (.le (.num 0) (.sub (.var 19) (.var 20))) (.le (.num 0) (.sub (.var 19) (.var 21)))))) (.branch 29 (.leaf (.alt (.le (.num 0) (.sub (.var 18) (.var 19))) (.le (.num 0) (.var 18)))) (.branch 30 (.leaf (.alt (.le (.num 0) (.neg (.var 18))) (.le (.num 0) (.neg (.var 19))))) (.leaf (.alt (.le (.num 0) (.sub (.add (.add (.mulL (4) (.var 10)) (.mulL (2) (.var 3))) (.mulL (2) (.var 7))) (.var 16))) (.le (.num 0) (.add (.sub (.sub (.add (.add (.mulL (2) (.var 10)) (.var 3)) (.var 7)) (.var 5)) (.mulL (2) (.var 14))) (.var 16))))))))) (.branch 36 (.branch 33 (.branch 32 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 1)) (.mulL (2) (.var 7)))) (.le (.num 0) (.sub (.sub (.add (.add (.neg (.var 1)) (.mulL (2) (.var 7))) (.mulL (2) (.var 16))) (.var 5)) (.mulL (2) (.var 14)))))) (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.var 1) (.mulL (2) (.var 3))) (.var 5)) (.mulL (4) (.var 10))) (.mulL (2) (.var 14))) (.mulL (2) (.var 19)))))) (.branch 34 (.leaf (.le (.num 0) (.add (.sub (.sub (.add (.sub (.var 3) (.var 5)) (.mulL (2) (.var 10))) (.var 12)) (.mulL (2) (.var 14))) (.var 20)))) (.branch 35 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.sub (.var 3) (.var 5)) (.var 9)) (.var 10)) (.var 14)) (.var 21)))) (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.neg (.var 3)) (.var 5)) (.var 9)) (.var 10)) (.var 14)) (.var 21))))))) (.branch 39 (.branch 37 (.leaf (.le (.num 0) (.var 6))) (.branch 38 (.leaf (.le (.num 0) (.sub (.sub (.num 1) (.var 11)) (.var 7)))) (.leaf (.le (.num 0) (.var 2))))) (.branch 40 (.leaf (.alt (.le (.num 0) (.neg (.var 3))) (.alt (.le (.num 0) (.sub (.var 3) (.num 2))) (.le (.num 0) (.sub (.var 6) (.num 1)))))) (.branch 41 (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 3)) (.mulL (2) (.var 4))) (.mulL (3) (.var 5))) (.var 7)))) (.leaf (.lt (.add (.sub (.add (.add (.add (.add (.sub (.add (.sub (.add (.add (.sub (.mulL (15) (.var 0)) (.mulL (28) (.var 1))) (.mulL (26) (.var 2))) (.mulL (31) (.var 3))) (.mulL (48) (.var 4))) (.mulL (11) (.var 5))) (.mulL (39) (.var 6))) (.mulL (75) (.var 7))) (.mulL (1) (.var 8))) (.mulL (15) (.var 9))) (.mulL (1) (.var 10))) (.mulL (12) (.var 11))) (.mulL (11) (.var 13))) (.num 0)))))))))
  (.step 17 (.step 29 (.step 22 (.step 27 (.step 23 (.sum 18 20 0x814b1042044eb1136080c2312e2c0a0b0263448a502078070601ac405a601468049e01098039d00c1401bd004) (.sum 18 20 0x1014b404a38120c042084e8c136400c84030f88b8c02630080c01c1c068c01690048c010c0030700a1c021a004)) (.step 23 (.sum 21 19 0x40149f80888613a7e11b0980c8200607012e320140d0488d00407e01c2180d3f0051540257a010480063d4029ea01086004) (.sum 17 20 0x1029381110274e2363019080c1c45ca12c5013280818038901a200a5004b4021c00ca80554020400d2004))) (.step 23 (.step 27 (.sum 21 20 0x20291a013058094880420109d2204d8080613c12e441160b00a8ee244ee0202200e0040691002c2001408008140031e000c7a004) (.sum 21 19 0x40149f80888613a7e11b0980c8200607012e320140d0488d00407e01c2180d3f0051540257a010480063d4029ea01086004)) (.sum 20 16 0xc052e004a0613a2e0320c030e022e2802812122240200301a150186e0122a0109600c3f00a5a004))) (.step 22 (.step 27 (.step 23 (.sum 18 20 0x814b1042048eb1136080c2312e280a0c0263448a602078070601ac405a601468049e01098039d00c1401bd004) (.sum 19 20 0xc0a4a8128e8210323a3a26c440c830184e22e4004c80080e80e1001a0a03074059e80927010ba01868028580451004)) (.step 23 (.sum 19 19 0x814a70222823a9c46c080c220971602628244f8080f00e0b01ac00286804b60081200e7a014f4020b00214002) (.sum 21 20 0xb029350128740882823a1d11b1200c82c0615822e1d096188098c40403a01c1880d070061ac024ac0109c00628c0289e010d2004))) (.step 23 (.step 27 (.sum 20 19 0x20523404c1804a710420123a7113602030e312e7222c1602853122a60203801c710163e0141e0101100c790063d004) (.sum 19 19 0x4148d0260d0486a0886c8e9a91b010304225c548b02814060260c04040070180d060186002910040900504004)) (.sum 20 17 0xc052e004a0623a2e0320c030e022e2202806026121222a0200301a150186e0122a0109600c3f00a5a004)))) (.step 29 (.step 23 (.step 22 (.sum 23 19 0xf01480f09d0320321100605f04b05a01517c02617c4440980785f00e0cd01a8ac0248e8042be00600f00a01e0100e001ac4002398000) (.step 27 (.sum 19 20 0x80a43012260210213a9826c100c101162c0260e44478081e00e1701a9802c80051a0093c010a0019e8011600128000) (.step 39 (.sum 18 18 0x8148c14e181316044304e96236080c0412e580a8b01c1806900145c049e010a0030e00a38023e004) (.step 167 (.sum 18 18 0x814b234e181316044304e96236080c0412e580a8b01c1806900145c049e010a0030e00a38023e006) (.sum 21 18 0x200a46844e7e0222184e9f846c26032080180204b8c80507e01c2180d3f0051540257a010480063040298201086004))))) (.sum 19 15 0x1014a40250804804274380c820184822e2005404068080c2601204020d8030180526004)) (.step 23 (.step 22 (.sum 21 17 0xc052050240188e81c0641c030280960480a8ac04c2b2220400f0a007056034de0123c00843803204008c8000) (.step 27 (.sum 19 20 0xc0a46412268210323a9a26c280c830182222c5c04c1888910103c01c2e03534059100a440127802184033d80223000) (.sum 20 20 0x6052880489a0445023a9a2360a032060300812e2222c2e026172223c01c1701abc01444012d60101400c3c00a3c0082e004))) (.sum 19 14 0x20295004a2c090088e8901904030a045c180a8101301222020348804950060e004))))
  ⟨⟨⟨⟨⟨h72b0,h72y⟩,⟨h72a8,⟨h72e1,h72b8⟩⟩⟩,⟨⟨h72d6,h72Q⟩,⟨h72a3,⟨h72a5,h72j⟩⟩⟩⟩,⟨⟨⟨h72d7,h72A⟩,⟨h72r,⟨h72V,h72D⟩⟩⟩,⟨⟨h72b4,⟨h72a0,h72c5⟩⟩,⟨h72a7,⟨h72xv,h72vv⟩⟩⟩⟩⟩,⟨⟨⟨⟨h72old62,h72plusea⟩,⟨h72plusintI,⟨h72plusnnB,h72existing⟩⟩⟩,⟨⟨h72x72q1,h72x72q3⟩,⟨h72x72Q0,⟨h72x72Q1,h72x72Rlim⟩⟩⟩⟩,⟨⟨⟨h72x72loss,h72x72L⟩,⟨h72x72V,⟨h72x72W,h72x72X⟩⟩⟩,⟨⟨h72x72ha,⟨h72x72hc,h72x72p0⟩⟩,⟨h72x72aodd,⟨h72x72middle,h72goal⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

variable {o g a h y m k Q l R T θ g1 f d s pi zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r72lg (r:Cell .lg o g a h y m k Q l R T θ g1 f d s pi zd i e b H yy P v w) (pr:Prior .lg k l s a d o i b yy P R H T v):
 0≤15*k-28*l+26*s+31*a-48*d+11*o-39*(a%2)+75*i+1*b+15*yy+1*R-12*H+11*v:=by
 have previous72:=r70lg r pr
 have old62:=row_e r
 simp only[grade] at old62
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
 refine tree72lg (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (pi:=pi) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rB:=((xr)%2)) (rC:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r27;omega
 ·clear * - r17;omega
 ·clear * - r45;omega
 ·clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
 ·clear * - r38;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - previous;omega
 ·clear * - ;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - nb we je ex ey;omega
 ·clear * - nc;omega
 ·clear * - old62;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r3;omega
 ·exact previous72
 ·clear * - ty;omega
 ·clear * - tw;omega
 ·clear * - tx;omega
 ·clear * - tz;omega
 ·clear * - r21 r8;omega
 ·clear * - r12 r8;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - ez;omega
 ·clear * - ;omega
 ·clear * - r35;omega
 ·clear * - r31;omega
 ·clear * - r5;omega
 ·clear * - r6 r7 r18 r44 r0;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
