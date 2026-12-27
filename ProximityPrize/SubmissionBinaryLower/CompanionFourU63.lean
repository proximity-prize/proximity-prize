import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option linter.all false
set_option Elab.async false
section ProofsCompanionFourU63
set_option linter.all false
set_option Elab.async false
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree63fourU {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA fee restU restZ:ℤ}
 (w:0≤ i)
 (m2:0≤ b)
 (D:0≤ -i+e)
 (j:0≤ H)
 (c6:0≤ 1-i-H)
 (b3:0≤ -H+e)
 (e0:0≤ a)
 (y:0≤ a-z)
 (f7:0≤ z)
 (t:0≤ 1-z)
 (p9:0≤ m)
 (f3:0≤ 2*o+4*g-m)
 (C:0≤ k+2*i-m)
 (d6:0≤ -2*d+o)
 (r:0≤ 1+2*d-o)
 (b6:0≤ -a-2*d+3*o+i)
 (f:0≤ yy)
 (g6:0≤ -g∨0≤ -yy)
 (J:0≤ -l+2*s-o)
 (u:0≤ k+3*i+T)
 (h6:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (n:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (rowX63:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (I:0≤ -k+2*a+4*R-4*H+2*xr)
 (a0:0≤ k-2*a-4*R+4*H-2*xr)
 (A:0≤ l+2*a-o+4*R-2*g+2*yr)
 (N:0≤ -a+o-2*R+T+2*g-uu)
 (k6:0≤ a-o-yy+R-g+zz)
 (e4:0≤ -a+o+yy-R+g-zz)
 (m3:0≤ -xr+yr∨0≤ yr)
 (Q:0≤ -xr∨0≤ -yr)
 (c9:0≤ uu-zz∨0≤ -yr+uu)
 (L:0≤ 4-R-T+v)
 (p7:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (a5:0≤ 9*k-l-10*s+2*a+4*d-o-3*z+31*i+3*H)
 (b0:0≤ 4-rA)
 (b4:0≤ -R-T+v+rA)
 (d9:0≤ -i∨0≤ -1+i)
 (c5:0≤ -rA∨0≤ -4+rA)
 (g0:0≤ -8-R+T+rA∨0≤ R-T-rA)
 (j0:0≤ -k-2*z+xr∨0≤ -4+k+2*z-xr)
 (score62:0≤ 3*k-2*s+a+d+z+8*i+v)
 (plusaug198:0≤ -(zz-restZ+(-2)*(g-yy))+(-8)∨0≤ (zz-restZ+(-2)*(g-yy))-(0))
 (plusaug26:0≤ 1-i)
 (plushirestU:0≤ 4-restU)
 (plushirestZ:0≤ 4-restZ)
 (plusintz:0≤ -z∨0≤ z-1)
 (pluslorestU:0≤ restU)
 (pluslorestZ:0≤ restZ)
 (plustail2:0≤ -(rA-restZ+restU)+(0)∨0≤ (rA-restZ+restU)-(8))
 (plustail35:0≤ -(yr+(-1)*(uu-restU))+(0)∨0≤ (yr+(-1)*(uu-restU))-(8))
 (plustail75:0≤ -(g-yy+(-1)*(R-T-rA))+(0)∨0≤ (g-yy+(-1)*(R-T-rA))-(8)):
 0≤2*k-s+a+d+6*i+v:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 4 (.leaf a) (.branch 5 (.leaf d) (.leaf o)))) (.branch 9 (.branch 7 (.leaf z) (.branch 8 (.leaf i) (.leaf b))) (.branch 11 (.branch 10 (.leaf yy) (.leaf R)) (.branch 12 (.leaf H) (.leaf T))))) (.branch 19 (.branch 16 (.branch 14 (.leaf v) (.branch 15 (.leaf g) (.leaf e))) (.branch 17 (.leaf m) (.branch 18 (.leaf π₀) (.leaf xr)))) (.branch 22 (.branch 20 (.leaf yr) (.branch 21 (.leaf uu) (.leaf zz))) (.branch 24 (.branch 23 (.leaf rA) (.leaf fee)) (.branch 25 (.leaf restU) (.leaf restZ))))))
  (.branch 27 (.branch 13 (.branch 6 (.branch 3 (.branch 1 row68_6 (.branch 2 row68_27 row68_11)) (.branch 4 row68_7 (.branch 5 row68_9 row68_32))) (.branch 9 (.branch 7 row68_8 (.branch 8 row68_4 row68_18)) (.branch 11 (.branch 10 row68_5 row68_17) (.branch 12 row68_13 row68_10)))) (.branch 20 (.branch 16 (.branch 14 row68_2 (.branch 15 row68_3 row68_33)) (.branch 18 (.branch 17 row68_0 row68_79) (.branch 19 row68_35 row68_1))) (.branch 23 (.branch 21 row68_15 (.branch 22 row68_19 row68_95)) (.branch 25 (.branch 24 row68_81 row68_29) (.branch 26 row68_14 row68_24))))) (.branch 40 (.branch 33 (.branch 30 (.branch 28 row68_40 (.branch 29 row68_28 row68_37)) (.branch 31 row68_72 (.branch 32 row68_70 row68_90))) (.branch 36 (.branch 34 row68_155 (.branch 35 row68_60 row68_86)) (.branch 38 (.branch 37 row68_229 row68_131) (.branch 39 row68_63 row68_542)))) (.branch 47 (.branch 43 (.branch 41 row68_310 (.branch 42 row68_645 row68_219)) (.branch 45 (.branch 44 row68_705 row68_12) (.branch 46 row68_425 row68_486))) (.branch 50 (.branch 48 row68_491 (.branch 49 row68_38 row68_119)) (.branch 52 (.branch 51 row68_706 (.leaf (.alt (.le (.num 0) (.add (.neg (.add (.var 19) (.mulL (-1) (.sub (.var 20) (.var 24))))) (.num 0))) (.le (.num 0) (.sub (.add (.var 19) (.mulL (-1) (.sub (.var 20) (.var 24)))) (.num 8)))))) (.branch 53 (.leaf (.alt (.le (.num 0) (.add (.neg (.add (.sub (.var 14) (.var 9)) (.mulL (-1) (.sub (.sub (.var 10) (.var 12)) (.var 22))))) (.num 0))) (.le (.num 0) (.sub (.add (.sub (.var 14) (.var 9)) (.mulL (-1) (.sub (.sub (.var 10) (.var 12)) (.var 22)))) (.num 8))))) (.leaf (.lt (.add (.add (.add (.add (.sub (.mulL 2 (.var 0)) (.var 2)) (.var 3)) (.var 4)) (.mulL 6 (.var 7))) (.var 13)) (.num 0)))))))))
  (.step 40 (.sum 18 14 0xab06234428d120541ea11a91c2a8c14034020711194144907054540d0480c0e) (.step 22 (.step 47 (.step 41 (.step 31 (.step 39 (.sum 17 14 0x38300c30101f21128483d046a0e1520138480c1052320e21151084c640e) (.sum 15 10 0xc1f0c32409c9020a06541040a0a14a22c2426)) (.step 32 (.step 52 (.sum 14 15 0xc1890da44a307bc6a30aa04090e082c81a1c1c71524263001c0e) (.sum 15 14 0xa1a1424488480f92241c1ec8d4908142f2068583911516001c0e)) (.sum 16 18 0x7c6a1c5410526050644a1040103e143614340c32682cb4261424241e541c0c10840c2408))) (.sum 17 14 0x1860244252250d079b8d4ac0c50280901820a4a82c4a0e07152c84c3c0e)) (.sum 15 10 0x12250c1e48d481410160c5850bc70722132c0e)) (.step 39 (.step 31 (.sum 20 16 0xf046a644548c04e8c44a024441903e0cc3016c2a8c4261e41e5e41c16c18044125e40e3240604402) (.step 52 (.step 43 (.sum 18 19 0xa4343d061403ef11296c1ef11abc04e87033c4200d0405428510e064020d1114056ab161445caf073c426) (.step 17 (.sum 20 15 0x8c46a324545a04e5a44a0244416c2a5a426320220541e2c41c0a4180cc16044122c40e04402) (.step 32 (.step 22 (.sum 17 16 0x220c310d9c894341eb235130a980804420060b310e0c058e068520e21152084c840e) (.sum 20 18 0x1bc186e4365544a1441e8746a1bc2a6e040194206e438014021902c00c44550683d41c32454014125542630c0e)) (.sum 17 20 0x161a1f06058485436ca25651a8f855904e28202b030a8741c1078110d008388850567a2c1518908394426)))) (.sum 16 17 0xb46a7068445474480c447442703e3c343c247420441e641c2c182c1414122c0e1402))) (.step 52 (.step 32 (.sum 24 5 0x92886892884e928840928c38928c36) (.step 22 (.sum 13 7 0x30d18494368274102059068) (.step 51 (.step 50 (.step 30 (.step 17 (.sum 20 18 0x2ec3405c1808c3026c24164426e436084462c44a8146a05c2a6e0402c0507f0220a4061103c1141c3f4542740e) (.step 31 (.sum 16 18 0x1c3014422c36083e444a946a28400c0c40226406283c102c0c5840682c1c44547c26440e) (.sum 16 18 0x1c3014422c36083e444a946a28400c0c40226406303c102c0c5840682c1c44547c26440e))) (.step 41 (.step 31 (.sum 15 10 0xc1f0c32409c9020a06541040a0a14a22c2426) (.step 43 (.sum 15 17 0xc34184840f8a191c1e88103033210441040a490e0816205618b09170e0e1426) (.step 17 (.step 23 (.sum 18 17 0xc342f0d9002e03118744a251a8504e07020b84017068c05098088a83c091507c26070000c0e) (.sum 19 18 0xa61a0ec2410884b90d82417034461281451129ba352e0400283450142b81101c280a0786d15012131240e)) (.step 23 (.sum 18 19 0x1c3403090303e440b8144625128946a14138340819068140c390e83410a8088e05605160e460381909426) (.sum 20 20 0x264341a40416c244c03e1082e28c3204c460740a3804ea8c082a41a1340c3843aafc10a802205c2851052380563846038064))))) (.step 17 (.sum 20 17 0x7146a0f45426052300503044a1244632442920400d03c9243642c341343030c249f0220d41c2540e16406) (.step 47 (.sum 14 14 0x30c144230d946a2102406414883c40b185e3071c267000c0e) (.step 38 (.step 43 (.sum 15 13 0x2442383c91a8c266420487080b102b245c30bcb0722131c0e) (.step 31 (.sum 20 21 0x1a4340f43015c240d442344361e03e04c463444a8046a3404017c3a630222ec061785617c60178641c86817c1c3f45429c2631c0e) (.sum 16 20 0x4c342430342454426c36283e1c46444a946a6840443ac0223c0640524056446040641c1c2c263c0e))) (.sum 14 14 0x30c144230d946a210184c901905220f102c3071c127098c0e)))))) (.sum 13 8 0x61a309286d448816518a0c9066)) (.sum 12 3 0x840c5a866)))) (.step 31 (.step 22 (.sum 17 14 0x4860403e52250b07948d4204e46062908180a08406501623160f8396426) (.sum 16 14 0x2418644224481c1e646a242a3c0c64204050602c3c5860684c1ca426)) (.sum 16 17 0xb46a7068445474480c447442703e3c343c247420441e641c2c182c1414122c0e1402))))))
  ⟨⟨⟨⟨⟨w,⟨m2,D⟩⟩,⟨j,⟨c6,b3⟩⟩⟩,⟨⟨e0,⟨y,f7⟩⟩,⟨⟨t,p9⟩,⟨f3,C⟩⟩⟩⟩,⟨⟨⟨d6,⟨r,b6⟩⟩,⟨⟨f,g6⟩,⟨J,u⟩⟩⟩,⟨⟨h6,⟨c1,n⟩⟩,⟨⟨rowX63,I⟩,⟨a0,A⟩⟩⟩⟩⟩,⟨⟨⟨⟨N,⟨k6,e4⟩⟩,⟨m3,⟨Q,c9⟩⟩⟩,⟨⟨L,⟨p7,a5⟩⟩,⟨⟨b0,b4⟩,⟨d9,c5⟩⟩⟩⟩,⟨⟨⟨g0,⟨j0,score62⟩⟩,⟨⟨plusaug198,plusaug26⟩,⟨plushirestU,plushirestZ⟩⟩⟩,⟨⟨plusintz,⟨pluslorestU,pluslorestZ⟩⟩,⟨⟨plustail2,plustail35⟩,⟨plustail75,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r63fourU (r:Cell .four o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .four k l s a d o i b yy P R H T v)
 (det0:BonusSite63 .four false (k+4*H) o l a g yy R T v fee):
 0≤2*k-s+a+d+6*i+v:=by
 have score62:=row62k r pr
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
 obtain ⟨x₀,y₀,u₀,z₀,hx,hy,hu,hz,det⟩:=det0
 rw[show x₀=xr by omega,show y₀=yr by omega,show u₀=uu by omega,show z₀=zz by omega] at det
 simp only[detail63,Bool.false_eq_true,if_false,if_true] at det
 obtain ⟨a₀,a₁,a₂,a₃,a₄,⟨a₅,a₆,a₇⟩⟩:=det
 refine tree63fourU (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%8)) (fee:=fee) (restU:=((uu)%8)) (restZ:=((zz)%8)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r3;omega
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
 ·clear * - r17;omega
 ·clear * - red;omega
 ·clear * - r45;omega
 ·clear * - r38;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r18 r25 r43;omega
 ·clear * - r18 r19 r41 r43 r8;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - ez;omega
 ·clear * - ty;omega
 ·clear * - tz;omega
 ·clear * - tu;omega
 ·clear * - ex ey je op we;omega
 ·clear * - previous;omega
 ·clear * - pa;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ex ey je op we;omega
 ·clear * - score62;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r0;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - ;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ eu ez;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ eu ez;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
end ProofsCompanionFourU63

section ProofsCompanionHaX65
set_option linter.all false
set_option Elab.async false
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree65haX {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rD rE rF fee:ℤ}
 (j:0≤ b)
 (x:0≤ -i+e)
 (b1:0≤ 1-e)
 (B:0≤ H)
 (N:0≤ 1-i-H)
 (b5:0≤ a)
 (I:0≤ a-z)
 (d0:0≤ z)
 (b0:0≤ 1-z)
 (e4:0≤ m)
 (d5:0≤ 2*o+4*g-m)
 (C:0≤ k+2*i-m)
 (g5:0≤ -2*d+o)
 (p:0≤ 1+2*d-o)
 (a2:0≤ -a-2*d+3*o+i)
 (E:0≤ g)
 (t:0≤ yy)
 (q:0≤ -l+2*s-o)
 (L:0≤ k+3*i+T)
 (a1:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (e5:0≤ -2*l+4*i+3*m)
 (A:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (Xh:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (W:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (c0:0≤ -k+2*a+4*R-4*H+2*xr)
 (c2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (F:0≤ a-o-yy+R-g+zz)
 (c4:0≤ -a+o+yy-R+g-zz)
 (h3:0≤ l+o+2*T+2*g∨0≤ -2*yy-2*R+2*T+2*g)
 (J:0≤ 2+yy+v-g)
 (g0:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v)
 (j2:0≤ 11*k-16*s+4*a+8*d-2*z+40*i-4*b+8*yy+4*v)
 (a6:0≤ 13*k-20*s+6*a+12*d-4*z+52*i-8*b+16*yy+8*v)
 (s2:0≤ rA)
 (S:0≤ 2-rA)
 (V:0≤ yy+v-g+rA)
 (a3:0≤ 2-rE)
 (g8:0≤ 2-rF)
 (r5:0≤ -xr+rE∨0≤ -4+xr-rE)
 (d7:0≤ -d∨0≤ -1+d)
 (c3:0≤ -rA∨0≤ -2+rA)
 (e3:0≤ -4-k-2*z∨0≤ k+2*z)
 (n:0≤ -4+yy-g+rA∨0≤ -yy+g-rA)
 (j5:0≤ yy-g+rA∨0≤ -4-yy+g-rA)
 (r7:0≤ 4-k-2*z∨0≤ -8+k+2*z)
 (v1:0≤ -8-4*R∨0≤ 4+4*R)
 (u8:0≤ -8-R+T+2*zz∨0≤ 4+R-T-2*zz)
 (y1:0≤ 8-k-2*z∨0≤ -12+k+2*z)
 (l0:0≤ 4-4*yy+4*g-xr-4*rA+rE∨0≤ -8+4*yy-4*g+xr+4*rA-rE)
 (v0:0≤ -12-R+T+2*zz∨0≤ 8+R-T-2*zz)
 (C5:0≤ 12-5*R+T∨0≤ -16+5*R-T)
 (plusadv35:0≤ a+e-i-m∨0≤ -m∨0≤ (m-a-e+i-(2*g))-8∨0≤ 6-(m-a-e+i-(2*g)))
 (plusaug14:0≤ 1+o)
 (plusaug26:0≤ 1-i)
 (plusaug75:0≤ -(yy)+(1)∨0≤ (yy)-(2))
 (plush1:0≤ v-g+yy+zz-xr+rE)
 (plush2:0≤ v-g+yy+zz-yr+rF)
 (plusintI:0≤ -i∨0≤ i-1)
 (plusparA:0≤ -a∨0≤ a-2∨0≤ z-1):
 0≤3*k-1*l-3*s+1*a+2*d+10*i+4*yy+2*v:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (.branch 14 (.branch 7 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 5 (.branch 4 (.leaf a) (.leaf d)) (.branch 6 (.leaf o) (.leaf z)))) (.branch 10 (.branch 8 (.leaf i) (.branch 9 (.leaf b) (.leaf yy))) (.branch 12 (.branch 11 (.leaf R) (.leaf H)) (.branch 13 (.leaf T) (.leaf v))))) (.branch 21 (.branch 17 (.branch 15 (.leaf w) (.branch 16 (.leaf g) (.leaf e))) (.branch 19 (.branch 18 (.leaf m) (.leaf π₀)) (.branch 20 (.leaf xr) (.leaf yr)))) (.branch 25 (.branch 23 (.branch 22 (.leaf uu) (.leaf zz)) (.branch 24 (.leaf rA) (.leaf rB))) (.branch 27 (.branch 26 (.leaf rD) (.leaf rE)) (.branch 28 (.leaf rF) (.leaf fee))))))
  (.branch 30 (.branch 15 (.branch 7 (.branch 3 (.branch 1 row68_27 (.branch 2 row68_104 row68_167)) (.branch 5 (.branch 4 row68_7 row68_9) (.branch 6 row68_8 row68_4))) (.branch 11 (.branch 9 (.branch 8 row68_18 row68_5) (.branch 10 row68_115 row68_109)) (.branch 13 (.branch 12 row68_105 row68_2) (.branch 14 row68_3 row68_33)))) (.branch 22 (.branch 18 (.branch 16 row68_65 (.branch 17 row68_0 row68_35)) (.branch 20 (.branch 19 row68_1 row68_150) (.branch 21 row68_116 row68_388))) (.branch 26 (.branch 24 (.branch 23 row68_224 row68_191) (.branch 25 row68_129 row68_151)) (.branch 28 (.branch 27 row68_152 row68_153) (.branch 29 row68_446 row68_231))))) (.branch 45 (.branch 37 (.branch 33 (.branch 31 row68_181 (.branch 32 row68_287 row68_228)) (.branch 35 (.branch 34 row68_21 row68_124) (.branch 36 row68_426 row68_192))) (.branch 41 (.branch 39 (.branch 38 row68_285 row68_394) (.branch 40 row68_55 row68_402)) (.branch 43 (.branch 42 row68_309 row68_427) (.branch 44 row68_490 row68_642)))) (.branch 52 (.branch 48 (.branch 46 row68_658 (.branch 47 row68_488 (.leaf (.alt (.le (.num 0) (.sub (.sub (.num 8) (.var 0)) (.mulL 2 (.var 6)))) (.le (.num 0) (.add (.add (.neg (.num 12)) (.var 0)) (.mulL 2 (.var 6)))))))) (.branch 50 (.branch 49 row68_602 row68_811) (.branch 51 (.leaf (.alt (.le (.num 0) (.add (.sub (.num 12) (.mulL 5 (.var 10))) (.var 12))) (.le (.num 0) (.sub (.add (.neg (.num 16)) (.mulL 5 (.var 10))) (.var 12))))) row68_708))) (.branch 56 (.branch 54 (.branch 53 row68_61 row68_12) (.branch 55 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 9)) (.num 1))) (.le (.num 0) (.sub (.var 9) (.num 2))))) row68_327)) (.branch 58 (.branch 57 row68_805 row68_495) (.branch 59 row68_89 (.leaf (.lt (.add (.add (.add (.add (.add (.sub (.sub (.mulL 3 (.var 0)) (.mulL 1 (.var 1))) (.mulL 3 (.var 2))) (.mulL 1 (.var 3))) (.mulL 2 (.var 4))) (.mulL 10 (.var 7))) (.mulL 4 (.var 9))) (.mulL 2 (.var 13))) (.num 0)))))))))
  (.step 41 (.sum 13 5 0xc16a07214982546a) (.step 42 (.step 21 (.sum 19 16 0x170551107832063c43a14810f1111623b01c14140a4310a0521e1c4000487cf0150320d1246a) (.step 22 (.sum 14 11 0x247681508529110c3e90ea02c9089414504a400) (.step 22 (.sum 17 13 0x502a320b590788874e44450160d07048ec1c14160938150a8342422) (.step 23 (.sum 14 11 0x102b507a43ad09244480bb02c51d8c1430a2054) (.sum 19 18 0x9815c843a1c811211104c170640a688ec190383e0a0505218850390f06a0c204000287d201505a3513402))))) (.step 22 (.sum 17 14 0x1e82cb446dc161d07038809c0a5e3b19039e824c400582a2706978456420) (.step 19 (.step 40 (.sum 19 16 0x848ec6d1a8602a0f0529c0a1691181a1f0f43c0d8505c09b32100941a27828250307a042a400) (.step 22 (.sum 18 19 0x10c161f0301c08540b08826311d8ac32541415436121485c28070f1544a0d00150541f0681c6a551c2a420) (.sum 14 12 0x31d8c6a31a2854614144660b08267093c203068c0a))) (.step 21 (.step 40 (.sum 19 16 0x170541903052043c446588ecd01400e0a0a05218850290f0e2000243e100a819068923544420) (.step 22 (.sum 19 19 0x260a92e0b1e02c4204c31028923b0f432740a0790d81a071e44a0c800070f9d02a0c41a168d0551a8f23858420) (.sum 15 12 0x1054d091223302c281451d88280c2860a85068a355420))) (.step 22 (.step 40 (.sum 18 17 0x602a2b058340859118c02c05070e476481407c140614844280d0f0640010150641a0d1aa6420) (.sum 18 14 0x280a8ac160d0308446500b0941c111d94050061480c1270150d41a1108b8420)) (.step 43 (.step 23 (.step 40 (.sum 14 11 0x102bd09244680bb02c51db0503050c284159420) (.step 38 (.sum 16 19 0x302b840624167c243446782c282644483c0a2c7624306850243698542c1a3c6a246e204ccc20) (.sum 17 19 0x3a0aec80c5c16121d790904889902ef0162809968906c0a523b170c2486c2c18102b1b1aa48dc704c))) (.step 40 (.sum 20 18 0x1302b0e408484460982e0640a34476900500640e07c14050520c4280e43c0d418204000143e480560b46a13402) (.step 38 (.sum 16 19 0x302b840624167c243446782c282644483c0a2c7624306850243698542c1a3c6a246e204ccc20) (.step 28 (.step 44 (.sum 15 19 0x901920b342460584098a24240a28ec30c28282436681d4150a0d546a48dc4130c2c5420) (.step 54 (.step 39 (.sum 16 18 0x302b84060c16340c6424082e602c20264448140a247624304436604e441a446e18581402) (.step 57 (.step 58 (.step 45 (.step 49 (.sum 20 22 0x1582b64c06bb43a554441c82e3302c19026524484a40ac647629430b84363fc0e3fc3c31c187f400550565246ecf8722e4223306239402) (.sum 21 22 0x805780406222220380b81204ce04485823b1c10c13886c4040e2021e0b106022070804002202b3811bb5c0e46c0741c211088188bb0b41c402)) (.sum 17 18 0xa05664062a0b1409868902c401a05311d83860443652070d0628800446ec8391d0882098205a)) (.step 58 (.sum 19 21 0x32476260e9801c8e2370605438890191183e200643a3886c390c034171b02b6404c49080420c42c163c81ce10186a013c400) (.sum 16 16 0x182b5c061c1618263448144064761c3034360c3c1c189400346ed87248743c22))) (.step 49 (.sum 15 17 0x102b482d50eae124c44405de0b14133c0a58ed10d8e0c485670d821c90314402) (.step 47 (.step 46 (.sum 18 19 0x1382a4f0580c081d118d02c25028447668141a436670380c3c0500210540b06a346a0d088e42034170c85e) (.step 45 (.step 48 (.step 58 (.sum 15 9 0x240628185120618405620c081d042c085a) (.step 58 (.sum 18 19 0xc02b81018841679090c446780b0a02641120a476210c1a050210d8986029068e46a211b8e074061332420) (.sum 15 19 0x20a92031c16384860b0413144818ec30c1c281436209ce152235146e40e8f08042d105e))) (.sum 18 17 0x5c1631090282e300b040261d0284476210d8b40e05060806080150f46a211b8085a15008585e)) (.sum 17 15 0x500ad8868c40c421d190918058a026223b180e088356072302c51080c0b8585a))) (.step 45 (.step 48 (.sum 16 18 0x202b640634242446302c10263448341014761c30105090563060141a10725420085a185e) (.step 58 (.sum 20 21 0x8b02b3e4066b4347f40c0143a8b4440a02e3002c4a8261f448104760fc30044183a8388b0561f46e960728207445062144023f85e) (.step 51 (.sum 21 20 0x101582d05888848024460a8171100b06804c164100e2020d11d8a086c0c4180b2000170f8a00c142054230331411b8088401085e) (.step 58 (.sum 18 20 0x600ace4060f059843af10918444320bbc02c500987448511d83c30410d8541824180c0540d1a9046e701d19402) (.step 51 (.sum 19 18 0x100150a82e1c0582809836205d410608ecb10d8b6140c4180e070d100368332c46e580983e168aa013b85e) (.step 51 (.sum 16 15 0xc02bc434440cc444202e302644183038c0568066607240746062085ac402) (.sum 16 19 0x24060c16140c6424082e602c20261448240424760c3044363060c054141a3066146a446e1074))))))) (.sum 17 19 0x5c0ad2819c43a2a0425110405c702c64133902a68ec543c1c1c2900120ad70729a10261688804705e)))))) (.sum 15 20 0x60571018a0b1c3af8487118817782c504c9121e052c76286090d8c2a0c1a38d521b12372402))) (.sum 18 15 0x602a19058240c030905446320b05c1c0b1d8c85004148603846150841a0b08a2c20))))) (.step 23 (.sum 18 20 0x3e0ae840683058a4462c0b9802651120ac0a611d8a430510d8940e490004c3e401580c1a971a9446e19109a420) (.step 49 (.step 40 (.sum 16 19 0x502b64062c16e4247446282ef02c50263448740a54761c3070505436246a346e542010625402) (.step 48 (.step 50 (.sum 16 18 0x8406341610643c24482c182644480c0a1c76243078503436385610601c1a4c6a346e7c20) (.sum 18 19 0xa82b410182c160619154242b119382c1a09884482f0286c76110c0b8500b0d858601b0685c6a0b1ba0c20)) (.sum 18 20 0x511d9046e0d1a8906030158744861111843a410d83c30320bbc02c600ad4026f109054180f059c40a390199402))) (.sum 16 17 0x502b84069c241446782c282644483c0a2c76243078562c1a3c6a446e6c42cc202062))))))))))
  ⟨⟨⟨⟨⟨j,⟨x,b1⟩⟩,⟨⟨B,N⟩,⟨b5,I⟩⟩⟩,⟨⟨⟨d0,b0⟩,⟨e4,d5⟩⟩,⟨⟨C,g5⟩,⟨p,a2⟩⟩⟩⟩,⟨⟨⟨E,⟨t,q⟩⟩,⟨⟨L,a1⟩,⟨e5,A⟩⟩⟩,⟨⟨⟨Xh,W⟩,⟨c0,c2⟩⟩,⟨⟨F,c4⟩,⟨h3,J⟩⟩⟩⟩⟩,⟨⟨⟨⟨g0,⟨j2,a6⟩⟩,⟨⟨s2,S⟩,⟨V,a3⟩⟩⟩,⟨⟨⟨g8,r5⟩,⟨d7,c3⟩⟩,⟨⟨e3,n⟩,⟨j5,r7⟩⟩⟩⟩,⟨⟨⟨v1,⟨u8,y1⟩⟩,⟨⟨l0,v0⟩,⟨C5,plusadv35⟩⟩⟩,⟨⟨⟨plusaug14,plusaug26⟩,⟨plusaug75,plush1⟩⟩,⟨⟨plush2,plusintI⟩,⟨plusparA,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r65haX (r:Cell .ha o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .ha k l s a d o i b yy P R H T v)
 (det0:BonusSite63 .ha false (k+4*H) o l a g yy R T v fee):
 0≤3*k-1*l-3*s+1*a+2*d+10*i+4*yy+2*v:=by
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
 obtain ⟨x₀,y₀,u₀,z₀,hx,hy,hu,hz,det⟩:=det0
 rw[show x₀=xr by omega,show y₀=yr by omega,show u₀=uu by omega,show z₀=zz by omega] at det
 simp only[detail63,Bool.false_eq_true,if_false,if_true] at det
 obtain ⟨a₀,a₁,a₂,a₃⟩:=det
 refine tree65haX (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%4)) (rB:=((xr+uu)%4)) (rD:=((R-T+xr+uu)%4)) (rE:=((xr)%4)) (rF:=((yr)%4)) (fee:=fee) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r3;omega
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r35;omega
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
 ·clear * - r17;omega
 ·clear * - r45;omega
 ·clear * - r38;omega
 ·clear * - r12 r8;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r20 r8;omega
 ·clear * - r18 r25 r43;omega
 ·clear * - r18 r19 r41 r43 r8;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ez;omega
 ·clear * - ez;omega
 ·clear * - la;omega
 ·clear * - ex ey je op we;omega
 ·clear * - pa;omega
 ·clear * - pd;omega
 ·clear * - pe;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex nc;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - r26;omega
 ·clear * - r0 r7 r6 r5 r13;omega
 ·clear * - r0;omega
 ·clear * - r32 r30 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear * - r32 r30 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear * - r32 r30 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear * - ;omega
 ·clear * - ;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
end ProofsCompanionHaX65

section ProofsCompanionFourU65
set_option linter.all false
set_option Elab.async false
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree65fourU {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA fee:ℤ}
 (w:0≤ i)
 (D:0≤ -i+e)
 (j:0≤ H)
 (c6:0≤ 1-i-H)
 (b3:0≤ -H+e)
 (y:0≤ a-z)
 (t:0≤ 1-z)
 (p9:0≤ m)
 (f3:0≤ 2*o+4*g-m)
 (C:0≤ k+2*i-m)
 (d6:0≤ -2*d+o)
 (x:0≤ g)
 (f:0≤ yy)
 (J:0≤ -l+2*s-o)
 (u:0≤ k+3*i+T)
 (b7:0≤ 1+4*R-e+π₀)
 (b1:0≤ 1+4*T+π₀)
 (S:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (h6:0≤ -2*l+4*i+3*m)
 (n:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (rowX63:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (I:0≤ -k+2*a+4*R-4*H+2*xr)
 (a0:0≤ k-2*a-4*R+4*H-2*xr)
 (A:0≤ l+2*a-o+4*R-2*g+2*yr)
 (c0:0≤ a-o+2*R-T-2*g+uu)
 (N:0≤ -a+o-2*R+T+2*g-uu)
 (k6:0≤ a-o-yy+R-g+zz)
 (e4:0≤ -a+o+yy-R+g-zz)
 (Q:0≤ -xr∨0≤ -yr)
 (a5:0≤ 9*k-l-10*s+2*a+4*d-o-3*z+31*i+3*H)
 (d3:0≤ 9*k-12*s+2*a+4*d-2*z+30*i+2*H)
 (n4:0≤ -k+2*z+xr∨0≤ -4+k-2*z-xr)
 (e7:0≤ -4-k+2*z+xr∨0≤ k-2*z-xr)
 (l7:0≤ -4-k-2*z+R-T∨0≤ k+2*z-R+T)
 (e2:0≤ -4-k+2*z+R-T∨0≤ k-2*z-R+T)
 (plusadv40:0≤ -8-(xr-2*zz)∨0≤ (xr-2*zz)-(0))
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut30:0≤ (8)-(4*d-2*uu)∨0≤ (4*d-2*uu)-(12))
 (plusmiX:0≤ (xr)∨0≤ -(xr)-8)
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusplG:0≤ -(g-yy)∨0≤ (g-yy)-8)
 (plusplX:0≤ -(xr)∨0≤ (xr)-8)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusred:0≤ -g∨0≤ -yy):
 0≤1*k-1*s+1*a-3*z+6*i-4*b+1*R+2*H:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 4 (.leaf a) (.branch 5 (.leaf d) (.leaf o)))) (.branch 9 (.branch 7 (.leaf z) (.branch 8 (.leaf i) (.leaf b))) (.branch 10 (.leaf yy) (.branch 11 (.leaf R) (.leaf H))))) (.branch 18 (.branch 15 (.branch 13 (.leaf T) (.branch 14 (.leaf v) (.leaf g))) (.branch 16 (.leaf e) (.branch 17 (.leaf m) (.leaf π₀)))) (.branch 21 (.branch 19 (.leaf xr) (.branch 20 (.leaf yr) (.leaf uu))) (.branch 22 (.leaf zz) (.branch 23 (.leaf rA) (.leaf fee))))))
  (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 1 row68_6 (.branch 2 row68_11 row68_7)) (.branch 4 row68_9 (.branch 5 row68_32 row68_4))) (.branch 9 (.branch 7 row68_5 (.branch 8 row68_17 row68_13)) (.branch 10 row68_10 (.branch 11 row68_2 row68_26)))) (.branch 18 (.branch 15 (.branch 13 row68_0 (.branch 14 row68_35 row68_1)) (.branch 16 row68_36 (.branch 17 row68_20 row68_39))) (.branch 21 (.branch 19 row68_15 (.branch 20 row68_95 row68_81)) (.branch 22 row68_29 (.branch 23 row68_14 row68_24))))) (.branch 36 (.branch 30 (.branch 27 (.branch 25 row68_22 (.branch 26 row68_40 row68_28)) (.branch 28 row68_37 (.branch 29 row68_70 row68_86))) (.branch 33 (.branch 31 row68_456 (.branch 32 row68_210 row68_156)) (.branch 34 row68_643 (.branch 35 row68_644 (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 8)) (.sub (.var 18) (.mulL 2 (.var 21))))) (.le (.num 0) (.sub (.sub (.var 18) (.mulL 2 (.var 21))) (.num 0))))))))) (.branch 42 (.branch 39 (.branch 37 row68_163 (.branch 38 row68_12 row68_16)) (.branch 40 row68_31 (.branch 41 row68_102 row68_334))) (.branch 45 (.branch 43 (.leaf (.alt (.le (.num 0) (.var 18)) (.le (.num 0) (.sub (.neg (.var 18)) (.num 8))))) (.branch 44 row68_62 row68_813)) (.branch 47 (.branch 46 row68_487 row68_57) (.branch 48 row68_79 (.leaf (.lt (.add (.add (.sub (.add (.sub (.add (.sub (.mulL 1 (.var 0)) (.mulL 1 (.var 2))) (.mulL 1 (.var 3))) (.mulL 3 (.var 6))) (.mulL 6 (.var 7))) (.mulL 4 (.var 8))) (.mulL 1 (.var 10))) (.mulL 2 (.var 11))) (.num 0)))))))))
  (.step 33 (.step 19 (.sum 14 10 0x3048c6050108422098c0e9130c1c3000c0a) (.step 19 (.step 17 (.sum 18 13 0x12412100882c20070201c1e21180841847010a04220098a40e81130440a) (.sum 16 12 0x2412082214080c1e24602418540420422026844c241c240a)) (.sum 14 8 0x31814042108826913141c3058c0a))) (.step 42 (.step 32 (.step 17 (.step 28 (.step 43 (.sum 12 2 0xc4c856) (.step 43 (.step 19 (.sum 16 13 0x4c121c0218381822142c1c1e2460384020261c0e8056ac0c2c0a) (.step 19 (.sum 15 13 0x2412280420e08110c2c283c5180c201418204d015aa06140a) (.sum 16 15 0x24121402183810220c2c141e24602840240420268056940c241c2416240a))) (.step 43 (.sum 14 11 0x141230088382088c2c307a406610144a215b40c) (.step 43 (.sum 13 7 0x3049070840607512a0ad40a) (.step 43 (.sum 13 4 0x41c21010ad40c) (.step 43 (.sum 13 4 0x609303a894856) (.sum 14 9 0x141220e0c2c9019840503a056903140a))))))) (.step 43 (.sum 12 2 0xc4c856) (.step 43 (.sum 20 15 0x1542e094120441a2a0380d42c0443a20460084141a0400ac1006c24800568040c184000840a) (.step 43 (.step 40 (.sum 12 2 0xc4c850) (.step 40 (.sum 20 15 0x1542e094120441a2a0380d42c0443a20460084141a0400ac1006c2480050080568840c18400) (.step 40 (.sum 14 10 0x3048c022088c2c307a4064100850215a40c) (.sum 15 9 0x142e407050b2203204018203090828440c)))) (.step 43 (.sum 15 10 0xa171412407050b220320401820309202b440a) (.step 43 (.step 45 (.sum 13 4 0x42021590b540c) (.step 40 (.sum 12 2 0xc4c850) (.step 40 (.sum 20 15 0x1542e094120441a2a0380d42c0443a20460084141a0400ac1006c24800508040c184000840a) (.step 40 (.sum 13 10 0x1044c2c604307b80c8408282169818c0a) (.sum 15 9 0x142e407050b2203204018203090828440c))))) (.step 43 (.sum 13 4 0x609303a894856) (.sum 14 9 0xc1230b24064100c0e815940c500140a)))))))) (.step 45 (.sum 15 11 0x9048a0108221858307920328406894616a206140a) (.step 28 (.sum 12 2 0x83885a) (.step 40 (.sum 12 2 0xc4c850) (.step 40 (.sum 20 15 0x1542e094120441a2a0380d42c0443a20460084141a0400ac1006c24800508040c184000840a) (.step 40 (.sum 15 14 0xa172038204490b1204141ec80c81006080c24a0a08169206240a) (.sum 15 9 0x142e407050b2203204018203090828440c))))))) (.step 39 (.step 19 (.sum 16 9 0xc2a2460284064042026804e1854c400140a) (.step 19 (.sum 15 9 0xc2a28c06100a0c4404204d013842a6400) (.step 34 (.sum 14 9 0xc602111404209a04e903141c3058c0a) (.step 45 (.sum 15 10 0x6151460208821022021026809c216b2001416) (.step 28 (.sum 12 2 0x83885a) (.step 20 (.step 17 (.sum 16 17 0x142e1412141a203810220c2c142024600840141024044026804e185a540c74002416) (.step 46 (.sum 21 19 0xc50b85083462038120110800a052858244201220410118020828170400261224009a0009c6905a1a42e209031bc8001040a) (.step 35 (.step 47 (.sum 19 19 0x50b80e010342a040700608860140143a0384041180420a0a040528081809a00270405a0c0b840178ca0642c00) (.sum 17 16 0x609030a8605044600e0a090d94808402608234013810ba205e56061107158001c0a)) (.sum 16 14 0xc02142a08220c202460304024188404243420261046804e205ccc00)))) (.step 46 (.sum 20 18 0xd42e064021a038030280342c204600143c084141404406c2432404140268004e0605a0585c3240c884000440a) (.step 35 (.step 47 (.sum 18 15 0x74020e0a0342c31180143c250501c1029013004e18168505d60179e40c95000440a) (.step 31 (.sum 21 18 0x5f85c0840210e0d17c0e00805011c2c0721d12518048828474361120211a0f84708d2404e0202e91c17a248182c40a) (.sum 20 16 0x342e0240204c2a06038010280343a2446000c3c09414504040903e9004e0105d4540c6b4000b40a))) (.step 17 (.sum 16 17 0x142e1412141a203810220c2c142024600840141024044026804e185a540c74002416) (.sum 16 14 0xc02142a08220c202460304024188404243420261046804e205ccc00)))))))))) (.step 19 (.sum 16 9 0xc2a2460284064042026844cc04e1854140a) (.step 19 (.sum 15 9 0xc2a28c06100a0c4404204d11330270854) (.step 17 (.step 34 (.sum 14 11 0x14122088c2c308240681108407129854b030c0a) (.sum 16 14 0x1412142a08220c20346010442040a4043026c44ce84e2c0c34160c0a)) (.step 46 (.step 34 (.step 40 (.sum 12 2 0xc4c850) (.step 40 (.sum 14 9 0xc602111404209a050903141c3058c0a) (.step 40 (.sum 15 11 0x3008811142c28403021e0340446081014282a240a) (.step 35 (.step 41 (.step 20 (.step 47 (.sum 17 16 0xe01110c830448028161607081480ca0443c201613840a4c854102e601788818140a) (.step 36 (.sum 12 3 0xc0284884e) (.step 36 (.sum 15 10 0xa192028208850d88200846a0902148c2a105e) (.sum 17 18 0x3804142a0c11100a038406460121b04102080860260823081230899384e302808179c818240a)))) (.step 47 (.sum 17 14 0x980444320411080a038580c203203181109080484e10291e15300bc340a) (.step 44 (.sum 17 15 0x13008886408221014070b018406406302212100909c20523c2a6016300bc340a) (.sum 15 14 0x60108221840518082214184808409a226084e40a04162206140a)))) (.step 31 (.sum 16 15 0x1c021822242c1c202430840624144044403e8c4a60501052e40c4416240a) (.step 28 (.sum 15 11 0x30a841c146088084108813083e8899813a2061416) (.sum 18 18 0x90b81c02090a8241a100e0182207080946069010704234098403e91133184e08172040c25058140a)))) (.sum 17 18 0x3804182206160708088c020442c2011060c808443420130811a0899384e242a081708818140a))))) (.step 28 (.sum 15 10 0x615083828c041104204404204d11330271416) (.sum 25 12 0x32d230065a173f8409d96844c32d02219680e065a85c65a0260cb6121969058cb4818cb4404))) (.step 34 (.step 40 (.sum 12 2 0xc4c850) (.step 40 (.sum 14 9 0xc602111404209a050903141c3058c0a) (.step 40 (.sum 15 11 0x3008811142c28403021e0340446081014282a240a) (.step 41 (.step 20 (.step 35 (.step 47 (.sum 16 12 0xc022432082240280c2040444040084e10524054205cc05e) (.sum 17 18 0x28040c2a08110c0a0284044600e0a090d948084026082341131709c4850042e8817958181c0a)) (.sum 16 14 0xc02142a08220c202460304024188404243420261046844cc84e205c)) (.step 47 (.sum 17 14 0x980444320411080a038580c203203181109080484e10291e15300bc340a) (.step 44 (.sum 17 15 0x13008886408221014070b018406406302212100909c20523c2a6016300bc340a) (.sum 15 14 0x60108221840518082214184808409a226084e40a04162206140a)))) (.step 31 (.sum 16 15 0x1c021822242c1c202430840624144044403e8c4a60501052e40c4416240a) (.step 45 (.sum 15 11 0x30a8a3044042084409841f444cc09c216a2061416) (.step 20 (.sum 19 17 0xdc021b0442c0a016160dc202c8c0170510022224042c04c0c0fac22630850100b416173360615c0a) (.sum 17 16 0x1a010808810500c2c1210111802828404432021009a0898304e3c280416a0818440a)))))))) (.step 28 (.sum 15 10 0x615083828c041104204404204d11330271416) (.step 45 (.sum 15 10 0x61514602088210220210268899813842d1416) (.step 35 (.step 20 (.step 47 (.sum 17 17 0xc020a150208880500c202230090506080c404201341132509c105a102e10178c818241c) (.step 40 (.sum 12 2 0xc4c850) (.step 40 (.sum 18 16 0x3008242a0208840280308084600905040406101080267a13a005008170e40c19070240a) (.step 40 (.sum 16 19 0x8226028242c0c200c0824603c063414a43620265046844c684e9050905a705da05e340c340a) (.sum 17 18 0x28040c2a08110c0a0284044600e0a090d948084026082341131709c4850042e8817958181c0a))))) (.step 47 (.sum 16 16 0x2c02082220281c2c0c2024082460441408402026844c884e385ae05e440c140a) (.step 44 (.sum 19 19 0x6b00814110c028148580b08052301440630828090d8501301046508991a13aa02c1505a040bb58178c2060640a) (.step 36 (.sum 12 3 0xc0284884e) (.step 36 (.sum 12 3 0xc18848858) (.step 40 (.sum 12 2 0xc4c850) (.step 40 (.sum 20 16 0x342e0240204c2a06038010280343a2446000c3c0904050404090486b04e900500105d4540c0b40a) (.step 40 (.sum 16 17 0x822242c0c200c0824603c06a436241820265046844c384ec050c058905aa05d640a) (.step 31 (.sum 16 14 0x140208281c2c64064436503e20461048544a3850405d405e840c240a) (.sum 17 15 0x90081854102204140508088c0a4042013040f82091044c70270e1410818240a)))))))))) (.sum 16 14 0xc02142a08220c202460304024188404243420261046844cc84e205c))))))))))) (.step 39 (.step 19 (.sum 16 11 0x2c120c2a2460640420262c0e804e1054540c7400140a) (.step 19 (.sum 15 11 0x70486151460283110108131c0e809c4151a063400) (.sum 15 12 0x182430a8a30440420844098607404e20a95032a001416))) (.step 19 (.sum 16 11 0x2c120c2a2460640420262c0e844c704e1054540c140a) (.step 19 (.sum 15 11 0x70486151460283110108131c0e8898c13882a340c) (.sum 15 12 0x182430a8a30440420844098607444ca09c4152a061416))))))
  ⟨⟨⟨⟨⟨w,⟨D,j⟩⟩,⟨c6,⟨b3,y⟩⟩⟩,⟨⟨t,⟨p9,f3⟩⟩,⟨C,⟨d6,x⟩⟩⟩⟩,⟨⟨⟨f,⟨J,u⟩⟩,⟨b7,⟨b1,S⟩⟩⟩,⟨⟨h6,⟨n,rowX63⟩⟩,⟨I,⟨a0,A⟩⟩⟩⟩⟩,⟨⟨⟨⟨c0,⟨N,k6⟩⟩,⟨e4,⟨Q,a5⟩⟩⟩,⟨⟨d3,⟨n4,e7⟩⟩,⟨l7,⟨e2,plusadv40⟩⟩⟩⟩,⟨⟨⟨plusaug0,⟨plusaug26,plusaug29⟩⟩,⟨plusaug30,⟨plusboost63,pluscut30⟩⟩⟩,⟨⟨plusmiX,⟨plusone62,plusplG⟩⟩,⟨⟨plusplX,pluspolar62⟩,⟨plusred,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r65fourU (r:Cell .four o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .four k l s a d o i b yy P R H T v)
 (det0:BonusSite63 .four false (k+4*H) o l a g yy R T v fee):
 0≤1*k-1*s+1*a-3*(a%2)+6*i-4*b+1*R+2*H:=by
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
 obtain ⟨x₀,y₀,u₀,z₀,hx,hy,hu,hz,det⟩:=det0
 rw[show x₀=xr by omega,show y₀=yr by omega,show u₀=uu by omega,show z₀=zz by omega] at det
 simp only[detail63,Bool.false_eq_true,if_false,if_true] at det
 obtain ⟨a₀,a₁,a₂,a₃,a₄,⟨a₅,a₆,a₇⟩⟩:=det
 refine tree65fourU (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%8)) (fee:=fee) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r35;omega
 ·clear * - hh;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r27;omega
 ·clear * - r17;omega
 ·clear * - r45;omega
 ·clear * - r38;omega
 ·clear * - r39;omega
 ·clear * - r24;omega
 ·clear * - r18 r23 r44 r6 r7 r9;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r18 r25 r43;omega
 ·clear * - r18 r19 r41 r43 r8;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - ez;omega
 ·clear * - tz;omega
 ·clear * - pa;omega
 ·clear * - pc;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ex ey je op we;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r33 r0 r3 r5 r11;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r40;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r20 r8;omega
 ·clear * - red;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
end ProofsCompanionFourU65

section ProofsCompanionTilt63
set_option linter.all false
set_option Elab.async false
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree63tilt {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz rA rB rC:ℤ}
 (v:0≤ i)
 (f6:0≤ b)
 (a5:0≤ -i+e)
 (f1:0≤ 1-e)
 (p:0≤ H)
 (d3:0≤ 1-i-H)
 (f3:0≤ -H+e)
 (M:0≤ a)
 (q:0≤ a-z)
 (a1:0≤ 1-z)
 (f8:0≤ m)
 (N:0≤ 2*o+4*g-m)
 (c4:0≤ k+2*i-m)
 (a6:0≤ 1+2*d-o)
 (B:0≤ -a-2*d+3*o+i)
 (b0:0≤ g)
 (L:0≤ yy)
 (h:0≤ -l+2*s-o)
 (y:0≤ k+3*i+T)
 (a7:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (I:0≤ -2*l+4*i+3*m)
 (d0:0≤ 2*a+2*i+4*R+m)
 (c1:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (n:0≤ -k+2*a+4*R-4*H+2*xr)
 (g1:0≤ k-2*a-4*R+4*H-2*xr)
 (rowX63:0≤ l+2*a-o+4*R-2*g+2*yr)
 (j:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (K:0≤ a-o+2*R-T-2*g+uu)
 (b5:0≤ a-o-yy+R-g+zz)
 (c5:0≤ -a+o+yy-R+g-zz)
 (U:0≤ -xr+yr∨0≤ yr)
 (b3:0≤ -xr∨0≤ -yr)
 (D:0≤ yr-uu∨0≤ yr-zz)
 (x:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (V:0≤ -4-yy+g∨0≤ yy-g)
 (d7:0≤ -H∨0≤ -1+H)
 (d2:0≤ -d∨0≤ -1+d)
 (e3:0≤ -k+l-o-2*g∨0≤ -4+k-l+o+2*g)
 (e5:0≤ -4-k+2*a+2*zz∨0≤ k-2*a-2*zz)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug26:0≤ 1-i)
 (plusaug81:0≤ -(d)+(1)∨0≤ (d)-(2))
 (plusaug95:0≤ -(a-z)+(0)∨0≤ (a-z)-(2))
 (plusintA:0≤ -a∨0≤ a-1)
 (plusintD:0≤ -d-1∨0≤ d)
 (plusred:0≤ -g∨0≤ -yy)
 (plustail1:0≤ -(zz+(-1)*(g-yy))+(0)∨0≤ (zz+(-1)*(g-yy))-(2))
 (plustail130:0≤ -(xr+(1)*(2*R))+(-2)∨0≤ (xr+(1)*(2*R))-(0))
 (plustail131:0≤ -(xr+(1)*(2*R))+(0)∨0≤ (xr+(1)*(2*R))-(2))
 (plustail5:0≤ -(zz+(-1)*(2*g))+(0)∨0≤ (zz+(-1)*(2*g))-(2))
 (plustail51:0≤ -(yr+(1)*(2*R))+(0)∨0≤ (yr+(1)*(2*R))-(2)):
 0≤3*k-2*l+4*a+12*d-6*o-6*z+12*i:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 4 (.leaf a) (.branch 5 (.leaf d) (.leaf o)))) (.branch 9 (.branch 7 (.leaf z) (.branch 8 (.leaf i) (.leaf b))) (.branch 10 (.leaf yy) (.branch 11 (.leaf R) (.leaf H))))) (.branch 18 (.branch 15 (.branch 13 (.leaf T) (.branch 14 (.leaf w) (.leaf g))) (.branch 16 (.leaf e) (.branch 17 (.leaf m) (.leaf π₀)))) (.branch 21 (.branch 19 (.leaf xr) (.branch 20 (.leaf yr) (.leaf uu))) (.branch 23 (.branch 22 (.leaf zz) (.leaf rA)) (.branch 24 (.leaf rB) (.leaf rC))))))
  (.branch 26 (.branch 13 (.branch 6 (.branch 3 (.branch 1 row68_6 (.branch 2 row68_27 row68_11)) (.branch 4 row68_25 (.branch 5 row68_7 row68_9))) (.branch 9 (.branch 7 row68_32 (.branch 8 row68_8 row68_4)) (.branch 11 (.branch 10 row68_5 row68_17) (.branch 12 row68_13 row68_10)))) (.branch 19 (.branch 16 (.branch 14 row68_3 (.branch 15 row68_33 row68_26)) (.branch 17 row68_0 (.branch 18 row68_35 row68_1))) (.branch 22 (.branch 20 row68_108 (.branch 21 row68_15 row68_19)) (.branch 24 (.branch 23 row68_81 row68_29) (.branch 25 row68_14 row68_24))))) (.branch 39 (.branch 32 (.branch 29 (.branch 27 row68_23 (.branch 28 row68_22 row68_28)) (.branch 30 row68_37 (.branch 31 row68_72 row68_70))) (.branch 35 (.branch 33 row68_43 (.branch 34 row68_60 row68_227)) (.branch 37 (.branch 36 row68_52 row68_55) (.branch 38 row68_536 row68_399)))) (.branch 46 (.branch 42 (.branch 40 row68_54 (.branch 41 row68_164 row68_12)) (.branch 44 (.branch 43 row68_112 row68_252) (.branch 45 row68_815 row68_293))) (.branch 49 (.branch 47 row68_79 (.branch 48 (.leaf (.alt (.le (.num 0) (.add (.neg (.add (.var 21) (.mulL (-1) (.sub (.var 14) (.var 9))))) (.num 0))) (.le (.num 0) (.sub (.add (.var 21) (.mulL (-1) (.sub (.var 14) (.var 9)))) (.num 2))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.add (.var 18) (.mulL 1 (.mulL 2 (.var 10))))) (.neg (.num 2)))) (.le (.num 0) (.sub (.add (.var 18) (.mulL 1 (.mulL 2 (.var 10)))) (.num 0))))))) (.branch 51 (.branch 50 (.leaf (.alt (.le (.num 0) (.add (.neg (.add (.var 18) (.mulL 1 (.mulL 2 (.var 10))))) (.num 0))) (.le (.num 0) (.sub (.add (.var 18) (.mulL 1 (.mulL 2 (.var 10)))) (.num 2))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.add (.var 21) (.mulL (-1) (.mulL 2 (.var 14))))) (.num 0))) (.le (.num 0) (.sub (.add (.var 21) (.mulL (-1) (.mulL 2 (.var 14)))) (.num 2)))))) (.branch 52 (.leaf (.alt (.le (.num 0) (.add (.neg (.add (.var 19) (.mulL 1 (.mulL 2 (.var 10))))) (.num 0))) (.le (.num 0) (.sub (.add (.var 19) (.mulL 1 (.mulL 2 (.var 10)))) (.num 2))))) (.leaf (.lt (.add (.sub (.sub (.add (.add (.sub (.mulL 3 (.var 0)) (.mulL 2 (.var 1))) (.mulL 4 (.var 3))) (.mulL 12 (.var 4))) (.mulL 6 (.var 5))) (.mulL 6 (.var 6))) (.mulL 12 (.var 7))) (.num 0)))))))))
  (.step 43 (.step 40 (.step 45 (.sum 14 6 0x3070c0e3011c1a214205a) (.step 37 (.sum 21 11 0x51a0080b5680502b8250191081d8503c4220720e0af05ad08080c402) (.step 48 (.sum 14 9 0x14125010c183050c2e90210504159060) (.step 35 (.step 19 (.step 49 (.step 32 (.step 34 (.sum 16 13 0x1c1c60406436642060442c12dc1a1026246834349c102c006424) (.step 36 (.step 46 (.sum 15 11 0x11068634204820949030618205040b84181a086400) (.sum 15 12 0x40891068634204820949030618205040b84181a086400)) (.step 51 (.sum 15 13 0x2c326824501060d3826a83c31a2824640c3861c1418305066) (.step 44 (.sum 14 13 0x204090da41a9078c68812143430ba4088161062d042424) (.sum 14 14 0x4101436d068c689030c3050d20504161060419b410d001424))))) (.step 47 (.sum 15 12 0x4081908221c0c68c08c70c0a1a605a40bcc181a086400) (.step 31 (.step 36 (.step 46 (.sum 15 11 0x11068634204820949030618205040b84181a086400) (.sum 14 8 0x503941a20f943a812205c4178860)) (.sum 15 15 0x8101210241a207c90e0634141840908118a0a0c3028688181a084400)) (.sum 16 12 0x80403412641e603e44380c681c181c141434605a405e3400)))) (.sum 15 10 0x1207341a204c31a32061c30c0a0c189a084400)) (.step 51 (.step 39 (.step 36 (.step 34 (.sum 14 12 0x31a084e81110269080c1cf069c18504a4103019400) (.step 46 (.sum 15 11 0x11068634204820949030618205040b84181a086400) (.sum 15 12 0x40891068634204820949030618205040b84181a086400))) (.sum 16 12 0xc6830608050204e20481c301026241e241a3410640c6400)) (.step 39 (.sum 15 9 0xc6840cc4138c251432104cd069a095400) (.step 30 (.step 39 (.step 36 (.step 46 (.sum 15 11 0x11068634204820949030618205040b84181a086400) (.step 34 (.sum 15 14 0x2210103c8088d04ba0d282638d1506061a0c2e4811016b2083400) (.sum 15 12 0x40891068634204820949030618205040b84181a086400))) (.sum 17 14 0xa0780c32820915068704c841e0e3420120585ca40838271c140c0cc4400)) (.sum 15 12 0x207830c9a0d082618d11060825340c185d50218272066)) (.step 38 (.step 36 (.step 46 (.sum 15 11 0x11068634204820949030618205040b84181a086400) (.step 31 (.step 34 (.sum 16 14 0x242040444412841a3026103e1c686418243a104c0c2e2408205a5410) (.sum 15 12 0x40891068634204820949030618205040b84181a086400)) (.sum 15 13 0xc3248251068813103e18d0906121d20481094413102e1410))) (.step 50 (.sum 14 9 0x2412906902631a2418812084c4191410) (.step 39 (.step 49 (.sum 15 13 0xc6820c481410272048185c409920f241a882450412042400) (.step 22 (.step 46 (.sum 16 12 0x283c941218261468502c70480c34304e3050305c18666400) (.sum 14 11 0x2412906902631a202c906243a213205c4191410)) (.step 46 (.sum 17 14 0x1007820260e34100b04091240c2618050d140a1e05c48311819928206400) (.sum 16 13 0x9c12741a30261c68082c243a2048104c584e4850205c54105c00)))) (.step 46 (.step 22 (.sum 15 12 0x18d0c18302e6050409080f0a1a1c308058d0432066400) (.sum 16 13 0x303c1c32a40408260c68182c6c18204a704e4056c05c60666400)) (.step 22 (.sum 14 11 0x2412906902631a202c906243a213205c4191410) (.step 31 (.sum 16 16 0x1432c404541a3026103e1468082cbc18443a204c0c2e2408604e5050405c2066) (.sum 16 14 0xc328404841a3826103e1c68082cbc18443a204c504e2050405c4410))))))) (.sum 15 11 0x908081e241a487031a0425104c18688169a086400))))) (.step 44 (.step 49 (.step 36 (.step 46 (.sum 15 10 0x634205c20b04129024441a18303051a085400) (.step 34 (.step 30 (.sum 15 14 0x2210103c8088d04ba0d282638d1506061a0c2e4811016b2083400) (.step 38 (.step 31 (.sum 16 14 0x242040444412841a3026103e1c686418243a104c0c2e2408205a5410) (.sum 14 12 0x31a08664171058213083e50e9026507b41a9063410)) (.sum 15 11 0x908081e241a487031a0425104c18688169a086400))) (.sum 15 11 0x31a102e105820948121022441a18303051a085400))) (.sum 14 11 0x241a409a41e31a24188120c2e9022058418b410)) (.sum 14 12 0x503b41a2098c68506204630c0c344189066d043400)) (.sum 14 13 0x341a2098c68506240c30c0c3481410584181066d043400)))) (.sum 12 3 0x846c0c850))))) (.step 45 (.step 40 (.sum 14 5 0xc1c3039850314a05a) (.step 48 (.sum 15 9 0x141c6834306060a0c2e4810914a02d1060) (.step 19 (.sum 18 10 0x31a03060a01681c3004098a41c85068341031038640a) (.step 46 (.sum 12 2 0x85085c) (.step 38 (.sum 16 12 0x241ca41a10260c682c18243a0c2a104c4452a05a205c3410) (.step 30 (.sum 17 13 0xc6810305016820780c34061802098a839241a0a0c0d040c81c240a) (.sum 19 13 0x1641c0185031080c20701c160c07921068621c024680c0980d0d2602d0c410))))))) (.step 40 (.step 48 (.sum 14 10 0x30a241231a24183050c2e90230504181410) (.step 37 (.step 35 (.step 19 (.sum 20 12 0x1dc6839060af05072046044421cc3013026284220a41cad410084026a400) (.step 30 (.sum 19 15 0x29070160b1303c238d070118742508402058281d0c1421109c34ce0a0841832a0804442) (.step 38 (.step 44 (.sum 17 9 0x54684c2c761402884a422160e7504048047c00) (.step 46 (.step 22 (.sum 21 16 0xae14103058ae0780fc68570165c011897094044022e218051088578683e058b802e2e0180b682002442) (.sum 22 17 0x20c2802b058ae03c0771a05702c8501186704a2b9030024022c30c00a42215d0d124058b08171610602c104001442)) (.sum 18 13 0x7c6828172a050141301442290e82c2a14098a422330616412590402402))) (.sum 19 15 0x1d0a1f2101040e2a82c7c0f1f21c06c68350947c13012010a4221f86920169320801442)))) (.sum 21 11 0x390701d8502bc1600a345a102ad008c5704a062010f1088080b406442)) (.step 19 (.step 32 (.sum 14 10 0x41014365048c682128c34c142410d001424) (.step 31 (.step 35 (.sum 20 12 0x1dc6839060af05072046044421cc3013026284220a41cad410084026a400) (.sum 14 15 0xc1c8102420704903e90e0c689062046905143430bb8507041c00)) (.sum 14 14 0x31a3850212a04040fa43830d242030714185051c127043c00))) (.sum 14 8 0x504882631a1418212b0509043400)))) (.step 46 (.sum 12 2 0x85085c) (.step 34 (.step 19 (.step 32 (.sum 16 13 0x1c1c60406436642060442c12dc1a1026246834349c102c006424) (.step 31 (.step 47 (.step 48 (.sum 15 14 0x10206420c82510e06343418682850d0e17640860ad816902f3060) (.step 35 (.sum 15 12 0x4081908221c0c68c08c70c0a1a605a40bcc181a086400) (.step 44 (.sum 15 12 0x4081908221c0c6838307050a1a3058c0b48179a083400) (.step 49 (.sum 14 8 0x5048c18502b0463050c2e4159062) (.sum 16 14 0x20402420241a103e24380c68640a1c3014342058205a40623410c400))))) (.step 35 (.step 36 (.step 48 (.sum 15 11 0x906860c243a18550120617240848a5017102f1060) (.sum 14 8 0x503941a20f943a812205c4178860)) (.step 48 (.sum 15 15 0x81012104412483490e06342c181854812120a1434285d102082b2060) (.sum 15 15 0x8101210241a207c90e0634141840908118a0a0c3028688181a084400))) (.sum 15 14 0x20203412c834c0f921c14689831811a60a2434385c8179a083400))) (.sum 15 14 0xe0e4040c8408110e094c1a407d10e06341c18382850d0e081c00))) (.step 30 (.sum 15 14 0x2210103c8088d04ba0d282638d1506061a0c2e4811016b2083400) (.step 37 (.step 39 (.sum 15 12 0x18d18168e29184e2095811101364205830b0486081c06) (.step 38 (.step 39 (.sum 15 11 0x31a302d3452309c412b0222026c840b060a092410) (.step 50 (.step 44 (.sum 14 9 0x241a4098c68906084c816205a4193410) (.step 39 (.sum 15 10 0x3209141a304c31a0425104c680cc13a02d2064) (.sum 15 10 0x634106440b44161827084c204c906aa0c3404))) (.step 22 (.sum 14 11 0x2412906902631a202c906243a213205c4191410) (.step 44 (.sum 16 14 0x103c3404641a38261c68182c5c18443a104a0c341058405c40649410) (.sum 15 14 0x81e3404504c31a0c163c188874812861a645220b101720323410))))) (.sum 19 15 0x1d0a1f2101040e2a82c7c0f1f21c06c68350947c13012010a4221f86920169320801442))) (.step 38 (.step 31 (.sum 16 14 0x242040444412841a3026103e1c686418243a104c0c2e2408205a5410) (.step 36 (.sum 15 13 0xc3248251068813103e18d0906121d20481094413102e1410) (.step 50 (.sum 14 9 0x2412906902631a2418812084c4191410) (.step 39 (.sum 14 12 0x31a084e81110269080c1cf069c18504a4103019400) (.step 39 (.sum 14 11 0xc68213a044409a4203073c1a7060c12b040c00) (.step 22 (.sum 14 11 0x2412906902631a202c906243a213205c4191410) (.step 44 (.step 42 (.sum 15 13 0xc328834409881f0c68483090e8425104c40a8816102e3410) (.step 39 (.sum 15 12 0x2079104b20d282638d020b1e0c0c34209d01532084400) (.sum 16 11 0x2c685054604e0c425422b41a64188c10640414025400))) (.step 39 (.step 42 (.sum 18 14 0x90c86412790689026100f83c68180b2043a06130c04ea8152005c74191b410) (.sum 15 12 0x2079104b20d282638d020b1e0c0c34209d01532084400)) (.sum 15 9 0x34046834209863444181094c13902c3400))))))))) (.sum 15 11 0x908081e241a487031a0425104c18688169a086400))))) (.sum 12 3 0x84485085c)))))) (.sum 17 9 0x2c1c4e0977068a8d0240252114e158f8001442))
  ⟨⟨⟨⟨⟨v,⟨f6,a5⟩⟩,⟨f1,⟨p,d3⟩⟩⟩,⟨⟨f3,⟨M,q⟩⟩,⟨⟨a1,f8⟩,⟨N,c4⟩⟩⟩⟩,⟨⟨⟨a6,⟨B,b0⟩⟩,⟨L,⟨h,y⟩⟩⟩,⟨⟨a7,⟨I,d0⟩⟩,⟨⟨c1,n⟩,⟨g1,rowX63⟩⟩⟩⟩⟩,⟨⟨⟨⟨j,⟨K,b5⟩⟩,⟨c5,⟨U,b3⟩⟩⟩,⟨⟨D,⟨x,V⟩⟩,⟨⟨d7,d2⟩,⟨e3,e5⟩⟩⟩⟩,⟨⟨⟨plusadv12,⟨plusaug2,plusaug26⟩⟩,⟨⟨plusaug81,plusaug95⟩,⟨plusintA,plusintD⟩⟩⟩,⟨⟨plusred,⟨plustail1,plustail130⟩⟩,⟨⟨plustail131,plustail5⟩,⟨plustail51,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r63tilt (r:Cell .tilt o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .tilt k l s a d o i b yy P R H T v):
 0≤3*k-2*l+4*a+12*d-6*o-6*(a%2)+12*i:=by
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
 refine tree63tilt (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((yr)%4)) (rB:=((xr)%4)) (rC:=((uu)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
 ·clear * - r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r17;omega
 ·clear * - r45;omega
 ·clear * - r38;omega
 ·clear * - r12 r8;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r18 r19 r41 r43 r8;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - ez;omega
 ·clear * - ty;omega
 ·clear * - tz;omega
 ·clear * - tw;omega
 ·clear * - previous;omega
 ·clear * - na nb nc nd ne nf ng;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ex ey nc nd;omega
 ·clear * - ex nc nf;omega
 ·clear * - r26 r32 r0 r11;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r0;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng nh;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - red;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng nh;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng nh;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng nh;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng nh;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng nh;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
end ProofsCompanionTilt63

section ProofsCompanionLg68
set_option linter.all false
set_option Elab.async false
section UnitCompanionQb68
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree68qb {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rB rC:ℤ}
 (b0:0≤ i)
 (b1:0≤ -i+e)
 (y:0≤ H)
 (P:0≤ a)
 (a8:0≤ a-z)
 (e1:0≤ 1-z)
 (b8:0≤ m)
 (b2:0≤ 2*o+4*g-m)
 (d6:0≤ k+2*i-m)
 (Q:0≤ -2*d+o)
 (b9:0≤ 1+2*d-o)
 (u:0≤ -a-2*d+3*o+i)
 (a3:0≤ g)
 (a5:0≤ yy)
 (d7:0≤ -d+o-z+i)
 (A:0≤ k+3*i+T)
 (d8:0≤ 1+4*T+π₀)
 (c2:0≤ a+3*i-π₀∨0≤ 4*i-e+4*m-π₀∨0≤ 2*a+2*d-3*o+2*i+2*m-π₀)
 (r:0≤ -2*l+4*i+3*m)
 (e5:0≤ 2*a+2*i+4*R+m)
 (c9:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g)
 (V:0≤ -k+2*a+4*R-4*H+2*xr)
 (K:0≤ k-2*a-4*R+4*H-2*xr)
 (G:0≤ l+2*a-o+4*R-2*g+2*yr)
 (D:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (h:0≤ -a+o+yy-R+g-zz)
 (w:0≤ -xr+yr∨0≤ yr)
 (M:0≤ -l-o-2*yy-2*R∨0≤ -l-o-2*T-2*g)
 (d2:0≤ 1+yy+v-g)
 (F:0≤ 1+yy+v-g+zz)
 (I:0≤ 1+yy+v-g+xr-yr+zz)
 (b4:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (J:0≤ k-2*s+a+2*d-z+6*i-2*b+4*yy+2*v)
 (d3:0≤ -2-k∨0≤ k)
 (W:0≤ -R+T∨0≤ -2+R-T)
 (old62:0≤ 2*k-2*l-a+2*o+10*i-3*b+4*yy-2*R+2*v)
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug35:0≤ -m∨0≤ k+2*i-m-b)
 (plusde:0≤ -s∨0≤ -l-o+2*s∧0≤ l+o-2*s)
 (plusintD:0≤ -d-1∨0≤ d)
 (plusintD2:0≤ -d∨0≤ d-1)
 (plusintO2:0≤ -o∨0≤ o-1)
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusparK2:0≤ -k∨0≤ k-2):
 0≤5*k-1*l-8*s-1*a+1*d+8*o-4*z+34*i-16*b+12*yy-4*R+7*H+6*v:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 4 (.leaf a) (.branch 5 (.leaf d) (.leaf o)))) (.branch 9 (.branch 7 (.leaf z) (.branch 8 (.leaf i) (.leaf b))) (.branch 10 (.leaf yy) (.branch 11 (.leaf R) (.leaf H))))) (.branch 18 (.branch 15 (.branch 13 (.leaf T) (.branch 14 (.leaf v) (.leaf g))) (.branch 16 (.leaf e) (.branch 17 (.leaf m) (.leaf π₀)))) (.branch 21 (.branch 19 (.leaf xr) (.branch 20 (.leaf yr) (.leaf uu))) (.branch 22 (.leaf zz) (.branch 23 (.leaf rB) (.leaf rC))))))
  (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 1 row68_6 (.branch 2 row68_11 row68_7)) (.branch 4 row68_8 (.branch 5 row68_4 row68_5))) (.branch 9 (.branch 7 row68_17 (.branch 8 row68_13 row68_10)) (.branch 10 row68_2 (.branch 11 row68_3 row68_33)))) (.branch 18 (.branch 15 (.branch 13 row68_26 (.branch 14 row68_0 row68_80)) (.branch 16 row68_1 (.branch 17 row68_20 row68_205))) (.branch 21 (.branch 19 row68_15 (.branch 20 row68_19 row68_114)) (.branch 22 row68_29 (.branch 23 row68_14 row68_24))))) (.branch 36 (.branch 30 (.branch 27 (.branch 25 row68_23 (.branch 26 row68_37 row68_72)) (.branch 28 row68_222 (.branch 29 row68_58 row68_66))) (.branch 33 (.branch 31 row68_74 (.branch 32 row68_60 row68_384)) (.branch 34 row68_189 (.branch 35 row68_387 row68_587)))) (.branch 42 (.branch 39 (.branch 37 row68_163 (.branch 38 row68_12 row68_16)) (.branch 40 row68_31 (.branch 41 row68_430 row68_588))) (.branch 45 (.branch 43 row68_293 (.branch 44 row68_428 row68_567)) (.branch 46 row68_62 (.branch 47 row68_424 (.leaf (.lt (.add (.add (.sub (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.sub (.mulL 5 (.var 0)) (.mulL 1 (.var 1))) (.mulL 8 (.var 2))) (.mulL 1 (.var 3))) (.mulL 1 (.var 4))) (.mulL 8 (.var 5))) (.mulL 4 (.var 6))) (.mulL 34 (.var 7))) (.mulL 16 (.var 8))) (.mulL 12 (.var 9))) (.mulL 4 (.var 10))) (.mulL 7 (.var 11))) (.mulL 6 (.var 13))) (.num 0)))))))))
  (.step 27 (.step 20 (.step 44 (.step 39 (.sum 19 13 0x1e4401406c5106a22000143e138282917828140941cc409c2a1610a0b32404) (.step 41 (.sum 17 18 0x485c443c1220090b0b810140e160a0917830500c1006050709888642446b2267213980a43c16) (.step 45 (.sum 12 2 0xc4c85a) (.step 45 (.sum 15 9 0xc5e80b4614dc27144618803070a053c04) (.step 45 (.step 42 (.sum 14 5 0x1c14312a0542168c16) (.sum 13 5 0xc4a82a61610b4c16)) (.step 45 (.sum 17 11 0x910018246408122f1111a0898f84e302996168182ce404) (.step 45 (.step 33 (.sum 12 2 0x84285a) (.sum 16 13 0x34402036441a1c14145e2042140aa44cc04e1053185844167404)) (.step 45 (.sum 13 4 0x606304289485a) (.sum 19 15 0x2d0e8381b0c4061c83441020160a0445e0e0502d0c836232cc4c8d09c4014d902d00c16))))))))) (.step 43 (.step 41 (.step 39 (.sum 21 13 0x4b440076043f10000387c0e4140f22f05a0a03a8380f4468d0270f01488082c78404) (.sum 17 18 0x485c443c1220090b0b810140e160a0917830500c1006050709888642446b2267213980a43c16)) (.step 39 (.step 46 (.sum 20 17 0xd42e1a43c264400d42c1a4180643e1145e0a8281841c1a432b804e1e05213056270584285c1a41619404) (.sum 15 13 0x1c40206c906b2001c1418bc302a827085330ac417120b3c04)) (.step 40 (.sum 19 18 0x5a171643c238802d0b0b20c0143e138bc100a09e0516432e6899a813974280a8533f0acd21607e1206c04) (.sum 15 16 0x2874510041b141a18bc5028a194c4cb09c6140829885620b0309060b3c04)))) (.step 39 (.step 41 (.sum 21 13 0x4b440076043f10000387c0e4140f22f05a0a03a8380f4468d0270f01488082c78404) (.sum 17 16 0xa1d0a0d90830d41a9e000717908707c10320e050cb009c6053442b0b090182cac04)) (.step 41 (.sum 17 18 0x485c443c1220090b0b810140e160a0917830500c1006050709888642446b2267213980a43c16) (.sum 17 17 0x143a141b190490830d41a0e2f210e0f820640a0a1961133309c6053742b0b090182cac04))))) (.step 41 (.step 39 (.step 42 (.sum 19 16 0xa8800c0d89a030641a06810070380e0643414048bc0c0a00a231304e0c0a558150e20b02404) (.sum 19 16 0x2874431004c1b1541826835150003a2f0a82817838050c822234304e2e0a45a150960b07404)) (.sum 17 16 0x1a1d09100a8101c0e0e060b05048bc30280a050d0c8588d4c4cdc2730148782c2404)) (.step 42 (.sum 16 11 0xc402c061c08bc140c5e1446444c1853f85444163c04) (.step 39 (.step 46 (.sum 17 15 0x90e868806418061f0d17860508c1c12191511b409c40531c2a22170182c9404) (.step 43 (.sum 15 13 0x1c40206c906b2001c1418bc302a827085330ac417120b3c04) (.sum 17 16 0xa1d0a0d90830d41a9e000717908707c10320e050cb009c6053442b0b090182cac04))) (.step 33 (.step 45 (.sum 12 2 0xc4c85a) (.step 45 (.sum 15 9 0xc5e80b4614dc27144618803070a053c04) (.step 45 (.step 44 (.sum 13 5 0xc4a82a61610b4c16) (.sum 18 14 0x11100241239060445e1c0a118422b040c40a21118344a81130c053241603c24)) (.step 45 (.sum 17 11 0x910018246408122f1111a0898f84e302996168182ce404) (.step 45 (.sum 12 2 0x84285a) (.step 45 (.sum 13 4 0x606304289485a) (.sum 21 17 0x3a43a2481b249068a081011c0e0a60605117846050034101d21907d119c68996104e280298a8151740b40b416))))))) (.step 40 (.sum 18 16 0xd0e864400e0d8741a0b178684211028343271132584e121404053061501c24170591c04) (.sum 17 16 0x1a1d19100706c741a162f0810888143432be267213890a040530c2a07090b82d1c04))))))) (.step 41 (.step 39 (.step 20 (.sum 21 13 0x4b440076043f10000387c0e4140f22f05a0a03a8380f4468d0270f01488082c78404) (.step 34 (.step 42 (.sum 22 16 0xb51001e0361c50183c04403902016c0e0050f816c0c7110500f45e03c0a09404e02814a5d0542f90582d404) (.sum 19 16 0x2874431004c1b1304450831150003a2f0a82817838050c822234304e2e0a45a150960b07404)) (.step 42 (.sum 19 17 0x241e08874490181022044080181c03031a20a0145e02050110c80a230d04e100a50c150920b03404) (.sum 18 17 0x641e310e8240618110c408d10001c0e07030345e0c0a0c4320d11a704e601487054090589404)))) (.sum 19 18 0x52171443c148585f0202a070640c1582819178220800c0a0684c510c842234844ccd09cc01483e0b02404)) (.step 34 (.step 42 (.sum 16 11 0xc402c061c08bc140c5e1446444c1853f85444163c04) (.step 20 (.step 39 (.step 46 (.sum 18 16 0x90791440040d82418050f8645e260a044101907044260511b904e0c149385c390584404) (.sum 18 16 0x19078343a37100b836441117418df0004c14151786c0a0d0cb504e1a14c585c3f05a3404)) (.step 33 (.step 45 (.sum 12 2 0xc4c85a) (.step 45 (.sum 15 9 0xc5e80b4614dc27144618803070a053c04) (.step 45 (.step 44 (.sum 13 5 0xc4a82a61610b4c16) (.sum 16 18 0x841e142e243c2440142c40361c12a418145e08286842240a2432244ac44c205378581404)) (.step 45 (.sum 17 11 0x910018246408122f1111a0898f84e302996168182ce404) (.step 45 (.sum 12 2 0x84285a) (.step 45 (.sum 13 4 0x606304289485a) (.sum 17 13 0x24400a0309048c810245e1c140e108888d044c80271814c40a8e05a))))))) (.step 40 (.sum 18 17 0x643a25100503628110441807038445e2c108740a190cae44cfc13878501c14c34241d059c404) (.sum 17 17 0x343a32200e0d8e0887418162f0810888143432be267213890a040530c2a07090b82d1c04)))) (.step 39 (.step 46 (.sum 17 15 0x90e868806418061f0d17860508c1c12191511b409c40531c2a22170182c9404) (.sum 18 16 0x19078343a37100b836441117418df0004c14151786c0a0d0cb504e1a14c585c3f05a3404)) (.step 33 (.step 45 (.sum 12 2 0xc4c85a) (.step 45 (.sum 15 9 0xc5e80b4614dc27144618803070a053c04) (.step 45 (.step 44 (.sum 13 5 0xc4a82a61610b4c16) (.sum 18 14 0x11100241239060445e1c0a118422b040c40a21118344a81130c053241603c24)) (.step 45 (.sum 17 11 0x910018246408122f1111a0898f84e302996168182ce404) (.step 45 (.sum 12 2 0x84285a) (.step 45 (.sum 13 4 0x606304289485a) (.sum 18 16 0x290e81440320d990440906074081f038d40c09178382817040a43279133304e1c14db05a))))))) (.step 40 (.sum 18 17 0x643a25100503628110441807038445e2c108740a190cae44cfc13878501c14c34241d059c404) (.sum 17 17 0x343a32200e0d8e0887418162f0810888143432be267213890a040530c2a07090b82d1c04)))))) (.step 42 (.sum 16 11 0xc402c061c08bc140c5e1446444c1853f85444163c04) (.step 39 (.step 46 (.sum 22 18 0x2850783fc2e1fd0f009c400ff0b0a10441fd060bfc0802d0f85a45e2510287f43231511b2804e3c214c0505455c17178404) (.step 26 (.sum 15 16 0x483c50c121d0c40206c50a8a047c0018bc3071219704e30a6417101a7c04) (.sum 15 12 0x283c30c0e2008367800317860e504e10a6505881a3c04))) (.step 33 (.sum 17 18 0x1283c1c2e1a1e070b0506c4044420c1702048bc984216050d0c8988c444a96262014c40a88404) (.step 26 (.step 17 (.sum 17 19 0x90c0a8740c40141b090a820881418120405178304468420e1007028a864f44cd4270e14c8068f404) (.step 17 (.step 40 (.sum 17 18 0x28bc385330285c139e89850420620110e8287010342219030c0185424240a0d0502858109404) (.sum 17 21 0x2c30221d03100406c2c2a0a0d0b0202804145e0811050e0608414200a05110c96899404e20280e14ca0691404)) (.sum 16 21 0x1c30243a10361c2a141a0c080c5e0822143830421410141c0c200c0a2432844cd04e2053085430349c04))) (.step 40 (.sum 15 16 0x18605100a0d0c5e28706108a0e644cf09c614082988541848305881a3c04) (.step 36 (.sum 12 3 0xc0284884e) (.step 36 (.sum 19 18 0xa20f0d4302488039048a0220c41a1781c21178621c0e40a78091691329027020501c0a613090d01a38404) (.sum 15 16 0x18605100a0d0c5e287050288244c4cb09c614082998541848305881a3c04)))))))))))
  ⟨⟨⟨⟨⟨b0,⟨b1,y⟩⟩,⟨P,⟨a8,e1⟩⟩⟩,⟨⟨b8,⟨b2,d6⟩⟩,⟨Q,⟨b9,u⟩⟩⟩⟩,⟨⟨⟨a3,⟨a5,d7⟩⟩,⟨A,⟨d8,c2⟩⟩⟩,⟨⟨r,⟨e5,c9⟩⟩,⟨V,⟨K,G⟩⟩⟩⟩⟩,⟨⟨⟨⟨D,⟨h,w⟩⟩,⟨M,⟨d2,F⟩⟩⟩,⟨⟨I,⟨b4,J⟩⟩,⟨d3,⟨W,old62⟩⟩⟩⟩,⟨⟨⟨plusaug0,⟨plusaug26,plusaug29⟩⟩,⟨plusaug30,⟨plusaug35,plusde⟩⟩⟩,⟨⟨plusintD,⟨plusintD2,plusintO2⟩⟩,⟨plusone62,⟨plusparK2,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r68qb (r:Cell .qb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .qb k l s a d o i b yy P R H T v):
 0≤5*k-1*l-8*s-1*a+1*d+8*o-4*(a%2)+34*i-16*b+12*yy-4*R+7*H+6*v:=by
 have old62:=row_d r pr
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
 obtain ⟨previous,Ext,old₁,old₂⟩:=pr.2 rfl
 obtain ⟨pa,pc⟩:=old₁ true
 obtain ⟨pb,pd⟩:=old₁ false
 simp only[Tag.route,score,bonus43,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨na,nb,⟨nc,nd⟩⟩:=he
 subst zd
 refine tree68qb (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rB:=((xr)%2)) (rC:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r5;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r17;omega
 ·clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
 ·clear * - r38;omega
 ·clear * - r24;omega
 ·clear * - r18 r23 r44 r7;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r8 tr;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ey;omega
 ·clear * - ez;omega
 ·clear * - ty;omega
 ·clear * - la;omega
 ·clear * - ex ey je op we;omega
 ·clear * - nc;omega
 ·clear * - nd;omega
 ·clear * - previous;omega
 ·clear * - pa;omega
 ·clear * - r32;omega
 ·clear * - ex ey je op we;omega
 ·clear * - old62;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r33 r3 r0 r11;omega
 ·clear * - r47;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r40;omega
 ·clear * - r32;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
end UnitCompanionQb68

section UnitCompanionLg68
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree68lg {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rB rC:ℤ}
 (f:0≤ i-b)
 (b1:0≤ -i+e)
 (y:0≤ H)
 (a8:0≤ a-z)
 (e1:0≤ 1-z)
 (b8:0≤ m)
 (d6:0≤ k+2*i-m)
 (Q:0≤ -2*d+o)
 (a5:0≤ yy)
 (j:0≤ -l+2*s-o)
 (d7:0≤ -d+o-z+i)
 (V:0≤ -k+2*a+4*R-4*H+2*xr)
 (D:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b4:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (a0:0≤ 1-rB)
 (e0:0≤ 1-rC)
 (xv:0≤ v-xr+rB+yr)
 (yv:0≤ v+rC)
 (logscore:0≤ k-l+d+5*i-b+yy+v)
 (old62:0≤ k-l+5*i+yy+v)
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug13:0≤ -1+d∨0≤ -d):
 0≤3*k-2*l-1*s+3*a-1*d+1*o-4*z+15*i-3*b+5*yy+2*v:=by
 by_contra! bad62
 rcases plusaug13 with plusaug13|plusaug13
 ·rcases plusaug0 with plusaug0|plusaug0|plusaug0
  ·linarith only[Q,a5,a8,b1,b4,b8,bad62,d6,d7,e1,f,old62,plusaug0]
  ·linarith only[D,Q,V,a0,a5,a8,b4,bad62,e0,e1,f,j,old62,plusaug0,plusaug13,xv,y,yv]
  ·linarith only[a5,a8,b4,bad62,e0,e1,f,j,logscore,old62,plusaug0,plusaug13,yv]
 ·linarith only[a5,a8,b4,b8,bad62,d6,d7,e1,f,logscore,old62,plusaug13]

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r68lg (r:Cell .lg o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .lg k l s a d o i b yy P R H T v):
 0≤3*k-2*l-1*s+3*a-1*d+1*o-4*(a%2)+15*i-3*b+5*yy+2*v:=by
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
 refine tree68lg (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rB:=((xr)%2)) (rC:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r3;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r17;omega
 ·clear * - r45;omega
 ·clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - previous;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - nb we je ex ey;omega
 ·clear * - nc je na ey;omega
 ·clear * - pa;omega
 ·clear * - old62;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - ;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
end UnitCompanionLg68
end ProofsCompanionLg68

section ProofsCompanionHb64
set_option linter.all false
set_option Elab.async false
section UnitCompanionQa64
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree64qa {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz rA rB rC rD:ℤ}
 (I:0≤ -i+e)
 (g9:0≤ 1-e)
 (c5:0≤ 1-i-H)
 (d6:0≤ a)
 (h2:0≤ a-z)
 (c6:0≤ z)
 (h0:0≤ m)
 (h:0≤ -a-2*d+3*o+i)
 (M:0≤ g)
 (F:0≤ k+3*i+T)
 (S:0≤ 1+4*R-e+π₀)
 (C:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (a9:0≤ -2*l+4*i+3*m)
 (p:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g)
 (g8:0≤ rC)
 (a2:0≤ 1-rC)
 (e5:0≤ -4-k-2*z+2*rC∨0≤ k+2*z-2*rC)
 (score62:0≤ 2*k+d+z+7*i-2*b+2*T)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug32:0≤ 1+4*T+π₀)
 (plusboost62:0≤ b-2∨0≤ -b∨0≤ a-1∨0≤ k+2*i-m-1)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (plusbs:0≤ i-b)
 (plusparA:0≤ -a∨0≤ a-2∨0≤ z-1):
 0≤2*k+1*a+3*z+6*i-4*b+2*T:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 4 (.leaf a) (.branch 5 (.leaf d) (.leaf o)))) (.branch 9 (.branch 7 (.leaf z) (.branch 8 (.leaf i) (.leaf b))) (.branch 11 (.branch 10 (.leaf yy) (.leaf R)) (.branch 12 (.leaf H) (.leaf T))))) (.branch 19 (.branch 16 (.branch 14 (.leaf w) (.branch 15 (.leaf g) (.leaf e))) (.branch 17 (.leaf m) (.branch 18 (.leaf π₀) (.leaf xr)))) (.branch 22 (.branch 20 (.leaf yr) (.branch 21 (.leaf uu) (.leaf zz))) (.branch 24 (.branch 23 (.leaf rA) (.leaf rB)) (.branch 25 (.leaf rC) (.leaf rD))))))
  (.branch 13 (.branch 6 (.branch 3 (.branch 1 row68_11 (.branch 2 row68_25 row68_9)) (.branch 4 row68_8 (.branch 5 row68_4 row68_18))) (.branch 9 (.branch 7 row68_17 (.branch 8 row68_33 row68_26)) (.branch 11 (.branch 10 row68_1 row68_36) (.branch 12 row68_39 row68_15)))) (.branch 20 (.branch 16 (.branch 14 row68_114 (.branch 15 row68_38 row68_160)) (.branch 18 (.branch 17 row68_816 row68_497) (.branch 19 row68_54 row68_12))) (.branch 23 (.branch 21 row68_16 (.branch 22 row68_20 row68_331)) (.branch 25 (.branch 24 row68_102 row68_69) (.branch 26 row68_89 (.leaf (.lt (.add (.sub (.add (.add (.add (.mulL 2 (.var 0)) (.mulL 1 (.var 3))) (.mulL 3 (.var 6))) (.mulL 6 (.var 7))) (.mulL 4 (.var 8))) (.mulL 2 (.var 12))) (.num 0))))))))
  (.step 23 (.sum 12 2 0x82ec28) (.step 22 (.sum 12 2 0x82cc28) (.step 23 (.sum 14 5 0xc3480b94127028c06) (.step 22 (.sum 14 5 0xc3480b14127028c06) (.step 23 (.step 16 (.step 22 (.step 25 (.sum 12 2 0x83282c) (.step 25 (.step 13 (.step 11 (.sum 15 13 0xc34306490c10171020483c406880b14142824f02a2021400) (.sum 15 13 0xc34506490c20171020483c406880b14142824f02a2022400)) (.sum 16 14 0x243430323430482e142824223020641e301a1c186410140ea40ac404)) (.sum 14 5 0xc3460c882c90a1412))) (.sum 13 6 0x1059426410507981940a)) (.step 11 (.sum 17 9 0x4c349218100b848548020820e0805828242c08) (.sum 17 11 0x130d24860802e121520082083820160a090b020480c2400))) (.step 16 (.sum 13 6 0x105d426410507981940a) (.step 18 (.step 11 (.sum 15 9 0x1434886020b861508243040d07040b0c02) (.step 25 (.sum 16 11 0x34341032c430202e1c2a40244020841c1816140a2c02) (.step 25 (.sum 14 9 0x143440c8c3080b8c2af0a0816d028c00) (.sum 15 9 0x1434806430c10170c2a78502058a040c00)))) (.step 18 (.step 11 (.sum 16 9 0x24348430082e142a18243820741c10161408) (.sum 16 11 0x24348430082e142a38243820741c1016140814061400)) (.step 18 (.step 11 (.sum 14 10 0x50d3c3030a8c28409102090708163019402) (.sum 14 9 0x143490c0c2a90a2024205940a5019c02)) (.sum 12 4 0x82e824c0ac00))))))))))
  ⟨⟨⟨⟨I,⟨g9,c5⟩⟩,⟨d6,⟨h2,c6⟩⟩⟩,⟨⟨h0,⟨h,M⟩⟩,⟨⟨F,S⟩,⟨C,a9⟩⟩⟩⟩,⟨⟨⟨p,⟨g8,a2⟩⟩,⟨⟨e5,score62⟩,⟨plusadv12,plusaug26⟩⟩⟩,⟨⟨plusaug29,⟨plusaug32,plusboost62⟩⟩,⟨⟨plusboost63,plusbs⟩,⟨plusparA,bad62⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r64qa (r:Cell .qa o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .qa k l s a d o i b yy P R H T v):
 0≤2*k+1*a+3*(a%2)+6*i-4*b+2*T:=by
 have score62:=row62c r pr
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
 refine tree64qa (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%2)) (rB:=((xr+uu)%2)) (rC:=((xr)%2)) (rD:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r35;omega
 ·clear * - r5;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r38;omega
 ·clear * - r39;omega
 ·clear * - r18 r23 r44 r6 r7 r9;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r8 tr;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ex;omega
 ·clear * - score62;omega
 ·clear * - r26 r32 r0 r11;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r24;omega
 ·clear * - r33 r0 r3 r5 r11;omega
 ·clear * - r33 r0 r3 r5 r11;omega
 ·clear * - r3;omega
 ·clear * - ;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
end UnitCompanionQa64

section UnitCompanionHb64
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree64hb {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA rB rC:ℤ}
 (h:0≤ i-b)
 (q:0≤ -i+e)
 (y:0≤ 1-e)
 (K:0≤ H)
 (p:0≤ a-z)
 (J:0≤ 1-z)
 (a7:0≤ m)
 (c6:0≤ 2*o+4*g-m)
 (a9:0≤ k+2*i-m)
 (d4:0≤ -2*d+o)
 (U:0≤ -a-2*d+3*o+i)
 (V:0≤ g)
 (x:0≤ yy)
 (t:0≤ -l+2*s-o)
 (e2:0≤ -d+o-z+i)
 (d0:0≤ k+3*i+T)
 (M:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (c9:0≤ 2*a+2*i+4*R+m)
 (C:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (n:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (b9:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (S:0≤ -k+2*a+4*R-4*H+2*xr)
 (Q:0≤ k-2*a-4*R+4*H-2*xr)
 (c4:0≤ a-o+2*R-T-2*g+uu)
 (c3:0≤ -a+o-2*R+T+2*g-uu)
 (D:0≤ 2+yy+v-g)
 (d9:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v)
 (F:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v)
 (l6:0≤ rB)
 (h3:0≤ 2-rB)
 (e7:0≤ -k-2*z∨0≤ -4+k+2*z)
 (e5:0≤ -uu-rB∨0≤ -4+uu+rB)
 (h6:0≤ -4-xr+uu∨0≤ xr-uu)
 (g2:0≤ -k+xr∨0≤ -2+k-xr)
 (h0:0≤ -k+2*a∨0≤ -4+k-2*a)
 (score62:0≤ 2*k-l-s+a-2*z+8*i-2*b+2*yy+v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug24:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug81:0≤ -(d)+(1)∨0≤ (d)-(2))
 (plusaug95:0≤ -(a-z)+(0)∨0≤ (a-z)-(2))
 (plusaug96:0≤ -(a-z)+(2)∨0≤ (a-z)-(4))
 (pluscut10:0≤ (0)-(R-1*T+xr+uu)∨0≤ (R-1*T+xr+uu)-(4))
 (pluscut2:0≤ (-4)-(4*g-1*xr+rB)∨0≤ (4*g-1*xr+rB)-(0))
 (plusnnB:0≤ b)
 (plusnnI:0≤ i):
 0≤2*k-1*l-1*s+1*a-3*z+9*i-1*b+2*yy+1*H+1*v:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 4 (.leaf a) (.branch 5 (.leaf d) (.leaf o)))) (.branch 9 (.branch 7 (.leaf z) (.branch 8 (.leaf i) (.leaf b))) (.branch 10 (.leaf yy) (.branch 11 (.leaf R) (.leaf H))))) (.branch 18 (.branch 15 (.branch 13 (.leaf T) (.branch 14 (.leaf v) (.leaf g))) (.branch 16 (.leaf e) (.branch 17 (.leaf m) (.leaf π₀)))) (.branch 21 (.branch 19 (.leaf xr) (.branch 20 (.leaf yr) (.leaf uu))) (.branch 23 (.branch 22 (.leaf zz) (.leaf rA)) (.branch 24 (.leaf rB) (.leaf rC))))))
  (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 1 row68_69 (.branch 2 row68_11 row68_25)) (.branch 4 row68_7 (.branch 5 row68_4 row68_5))) (.branch 9 (.branch 7 row68_17 (.branch 8 row68_13 row68_10)) (.branch 10 row68_2 (.branch 11 row68_33 row68_26)))) (.branch 18 (.branch 15 (.branch 13 row68_0 (.branch 14 row68_35 row68_80)) (.branch 16 row68_1 (.branch 17 row68_108 row68_19))) (.branch 21 (.branch 19 row68_123 (.branch 20 row68_95 row68_81)) (.branch 22 row68_29 (.branch 23 row68_14 row68_22))))) (.branch 36 (.branch 30 (.branch 27 (.branch 25 row68_40 (.branch 26 row68_454 row68_181)) (.branch 28 row68_209 (.branch 29 row68_21 row68_124))) (.branch 33 (.branch 31 row68_117 (.branch 32 row68_455 row68_634)) (.branch 34 row68_398 (.branch 35 row68_347 row68_817)))) (.branch 42 (.branch 39 (.branch 37 row68_54 (.branch 38 row68_163 row68_164)) (.branch 40 row68_99 (.branch 41 row68_112 row68_252))) (.branch 45 (.branch 43 row68_187 (.branch 44 row68_604 row68_810)) (.branch 46 row68_27 (.branch 47 row68_6 (.leaf (.lt (.add (.add (.add (.sub (.add (.sub (.add (.sub (.sub (.mulL 2 (.var 0)) (.mulL 1 (.var 1))) (.mulL 1 (.var 2))) (.mulL 1 (.var 3))) (.mulL 3 (.var 6))) (.mulL 9 (.var 7))) (.mulL 1 (.var 8))) (.mulL 2 (.var 9))) (.mulL 1 (.var 11))) (.mulL 1 (.var 13))) (.num 0)))))))))
  (.step 30 (.sum 13 7 0x5019818c10a2f20f28b5446) (.step 33 (.step 20 (.step 16 (.sum 19 17 0x84320686d4d028701004c2c05820200a09a2f02c2214824050d0a81e090421c80019021722e08418) (.step 43 (.sum 21 17 0xbc368d6050140801f858184142f20b10b1787c85c0a40e0261a009070aa0785d0421f02b1311702e88c1241a) (.step 44 (.step 42 (.sum 14 11 0x140a30b2028917a41c2108c384150858916a446) (.step 39 (.step 40 (.sum 17 11 0x50d848145c06420a191781869504ef82822150488c241a) (.sum 17 15 0xd0dae81420201616170408050b45e0e11310482868504232002014048b8441a)) (.sum 17 14 0x886df40a1e16050507821045e1e11090d0e084840048270c15028b8841a))) (.step 31 (.sum 17 18 0x786d2c0a6203140805858a41030145b178485c241e061a41070407c7042102c11169688c241a) (.step 19 (.sum 15 11 0x30da6051c0638bc5070c1e1400404c3022a2e141a) (.step 19 (.sum 17 18 0xc86de40a2810130b258202028922f110c118444412320e141098800e026202b09170e834e418) (.sum 16 18 0x2436840a440630200c2c6c104028645e24300c222412441c203e10424400243a2026141a))))))) (.step 19 (.sum 15 11 0x30da6051c0638bc5070c1e1400404c3022a2e141a) (.step 19 (.step 16 (.sum 16 14 0x345e845c283c143620260c221020141a241814120c10b40a34062400) (.sum 16 18 0x2436c40a20201c2c5c100828645e24221412441c203c304244004026145c1402241a4418)) (.step 18 (.step 39 (.step 40 (.step 36 (.step 37 (.sum 16 17 0x8240c36cc0a242c845e2422241e183c404220260848084a10505c5a445c6c46141a) (.step 37 (.sum 15 14 0x2a05142c10511178611141c2078810a025105088b49170a014446) (.sum 12 2 0x84a84e))) (.step 36 (.sum 14 10 0xd028c2c9178c2220f1042212245a5172446) (.step 36 (.step 37 (.sum 14 10 0xb028c2c9178c224108848212a45a3172446) (.step 37 (.sum 15 14 0x2a05142c10511178611141c2078810a025105088b49170a014446) (.sum 12 2 0x84a84e))) (.sum 12 8 0xc06c10c5e848c5ac5cc02c46)))) (.sum 15 17 0x1436c81450b0414445e18451079a09204228010098a04205028b85008a23241a)) (.sum 17 18 0x20482436c205110b01051045e1e112107840788042401309020609c645a3a2e05009488c441a)) (.sum 17 16 0x2012050d988144c061a160d0402051145e061a25070c0840c085a2d09009a88c241a))))) (.step 19 (.sum 15 11 0x30da6051c0638bc5070c1e1400404c3022a2e141a) (.step 19 (.sum 19 16 0xc8640b0d9c605264060c85411050320b0ec5e018682a0f060210b4003004d091705a0d1e418) (.step 16 (.step 32 (.sum 15 16 0x286d902aa030c2a482cd178a18341e282420f12001040804c5021a2e241a) (.sum 16 15 0x1436840a140620200c2c2416345e142e141e1412183c240010401408545c)) (.step 18 (.step 40 (.step 37 (.step 36 (.sum 15 12 0x104830db2051c0620407178c1e1400109021288284c5c) (.step 36 (.sum 15 12 0x186d3028e031020482c7178a0e183c28003021024345c) (.step 36 (.sum 16 14 0x8241c36a40a4c06302044164c5e241c34001c084848484a10505c5c) (.sum 12 8 0xc06c10c5e848c5ac5cc02c46)))) (.step 37 (.step 38 (.step 36 (.sum 15 12 0x104830db2051c0620407178c1e1400109021308284c5c) (.step 36 (.sum 15 12 0x186d3028e031020482c7178a0e183c28003021024345c) (.step 36 (.sum 16 14 0x8241c36a40a4c06302044164c5e241c34001c084848484c10505c5c) (.sum 12 8 0xc06c10c5e848c5ac5cc02c46)))) (.step 38 (.sum 17 13 0x20240e1b43028980c3020262f120f068001c08102504130a0a0c45c) (.sum 12 2 0x84a84c))) (.step 38 (.step 36 (.sum 15 12 0x104830db2051c0620407178c1e1400109021308284c5c) (.step 36 (.sum 15 12 0x186d3028e031020482c7178a0e183c28003021024345c) (.step 36 (.sum 16 14 0x8241c36a40a4c06302044164c5e241c34001c084848484c10505c5c) (.sum 12 8 0xc06c10c5e848c5ac5cc02c46)))) (.step 38 (.sum 12 2 0x84a84c) (.sum 15 13 0x824386db02a603302098213178a0e34003810412a026245c))))) (.step 32 (.sum 15 16 0x286d902aa030c2a482cd178a18341e282420f12001040804c5021a2e241a) (.step 34 (.step 41 (.sum 15 14 0x3205140618589059a2f142e283c5048c22104040a0c149a2d3446) (.sum 15 13 0x824386df02a6033020882d304262f241268004140c29345c)) (.sum 15 13 0x824286d1029a032020482cb041a2f141248002111204345c)))) (.step 43 (.sum 15 15 0x609461b640a780c4080615141618207178a170c123078500082b4c5c) (.step 34 (.step 41 (.sum 16 13 0x2024c40a44060c2c2410645e24301042384460522056645a6446) (.step 20 (.sum 15 14 0xc129436b81550190100c2a582040a1a2f1c12208490004294c5c) (.sum 16 15 0x20252436a40a840640200c2a5c100828645e3412104244002052745c1402))) (.step 37 (.step 36 (.sum 15 13 0xc3618147018810241638bc5070a00184438108121025545c) (.step 36 (.sum 15 12 0x186d3028e031020482c7178a0e183c28003021024345c) (.step 36 (.step 20 (.sum 14 13 0x82530dbc0a701902040a1c5e304941c5001848612a45c) (.sum 16 15 0x20252436fc0a840640200c2a0828645e34121042440024085848484abc5c)) (.sum 12 8 0xc06c10c5e848c5ac5cc02c46)))) (.step 37 (.step 20 (.sum 15 14 0x10128c3618147018810402838bc9048a0e140030887023025545c) (.step 36 (.sum 16 15 0x10251c36240a4c06302008284c5e2412141c3400484464084848fc5c3c04) (.step 36 (.sum 15 12 0x186d3028e031020482c7178a0e183c28003021024345c) (.step 36 (.sum 15 15 0x4094a1b540a680c8080e08082868bc9049200084448104121025445c) (.sum 12 8 0xc06c10c5e848c5ac5cc02c46))))) (.step 20 (.sum 15 14 0xc129436b81550190100c2a582040a1a2f104248003020c254c5c) (.step 36 (.sum 16 15 0x10251c36240a4c06302008284c5e2412141c3400484464084848fc5c3c04) (.step 36 (.sum 15 12 0x186d3028e031020482c7178a0e183c28003021024345c) (.step 36 (.sum 16 15 0x20252436b40a840640200c2a4c100828645e1042440024081048304a745c) (.sum 12 8 0xc06c10c5e848c5ac5cc02c46)))))))))))))))
  ⟨⟨⟨⟨⟨h,⟨q,y⟩⟩,⟨K,⟨p,J⟩⟩⟩,⟨⟨a7,⟨c6,a9⟩⟩,⟨d4,⟨U,V⟩⟩⟩⟩,⟨⟨⟨x,⟨t,e2⟩⟩,⟨d0,⟨M,c9⟩⟩⟩,⟨⟨C,⟨n,b9⟩⟩,⟨S,⟨Q,c4⟩⟩⟩⟩⟩,⟨⟨⟨⟨c3,⟨D,d9⟩⟩,⟨F,⟨l6,h3⟩⟩⟩,⟨⟨e7,⟨e5,h6⟩⟩,⟨g2,⟨h0,score62⟩⟩⟩⟩,⟨⟨⟨plusadv12,⟨plusaug0,plusaug2⟩⟩,⟨plusaug24,⟨plusaug81,plusaug95⟩⟩⟩,⟨⟨plusaug96,⟨pluscut10,pluscut2⟩⟩,⟨plusnnB,⟨plusnnI,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r64hb (r:Cell .hb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .hb k l s a d o i b yy P R H T v):
 0≤2*k-1*l-1*s+1*a-3*(a%2)+9*i-1*b+2*yy+1*H+1*v:=by
 have score62:=row62j r pr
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
 refine tree64hb (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%4)) (rB:=((xr)%4)) (rC:=((yr)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r3;omega
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r17;omega
 ·clear * - r45;omega
 ·clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
 ·clear * - r38;omega
 ·clear * - r12 r8;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r20 r8;omega
 ·clear * - r18 r25 r43;omega
 ·clear * - r18 r19 r41 r43 r8;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - eu;omega
 ·clear * - eu;omega
 ·clear * - ex ey je op we;omega
 ·clear * - pa;omega
 ·clear * - pc;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex nc;omega
 ·clear * - na nb nc nd ne nf ng;omega
 ·clear * - ex ey je na nb nc nd ne nf ng op we;omega
 ·clear * - ex ey je op r32 we;omega
 ·clear * - ex ey je op we;omega
 ·clear * - score62;omega
 ·clear * - r26 r32 r0 r11;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - ;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng op we je ex ey;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng op we je ex ey;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng op we je ex ey;omega
 ·clear * - r3;omega
 ·clear * - r0;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
end UnitCompanionHb64
end ProofsCompanionHb64
