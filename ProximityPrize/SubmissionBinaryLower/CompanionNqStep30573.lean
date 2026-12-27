import ProximityPrize.SubmissionBinaryLower.IntSum67
import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option linter.all false
set_option Elab.async false
section ProofsCompanionNqStep30573
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree73NqStep305 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P Pay rem67 mc w:ℤ}
 (q0:0 ≤ i)
 (q1:0 ≤ e-i)
 (q2:0 ≤ 1-e)
 (q3:0 ≤ a-z)
 (q4:0 ≤ z)
 (q7:0 ≤ 2*o+4*g-m)
 (q8:0 ≤ k+2*i-m)
 (q10:0 ≤ 2*mc-m)
 (q13:0 ≤ 1+2*d-o)
 (q14:0 ≤ 2*o+1-a+i)
 (q15:0 ≤ 2*o+y-a+i)
 (q19:0 ≤ k+3*i+T)
 (q20:0 ≤ 1+4*T+π₀)
 (q21:0 ≤ 1-e+4*R+π₀)
 (q22:0 ≤ a+3*i+2*m-π₀ ∨ 0 ≤ 4*i-e+4*m-π₀)
 (q28:0 ≤ o+2*g-m-mc ∨ 0 ≤ o+2*g-m-i-a-2*R)
 (q35:0 ≤ -g ∨ 0 ≤ a+2*d+4*g₁-m-i+e)
 (q37:0 ≤ a+e-i-m ∨ 0 ≤ m-a-e+i-2)
 (q38:0 ≤ H)
 (q40:0 ≤ e-H)
 (q41:2*xr ≤ k+4*H-2*a-4*R ∧ k+4*H-2*a-4*R ≤ 2*xr)
 (q42:uu ≤ o+2*g+T-a-2*R ∧ o+2*g+T-a-2*R ≤ uu)
 (q43:2*yr ≤ o+2*g-l-2*a-4*R ∧ o+2*g-l-2*a-4*R ≤ 2*yr)
 (q44:zz ≤ o+g+yy-a-R ∧ o+g+yy-a-R ≤ zz)
 (q45:0 ≤ -xr ∨ 0 ≤ -yr)
 (q47:0 ≤ xr-yr ∨ 0 ≤ xr)
 (q50:0 ≤ uu-zz ∨ 0 ≤ uu-yr)
 (q51:0 ≤ -e ∨ 0 ≤ g₁-1 ∨ 0 ≤ -o+2*d)
 (q53:0 ≤ yy)
 (q55:0 ≤ 2*i-l ∨ 0 ≤ 2*m-o-2*g+2*i-l)
 (q56:0 ≤ 3*m+4*i-2*l)
 (q58:0 ≤ i-b)
 (q61:0 ≤ P-d)
 (q62:0 ≤ P+d)
 (q63:0 ≤ P-d-2*g ∨ 0 ≤ P-d-2*g₁)
 (q64:0 ≤ P-g+i+R ∨ 0 ≤ 2*P-o+a-y+i+2*R-mc+1)
 (q65:0 ≤ 4-rem67)
 (q67:Pay ≤ R-T-rem67 ∧ R-T-rem67 ≤ Pay)
 (q74:0 ≤ -8-(4*k+4*d+24*i-8*b+4*P+2*R+8*H+6*T+Pay))
 (extra75:0 ≤ (0)-(k) ∨ 0 ≤ (k)-(2)):False:=by
 exact IntSum67.sumFalse
  (.branch 15 (.branch 7 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 5 (.branch 4 (.leaf a) (.leaf d)) (.branch 6 (.leaf o) (.leaf z)))) (.branch 11 (.branch 9 (.branch 8 (.leaf i) (.leaf b)) (.branch 10 (.leaf yy) (.leaf R))) (.branch 13 (.branch 12 (.leaf H) (.leaf T)) (.branch 14 (.leaf v) (.leaf g))))) (.branch 22 (.branch 18 (.branch 16 (.leaf e) (.branch 17 (.leaf m) (.leaf π₀))) (.branch 20 (.branch 19 (.leaf xr) (.leaf yr)) (.branch 21 (.leaf uu) (.leaf zz)))) (.branch 26 (.branch 24 (.branch 23 (.leaf y) (.leaf g₁)) (.branch 25 (.leaf zd) (.leaf P))) (.branch 28 (.branch 27 (.leaf Pay) (.leaf rem67)) (.branch 29 (.leaf mc) (.leaf w))))))
  (.branch 20 (.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.var 7))) (.leaf (.le (.num 0) (.sub (.var 15) (.var 7))))) (.branch 3 (.leaf (.le (.num 0) (.sub (.num 1) (.var 15)))) (.branch 4 (.leaf (.le (.num 0) (.sub (.var 3) (.var 6)))) (.leaf (.le (.num 0) (.var 6)))))) (.branch 7 (.branch 6 (.leaf (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 14))) (.var 16)))) (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16))))) (.branch 8 (.leaf (.le (.num 0) (.sub (.mulL 2 (.var 28)) (.var 16)))) (.branch 9 (.leaf (.le (.num 0) (.sub (.add (.num 1) (.mulL 2 (.var 4))) (.var 5)))) (.leaf (.le (.num 0) (.add (.sub (.add (.mulL 2 (.var 5)) (.num 1)) (.var 3)) (.var 7)))))))) (.branch 15 (.branch 12 (.branch 11 (.leaf (.le (.num 0) (.add (.sub (.add (.mulL 2 (.var 5)) (.var 22)) (.var 3)) (.var 7)))) (.leaf (.le (.num 0) (.add (.add (.var 0) (.mulL 3 (.var 7))) (.var 12))))) (.branch 13 (.leaf (.le (.num 0) (.add (.add (.num 1) (.mulL 4 (.var 12))) (.var 17)))) (.branch 14 (.leaf (.le (.num 0) (.add (.add (.sub (.num 1) (.var 15)) (.mulL 4 (.var 10))) (.var 17)))) (.leaf (.alt (.le (.num 0) (.sub (.add (.add (.var 3) (.mulL 3 (.var 7))) (.mulL 2 (.var 16))) (.var 17))) (.le (.num 0) (.sub (.add (.sub (.mulL 4 (.var 7)) (.var 15)) (.mulL 4 (.var 16))) (.var 17)))))))) (.branch 17 (.branch 16 (.leaf (.alt (.le (.num 0) (.sub (.sub (.add (.var 5) (.mulL 2 (.var 14))) (.var 16)) (.var 28))) (.le (.num 0) (.sub (.sub (.sub (.sub (.add (.var 5) (.mulL 2 (.var 14))) (.var 16)) (.var 7)) (.var 3)) (.mulL 2 (.var 10)))))) (.leaf (.alt (.le (.num 0) (.neg (.var 14))) (.le (.num 0) (.add (.sub (.sub (.add (.add (.var 3) (.mulL 2 (.var 4))) (.mulL 4 (.var 23))) (.var 16)) (.var 7)) (.var 15)))))) (.branch 18 (.leaf (.alt (.le (.num 0) (.sub (.sub (.add (.var 3) (.var 15)) (.var 7)) (.var 16))) (.le (.num 0) (.sub (.add (.sub (.sub (.var 16) (.var 3)) (.var 15)) (.var 7)) (.num 2))))) (.branch 19 (.leaf (.le (.num 0) (.var 11))) (.leaf (.le (.num 0) (.sub (.var 15) (.var 11))))))))) (.branch 30 (.branch 25 (.branch 22 (.branch 21 (.leaf (.both (.le (.mulL 2 (.var 18)) (.sub (.sub (.add (.var 0) (.mulL 4 (.var 11))) (.mulL 2 (.var 3))) (.mulL 4 (.var 10)))) (.le (.sub (.sub (.add (.var 0) (.mulL 4 (.var 11))) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 2 (.var 18))))) (.leaf (.both (.le (.var 20) (.sub (.sub (.add (.add (.var 5) (.mulL 2 (.var 14))) (.var 12)) (.var 3)) (.mulL 2 (.var 10)))) (.le (.sub (.sub (.add (.add (.var 5) (.mulL 2 (.var 14))) (.var 12)) (.var 3)) (.mulL 2 (.var 10))) (.var 20))))) (.branch 23 (.leaf (.both (.le (.mulL 2 (.var 19)) (.sub (.sub (.sub (.add (.var 5) (.mulL 2 (.var 14))) (.var 1)) (.mulL 2 (.var 3))) (.mulL 4 (.var 10)))) (.le (.sub (.sub (.sub (.add (.var 5) (.mulL 2 (.var 14))) (.var 1)) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 2 (.var 19))))) (.branch 24 (.leaf (.both (.le (.var 21) (.sub (.sub (.add (.add (.var 5) (.var 14)) (.var 9)) (.var 3)) (.var 10))) (.le (.sub (.sub (.add (.add (.var 5) (.var 14)) (.var 9)) (.var 3)) (.var 10)) (.var 21)))) (.leaf (.alt (.le (.num 0) (.neg (.var 18))) (.le (.num 0) (.neg (.var 19)))))))) (.branch 27 (.branch 26 (.leaf (.alt (.le (.num 0) (.sub (.var 18) (.var 19))) (.le (.num 0) (.var 18)))) (.leaf (.alt (.le (.num 0) (.sub (.var 20) (.var 21))) (.le (.num 0) (.sub (.var 20) (.var 19)))))) (.branch 28 (.leaf (.alt (.le (.num 0) (.neg (.var 15))) (.alt (.le (.num 0) (.sub (.var 23) (.num 1))) (.le (.num 0) (.add (.neg (.var 5)) (.mulL 2 (.var 4))))))) (.branch 29 (.leaf (.le (.num 0) (.var 9))) (.leaf (.alt (.le (.num 0) (.sub (.mulL 2 (.var 7)) (.var 1))) (.le (.num 0) (.sub (.add (.sub (.sub (.mulL 2 (.var 16)) (.var 5)) (.mulL 2 (.var 14))) (.mulL 2 (.var 7))) (.var 1))))))))) (.branch 35 (.branch 32 (.branch 31 (.leaf (.le (.num 0) (.sub (.add (.mulL 3 (.var 16)) (.mulL 4 (.var 7))) (.mulL 2 (.var 1))))) (.leaf (.le (.num 0) (.sub (.var 7) (.var 8))))) (.branch 33 (.leaf (.le (.num 0) (.sub (.var 25) (.var 4)))) (.branch 34 (.leaf (.le (.num 0) (.add (.var 25) (.var 4)))) (.leaf (.alt (.le (.num 0) (.sub (.sub (.var 25) (.var 4)) (.mulL 2 (.var 14)))) (.le (.num 0) (.sub (.sub (.var 25) (.var 4)) (.mulL 2 (.var 23))))))))) (.branch 37 (.branch 36 (.leaf (.alt (.le (.num 0) (.add (.add (.sub (.var 25) (.var 14)) (.var 7)) (.var 10))) (.le (.num 0) (.add (.sub (.add (.add (.sub (.add (.sub (.mulL 2 (.var 25)) (.var 5)) (.var 3)) (.var 22)) (.var 7)) (.mulL 2 (.var 10))) (.var 28)) (.num 1))))) (.leaf (.le (.num 0) (.sub (.num 4) (.var 27))))) (.branch 38 (.leaf (.both (.le (.var 26) (.sub (.sub (.var 10) (.var 12)) (.var 27))) (.le (.sub (.sub (.var 10) (.var 12)) (.var 27)) (.var 26)))) (.branch 39 (.leaf (.le (.num 0) (.sub (.neg (.num 8)) (.add (.add (.add (.add (.add (.sub (.add (.add (.mulL 4 (.var 0)) (.mulL 4 (.var 4))) (.mulL 24 (.var 7))) (.mulL 8 (.var 8))) (.mulL 4 (.var 25))) (.mulL 2 (.var 10))) (.mulL 8 (.var 11))) (.mulL 6 (.var 12))) (.var 26))))) (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.var 0))) (.le (.num 0) (.sub (.var 0) (.num 2)))))))))))
  (.step 14 (.step 35 (.sum 18 17 0x241261059004611108201cc10f81c18191300c02030680c0011028644831040644b111030424) (.step 39 (.sum 21 18 0x1d824b24160fa2103a072c087c0ac1816226011008088343a414010270e81185889057410162258751003a81d60424) (.sum 18 17 0x1c1239058144206072043e07060444c0813864141100060461112094101112c34400d03a0424))) (.step 24 (.step 35 (.step 15 (.sum 18 16 0x4079041630118444204072043e05060444c0b028140019040444805008444b0303a0424) (.sum 20 17 0x401e024294241630046104420381c8043e03c181044c040300a40a03c00184101044803c021044b88424)) (.step 26 (.step 16 (.sum 17 20 0x41029058185e2442040e030aa887c0c18041a0b130808c441406001104018702c4806010b12c481d4424) (.step 25 (.step 29 (.sum 21 25 0x803a022092e90582085e2844204c0e0410ab0087c09c180801a0c11309808c4c41404e000400c89882010438032140210b46089009c02182258990380806168424) (.sum 21 25 0x403a022091f90582085e184420240e0410aa0087c04c180801a0811306808c34414026000200c86882010438012140110b44089004c021022586903808060f8424)) (.step 17 (.sum 20 18 0x40223e416084420481c8043e04c181044c1c0461c41400c00040321c410024281044800c021044b0e40e78424) (.step 34 (.sum 21 22 0x1208804c123d20b0490bc528840a429092153810f8240681c44c0f82307d0501f8000f822142080490e0280601c44807e0107112c1f81d08424) (.sum 17 16 0x40e03049082c2044821f03060489830461a0a0208888202448122584080381d0424))))) (.step 16 (.sum 17 17 0xc3c420b080802884242a821f09130608c34142208050b44890244b0a200703840690424) (.step 17 (.step 25 (.step 29 (.sum 19 21 0x403a3c82c100c842210181c08855010f80e0c0844c1808c310500e000c4100885a211200e010844b0485019038201a38424) (.step 27 (.sum 17 19 0x3048104484160a21020d84855043e12260c118682844100a16891202074244b0a200703840690424) (.step 27 (.step 34 (.sum 17 16 0x61e21058208814421215410f8489830461a0a11040285a244812258703840690424) (.sum 17 17 0xc120411210582884081c821f030604898203618230d05088202448122584110381d0424)) (.sum 17 16 0x60902089082c1442040e410f81830244c18230d050806c2448122585100381d0424)))) (.sum 20 18 0x4032040223e416084420481c8043e04c181044c1c0461c41400c001c4101044800c021044b024280e40e78424)) (.step 34 (.sum 17 16 0x61e21058208814421215410f8489830461a0a11040285a244812258703840690424) (.sum 17 16 0x40e2105a087c0c181226040801824341418230208888202448122588110381d0424)))))) (.step 29 (.step 26 (.step 35 (.sum 20 22 0x24127841608034020301a4420581c0842af043e05c181e44c0842f1640a05c002f4100142d1e44805c021e44b0103a5e04608438f0424) (.sum 17 24 0xa0931058206810301621020702855843e060c0d130285e4046220a03000b8200c2d1a24030086896083a0e200903828718424)) (.step 35 (.sum 17 18 0x808c64162221020708855043e1226100d0183414001208090b4489014021225880e848190424) (.sum 18 22 0x90490416080c0444202070242a810f8444c080d00c18110500c0021040242d111200c021112c203a1110040460903a0424))) (.step 35 (.step 15 (.sum 18 15 0x101e41058444204072043e05060444c05098641011120c0461112c2c0a0303a1424) (.sum 17 16 0x6012105818101442040e410f81830244c040f0f0404890704612258301838150424)) (.step 26 (.sum 18 24 0x510014124105820340d108081c090aa043e03060444c181186414030007410090bc083a030b4444803008444b090e010300d03a0424) (.step 16 (.sum 17 17 0x1440420b080d0187814421215410f8489830461a0a11040285a2448122588080381d0424) (.step 17 (.step 27 (.sum 17 19 0x3048106c8416101a051084855043e122605100608c3414041111040285a2448081d0912c381d0424) (.step 27 (.step 34 (.sum 17 16 0x61e21058406814421215410f8489830461a0a11040285a2448122584110381d0424) (.sum 17 20 0x60903011082c20340a21090aa087c2036122604110608c3414041111040285a2448081d0912c381d0424)) (.sum 17 19 0x304818088416101a051084855043e122605100608c34140411100d8285a2448081d0912c381d0424))) (.step 34 (.sum 17 16 0x61e21058406814421215410f8489830461a0a11040285a2448122584110381d0424) (.sum 17 19 0x3049082c20341215410f81044244c06020c118682810202208050b44890103a12258703840890424)))))))))
  ⟨⟨⟨⟨⟨q0,q1⟩,⟨q2,⟨q3,q4⟩⟩⟩,⟨⟨q7,q8⟩,⟨q10,⟨q13,q14⟩⟩⟩⟩,⟨⟨⟨q15,q19⟩,⟨q20,⟨q21,q22⟩⟩⟩,⟨⟨q28,q35⟩,⟨q37,⟨q38,q40⟩⟩⟩⟩⟩,⟨⟨⟨⟨q41,q42⟩,⟨q43,⟨q44,q45⟩⟩⟩,⟨⟨q47,q50⟩,⟨q51,⟨q53,q55⟩⟩⟩⟩,⟨⟨⟨q56,q58⟩,⟨q61,⟨q62,q63⟩⟩⟩,⟨⟨q64,q65⟩,⟨q67,⟨q74,extra75⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 20000000 in
theorem r73NqStep305 (r:Cell .nq o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .nq k l s a d o i b yy P R H T v)
 (exc:ℤ) (exc0:0≤exc) (exc1:e=1→i=0→H=0→0<a→1≤exc)
 (Pay:ℤ) (even4:(R-T)%4=0) (rootLoc:R-T-(R-T)%8≤Pay)
 (common67:d+2*min g g₁≤P)
 (hard72:e=1→i=0→∀ j:ℤ,o=2*j→m≤a∨2*m≤h):
 0≤4*k+4*d+24*i-8*b+4*P+2*R+8*H+6*T+Pay:=by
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
 have r36:=r.hh
 have la:=r.large
 obtain ⟨r43,r44,r45,r46⟩:=r.nz rfl
 have nonzero:=pr.1 rfl
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨na,nb,⟨nc,nd,ne,nf,ng⟩⟩:=he
 have hardZ:=fun en iz=>hard72 en iz d
 by_contra! bd73
 refine tree73NqStep305 (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (y:=y) (g₁:=g₁) (zd:=zd) (P:=P) (Pay:=(R-T-(R-T)%8)) (rem67:=((R-T)%8)) (mc:=((m+1)/2)) (w:=w) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r5;omega
 ·clear * - r5;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - ;omega
 ·clear * - r15 r18;omega
 ·clear * - r7 r6 r13;omega
 ·clear * - r7 r6 r13;omega
 ·clear * - r38;omega
 ·clear * - r24;omega
 ·clear * - r39;omega
 ·clear * - r23 r6 r9;omega
 ·clear * - r20 r8;omega
 ·clear * - r42 r19;omega
 ·clear * - r9 r26 r0 r5;omega
 ·clear * - r34;omega
 ·clear * - r36;omega
 ·clear * - ex;omega
 ·clear * - eu;omega
 ·clear * - ey;omega
 ·clear * - ez;omega
 ·clear * - tx ty tz;omega
 ·clear * - tx ty tz;omega
 ·clear * - tu tv tw;omega
 ·clear * - r0 r15 r18 r29 r28;split_ifs at r29 <;> omega
 ·clear * - yr0;omega
 ·clear * - r12 r8;omega
 ·clear * - r10 r8 r12 r9;omega
 ·clear * - r3;omega
 ·clear * - r43;omega
 ·clear * - r44;omega
 ·clear * - common67;omega
 ·clear * - r46 r7 r8;omega
 ·clear * - even4;omega
 ·clear * - ;omega
 ·clear * - bd73 rootLoc even4 na r32 r45;omega
 ·clear * - r32 r30 r18 r45 ex eu na even4;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
end ProofsCompanionNqStep30573

section ProofsCompanionNrBase73
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree73NrBase {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P Pay rem67 mc w:ℤ}
 (q0:0 ≤ i)
 (q1:0 ≤ e-i)
 (q2:0 ≤ 1-e)
 (q3:0 ≤ a-z)
 (q5:0 ≤ 1-z)
 (q6:0 ≤ m)
 (q7:0 ≤ 2*o+4*g-m)
 (q8:0 ≤ k+2*i-m)
 (q9:0 ≤ k+2*i-2*mc)
 (q10:0 ≤ 2*mc-m)
 (q12:0 ≤ o-2*d)
 (q13:0 ≤ 1+2*d-o)
 (q14:0 ≤ 2*o+1-a+i)
 (q16:0 ≤ π₀-4*m-4*i+e)
 (q17:0 ≤ g)
 (q18:0 ≤ s)
 (q19:0 ≤ k+3*i+T)
 (q20:0 ≤ 1+4*T+π₀)
 (q21:0 ≤ 1-e+4*R+π₀)
 (q22:0 ≤ a+3*i+2*m-π₀ ∨ 0 ≤ 4*i-e+4*m-π₀)
 (q25:0 ≤ 1-y)
 (q26:0 ≤ a+2*R+i-mc ∨ 0 ≤ a+2*R+i-o-2*g+m)
 (q27:0 ≤ 2*a+2*i+4*R+m)
 (q28:0 ≤ o+2*g-m-mc ∨ 0 ≤ o+2*g-m-i-a-2*R)
 (q29:0 ≤ -s ∨ 0 ≤ π₀+1-4*s)
 (q30:0 ≤ -s ∨ 0 ≤ π₀-4*zd-4*s ∨ 0 ≤ -o+2*d-4*T-4*s)
 (q31:0 ≤ -s ∨ 0 ≤ -zd-R-s ∨ 0 ≤ -g₁-T-s)
 (q32:0 ≤ zd)
 (q34:0 ≤ d+2*g₁-o-g+a+R ∨ 0 ≤ 2*d+4*g₁-o+a+2*R-mc-e+i+1)
 (q36:0 ≤ 1-e+i+o-2*d-1 ∨ 0 ≤ a-m ∨ 0 ≤ 2*o+y-a-2*m)
 (q37:0 ≤ a+e-i-m ∨ 0 ≤ m-a-e+i-2)
 (q38:0 ≤ H)
 (q39:0 ≤ 1-H-i)
 (q40:0 ≤ e-H)
 (q41:2*xr ≤ k+4*H-2*a-4*R ∧ k+4*H-2*a-4*R ≤ 2*xr)
 (q42:uu ≤ o+2*g+T-a-2*R ∧ o+2*g+T-a-2*R ≤ uu)
 (q43:2*yr ≤ o+2*g-l-2*a-4*R ∧ o+2*g-l-2*a-4*R ≤ 2*yr)
 (q44:zz ≤ o+g+yy-a-R ∧ o+g+yy-a-R ≤ zz)
 (q45:0 ≤ -xr ∨ 0 ≤ -yr)
 (q46:0 ≤ yr-xr ∨ 0 ≤ yr)
 (q50:0 ≤ uu-zz ∨ 0 ≤ uu-yr)
 (q52:0 ≤ -e ∨ 0 ≤ g-1 ∨ 0 ≤ -y)
 (q53:0 ≤ yy)
 (q55:0 ≤ 2*i-l ∨ 0 ≤ 2*m-o-2*g+2*i-l)
 (q56:0 ≤ 3*m+4*i-2*l)
 (q65:0 ≤ 2-rem67)
 (q67:Pay ≤ R-T-rem67 ∧ R-T-rem67 ≤ Pay)
 (q71:0 ≤ -2-(3*k-2*s+a-z+10*i+2*T+Pay))
 (extra72:0 ≤ (-4)-(Pay) ∨ 0 ≤ (Pay)-(0))
 (extra73:0 ≤ (0)-(g₁) ∨ 0 ≤ (g₁)-(1))
 (extra74:0 ≤ (0)-(xr+uu) ∨ 0 ≤ (xr+uu)-(2))
 (extra75:0 ≤ (-1)-(R) ∨ 0 ≤ (R)-(0))
 (extra77:0 ≤ (-4)-(k+2*(o-2*d)+2*T) ∨ 0 ≤ (k+2*(o-2*d)+2*T)-(0))
 (extra78:0 ≤ (-1)-(k-m) ∨ 0 ≤ (k-m)-(0)):False:=by
 exact IntSum67.sumFalse
  (.branch 15 (.branch 7 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 5 (.branch 4 (.leaf a) (.leaf d)) (.branch 6 (.leaf o) (.leaf z)))) (.branch 11 (.branch 9 (.branch 8 (.leaf i) (.leaf b)) (.branch 10 (.leaf yy) (.leaf R))) (.branch 13 (.branch 12 (.leaf H) (.leaf T)) (.branch 14 (.leaf v) (.leaf g))))) (.branch 22 (.branch 18 (.branch 16 (.leaf e) (.branch 17 (.leaf m) (.leaf π₀))) (.branch 20 (.branch 19 (.leaf xr) (.leaf yr)) (.branch 21 (.leaf uu) (.leaf zz)))) (.branch 26 (.branch 24 (.branch 23 (.leaf y) (.leaf g₁)) (.branch 25 (.leaf zd) (.leaf P))) (.branch 28 (.branch 27 (.leaf Pay) (.leaf rem67)) (.branch 29 (.leaf mc) (.leaf w))))))
  (.branch 27 (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 7))) (.branch 2 (.leaf (.le (.num 0) (.sub (.var 15) (.var 7)))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 15)))))) (.branch 4 (.leaf (.le (.num 0) (.sub (.var 3) (.var 6)))) (.branch 5 (.leaf (.le (.num 0) (.sub (.num 1) (.var 6)))) (.leaf (.le (.num 0) (.var 16)))))) (.branch 9 (.branch 7 (.leaf (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 14))) (.var 16)))) (.branch 8 (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)))) (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.mulL 2 (.var 28))))))) (.branch 11 (.branch 10 (.leaf (.le (.num 0) (.sub (.mulL 2 (.var 28)) (.var 16)))) (.leaf (.le (.num 0) (.sub (.var 5) (.mulL 2 (.var 4)))))) (.branch 12 (.leaf (.le (.num 0) (.sub (.add (.num 1) (.mulL 2 (.var 4))) (.var 5)))) (.leaf (.le (.num 0) (.add (.sub (.add (.mulL 2 (.var 5)) (.num 1)) (.var 3)) (.var 7)))))))) (.branch 20 (.branch 16 (.branch 14 (.leaf (.le (.num 0) (.add (.sub (.sub (.var 17) (.mulL 4 (.var 16))) (.mulL 4 (.var 7))) (.var 15)))) (.branch 15 (.leaf (.le (.num 0) (.var 14))) (.leaf (.le (.num 0) (.var 2))))) (.branch 18 (.branch 17 (.leaf (.le (.num 0) (.add (.add (.var 0) (.mulL 3 (.var 7))) (.var 12)))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.mulL 4 (.var 12))) (.var 17))))) (.branch 19 (.leaf (.le (.num 0) (.add (.add (.sub (.num 1) (.var 15)) (.mulL 4 (.var 10))) (.var 17)))) (.leaf (.alt (.le (.num 0) (.sub (.add (.add (.var 3) (.mulL 3 (.var 7))) (.mulL 2 (.var 16))) (.var 17))) (.le (.num 0) (.sub (.add (.sub (.mulL 4 (.var 7)) (.var 15)) (.mulL 4 (.var 16))) (.var 17)))))))) (.branch 23 (.branch 21 (.leaf (.le (.num 0) (.sub (.num 1) (.var 22)))) (.branch 22 (.leaf (.alt (.le (.num 0) (.sub (.add (.add (.var 3) (.mulL 2 (.var 10))) (.var 7)) (.var 28))) (.le (.num 0) (.add (.sub (.sub (.add (.add (.var 3) (.mulL 2 (.var 10))) (.var 7)) (.var 5)) (.mulL 2 (.var 14))) (.var 16))))) (.leaf (.le (.num 0) (.add (.add (.add (.mulL 2 (.var 3)) (.mulL 2 (.var 7))) (.mulL 4 (.var 10))) (.var 16)))))) (.branch 25 (.branch 24 (.leaf (.alt (.le (.num 0) (.sub (.sub (.add (.var 5) (.mulL 2 (.var 14))) (.var 16)) (.var 28))) (.le (.num 0) (.sub (.sub (.sub (.sub (.add (.var 5) (.mulL 2 (.var 14))) (.var 16)) (.var 7)) (.var 3)) (.mulL 2 (.var 10)))))) (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.le (.num 0) (.sub (.add (.var 17) (.num 1)) (.mulL 4 (.var 2))))))) (.branch 26 (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.alt (.le (.num 0) (.sub (.sub (.var 17) (.mulL 4 (.var 24))) (.mulL 4 (.var 2)))) (.le (.num 0) (.sub (.sub (.add (.neg (.var 5)) (.mulL 2 (.var 4))) (.mulL 4 (.var 12))) (.mulL 4 (.var 2))))))) (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.alt (.le (.num 0) (.sub (.sub (.neg (.var 24)) (.var 10)) (.var 2))) (.le (.num 0) (.sub (.sub (.neg (.var 23)) (.var 12)) (.var 2))))))))))) (.branch 40 (.branch 33 (.branch 30 (.branch 28 (.leaf (.le (.num 0) (.var 24))) (.branch 29 (.leaf (.alt (.le (.num 0) (.add (.add (.sub (.sub (.add (.var 4) (.mulL 2 (.var 23))) (.var 5)) (.var 14)) (.var 3)) (.var 10))) (.le (.num 0) (.add (.add (.sub (.sub (.add (.add (.sub (.add (.mulL 2 (.var 4)) (.mulL 4 (.var 23))) (.var 5)) (.var 3)) (.mulL 2 (.var 10))) (.var 28)) (.var 15)) (.var 7)) (.num 1))))) (.leaf (.alt (.le (.num 0) (.sub (.sub (.add (.add (.sub (.num 1) (.var 15)) (.var 7)) (.var 5)) (.mulL 2 (.var 4))) (.num 1))) (.alt (.le (.num 0) (.sub (.var 3) (.var 16))) (.le (.num 0) (.sub (.sub (.add (.mulL 2 (.var 5)) (.var 22)) (.var 3)) (.mulL 2 (.var 16))))))))) (.branch 31 (.leaf (.alt (.le (.num 0) (.sub (.sub (.add (.var 3) (.var 15)) (.var 7)) (.var 16))) (.le (.num 0) (.sub (.add (.sub (.sub (.var 16) (.var 3)) (.var 15)) (.var 7)) (.num 2))))) (.branch 32 (.leaf (.le (.num 0) (.var 11))) (.leaf (.le (.num 0) (.sub (.sub (.num 1) (.var 11)) (.var 7))))))) (.branch 36 (.branch 34 (.leaf (.le (.num 0) (.sub (.var 15) (.var 11)))) (.branch 35 (.leaf (.both (.le (.mulL 2 (.var 18)) (.sub (.sub (.add (.var 0) (.mulL 4 (.var 11))) (.mulL 2 (.var 3))) (.mulL 4 (.var 10)))) (.le (.sub (.sub (.add (.var 0) (.mulL 4 (.var 11))) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 2 (.var 18))))) (.leaf (.both (.le (.var 20) (.sub (.sub (.add (.add (.var 5) (.mulL 2 (.var 14))) (.var 12)) (.var 3)) (.mulL 2 (.var 10)))) (.le (.sub (.sub (.add (.add (.var 5) (.mulL 2 (.var 14))) (.var 12)) (.var 3)) (.mulL 2 (.var 10))) (.var 20)))))) (.branch 38 (.branch 37 (.leaf (.both (.le (.mulL 2 (.var 19)) (.sub (.sub (.sub (.add (.var 5) (.mulL 2 (.var 14))) (.var 1)) (.mulL 2 (.var 3))) (.mulL 4 (.var 10)))) (.le (.sub (.sub (.sub (.add (.var 5) (.mulL 2 (.var 14))) (.var 1)) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 2 (.var 19))))) (.leaf (.both (.le (.var 21) (.sub (.sub (.add (.add (.var 5) (.var 14)) (.var 9)) (.var 3)) (.var 10))) (.le (.sub (.sub (.add (.add (.var 5) (.var 14)) (.var 9)) (.var 3)) (.var 10)) (.var 21))))) (.branch 39 (.leaf (.alt (.le (.num 0) (.neg (.var 18))) (.le (.num 0) (.neg (.var 19))))) (.leaf (.alt (.le (.num 0) (.sub (.var 19) (.var 18))) (.le (.num 0) (.var 19)))))))) (.branch 47 (.branch 43 (.branch 41 (.leaf (.alt (.le (.num 0) (.sub (.var 20) (.var 21))) (.le (.num 0) (.sub (.var 20) (.var 19))))) (.branch 42 (.leaf (.alt (.le (.num 0) (.neg (.var 15))) (.alt (.le (.num 0) (.sub (.var 14) (.num 1))) (.le (.num 0) (.neg (.var 22)))))) (.leaf (.le (.num 0) (.var 9))))) (.branch 45 (.branch 44 (.leaf (.alt (.le (.num 0) (.sub (.mulL 2 (.var 7)) (.var 1))) (.le (.num 0) (.sub (.add (.sub (.sub (.mulL 2 (.var 16)) (.var 5)) (.mulL 2 (.var 14))) (.mulL 2 (.var 7))) (.var 1))))) (.leaf (.le (.num 0) (.sub (.add (.mulL 3 (.var 16)) (.mulL 4 (.var 7))) (.mulL 2 (.var 1)))))) (.branch 46 (.leaf (.le (.num 0) (.sub (.num 2) (.var 27)))) (.leaf (.both (.le (.var 26) (.sub (.sub (.var 10) (.var 12)) (.var 27))) (.le (.sub (.sub (.var 10) (.var 12)) (.var 27)) (.var 26))))))) (.branch 50 (.branch 48 (.leaf (.le (.num 0) (.sub (.neg (.num 2)) (.add (.add (.add (.sub (.add (.sub (.mulL 3 (.var 0)) (.mulL 2 (.var 2))) (.var 3)) (.var 6)) (.mulL 10 (.var 7))) (.mulL 2 (.var 12))) (.var 26))))) (.branch 49 (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 4)) (.var 26))) (.le (.num 0) (.sub (.var 26) (.num 0))))) (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.var 23))) (.le (.num 0) (.sub (.var 23) (.num 1))))))) (.branch 52 (.branch 51 (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.add (.var 18) (.var 20)))) (.le (.num 0) (.sub (.add (.var 18) (.var 20)) (.num 2))))) (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 1)) (.var 10))) (.le (.num 0) (.sub (.var 10) (.num 0)))))) (.branch 53 (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 4)) (.add (.add (.var 0) (.mulL 2 (.sub (.var 5) (.mulL 2 (.var 4))))) (.mulL 2 (.var 12))))) (.le (.num 0) (.sub (.add (.add (.var 0) (.mulL 2 (.sub (.var 5) (.mulL 2 (.var 4))))) (.mulL 2 (.var 12))) (.num 0))))) (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 1)) (.sub (.var 0) (.var 16)))) (.le (.num 0) (.sub (.sub (.var 0) (.var 16)) (.num 0)))))))))))
  (.step 24 (.step 48 (.sum 14 10 0x5022030916945e418245dd000c2cd03ac0a) (.sum 13 8 0xa00301a060c5e607302a840860)) (.step 25 (.step 48 (.sum 14 10 0x5022032916945e418245dd000c2cd03ac0a) (.sum 13 8 0xa00301a064c5e607302a840860)) (.step 25 (.step 48 (.step 19 (.sum 14 13 0xc0220c8c249169026517b40e418245d7002436502140a) (.sum 16 14 0x240818320c24645a2026345e940e3060645d4c00142c643614062c02)) (.step 19 (.sum 14 10 0x3000c0620ca436517940e41824202098c08) (.step 40 (.step 30 (.sum 14 11 0xc0420ca436517940e20994084181400908103c) (.step 21 (.sum 15 15 0x3020e031032886c916922f440e1824409841e245d205490012101c02) (.sum 14 16 0x3020c0620ca44b90da050517902ad03882691190605000c189150c02))) (.step 28 (.step 26 (.sum 15 11 0x80d12030832486c9179207082640c0b0022100c02) (.step 26 (.sum 15 13 0x142c280c20cb21b403468bcd038413240860c0b0032100c02) (.step 23 (.sum 17 18 0x88b434060c19080b8c86c745e1a0705048304c4038222e8c180b800241422044908100681c02) (.step 30 (.sum 15 13 0xc04184491792040826205c80e103024002829908201a103c) (.step 49 (.sum 14 7 0x206220f082e40e0c003050c02) (.sum 16 13 0x14141406445a445e340820380c0c445d34000c2cc42080344062)))))) (.step 26 (.sum 15 11 0x80d12030832486c9179207082640c0b0022100c02) (.step 26 (.sum 15 13 0x142c280c20cb21b403468bcd038413240860c0b0032100c02) (.step 50 (.step 23 (.step 30 (.sum 18 21 0xc5815018903208192443649179b40e03048902621174845a28180d400240f01445110f9c420040b8144908140d408) (.sum 16 19 0x14083406203210648436445e7c0e0c122026445d103c14474400445a0c45243e5420102e3402)) (.step 30 (.sum 17 20 0x62c0f018d0642064d21b3517a881c6826322e99168e0c09c00341e05114887d442008170512440a09c08) (.sum 15 18 0x6041c062064419221b245e781c409922e883c288e900122d0c45487cd0808171c02))) (.step 21 (.step 30 (.sum 16 15 0x3c081c062832a436545e740e0c122826245d30603c00283c102a8420245a) (.sum 15 16 0x18107018819083c886c917a2070c12204c710922e9c3e180040a9210245a)) (.step 30 (.sum 14 11 0xc0420c940e90d945e2099060500103c9081408) (.step 29 (.step 51 (.step 49 (.sum 18 20 0x809854083c19ba0621c0a8545e23048545a280d1103839108503c1517474462f0383c44090891414290087064) (.sum 16 15 0x24422406445a2408445e0c12803410381400103a445d243e0c2c4062c420)) (.sum 15 17 0xc0e480c9169033245e182500d081c244220749174a23140018895080832102a)) (.step 29 (.sum 12 3 0xc0283a83c) (.step 41 (.step 51 (.sum 15 21 0x1408280c9168607142848bc304a01a10384884414922e944688388198a0a0c44a840419081d302a) (.sum 15 18 0x1033240648b4303922f0c12806840e1221105248ba5119200141418895080832102a)) (.step 41 (.sum 17 21 0x2c083e0329168381c1c28522f0b04a806850383221040f148ba3446302911000a8281c44da100c1903074602a) (.sum 17 21 0x2c083e0329168381c1852522f0b04a806850383221040f148ba3446320e11000a8281c44da100c1903074602a)))))))))))))) (.step 48 (.sum 16 13 0x2400241e4060445e241228324408845d242ca420845a2c142410) (.step 19 (.sum 15 12 0x1808501860a245e106450008131408c840818060d0830) (.step 40 (.step 30 (.step 29 (.sum 15 11 0x301081d245e20649020a000826407990810300c22) (.step 29 (.sum 15 11 0x60e860a245e106490206000826107990810300830) (.step 21 (.step 52 (.sum 19 15 0x21168760212c14308bc09048341918408108ba181a02c131403c9c84040180201505830) (.sum 17 12 0x26020901840d0845e201919021c8001826301e5908100c01c22)) (.sum 15 15 0x40a8e03244b2828814122f103248a83020a002446107590810300c28)))) (.step 21 (.sum 15 13 0xc08380c20f0a0a245e182440c8601102a48ba500122d6420) (.sum 15 16 0x6820501a225903c18290140a2f202a682420ca22a1402280050622231060))) (.step 28 (.step 26 (.sum 15 8 0x4068901860a245e106490032102060) (.step 26 (.sum 16 13 0x1410140640340c144436345e141208322408240084203060142c) (.step 39 (.sum 17 17 0x445a1a03200d07828745e0c19110208070445d0a2291000488c443eb2100c180409c2050) (.step 49 (.sum 13 12 0x83140d1828c5e60440e1800c4642770810c0850) (.sum 16 13 0x1414140680340c2c3408445e40620c0c445d3400445a2038c420))))) (.step 43 (.step 30 (.step 50 (.sum 18 17 0x14451d018206417050b45e160c8440821174440009118845a110fa24200c1802056091244050) (.step 38 (.step 52 (.sum 18 16 0x111687c042705014450a098c45e0e0c8204c31020445d0c1a0a03ca10808060110f82830) (.sum 17 12 0x26020901840d01826422f100c8c810e400301e5908100c01c22)) (.sum 15 14 0x2220140618285178419404c8800911903214444840418102b2449))) (.step 21 (.sum 15 13 0xc08380c505122f0c12206420f122e940048b4300b210102a) (.sum 14 17 0x14105018c14517941220c883c5174c00511945a300a4202158c49414082a))) (.step 26 (.sum 15 8 0x4068901860a245e106490032102060) (.step 26 (.sum 16 13 0x1410140640340c14142c345e1412083224082400443684203060) (.step 23 (.step 52 (.step 30 (.sum 18 18 0x200d08404310505856311781412100c8203831020445d0c1a0a03c2d118445a9d080806017124b050) (.step 21 (.sum 17 17 0x34082a031905010ac845e1209100c820781402422e841a0288c845aca10100a818921050) (.sum 17 18 0x68105406320a0215908bc24122019040f02804845d08340511908b594202015100b818921050))) (.sum 15 8 0x382c5018834145e106510012101060)) (.step 50 (.step 52 (.sum 17 17 0x44082a0310190d82820564a2f120c908ba2445083421169087de4200830100b848924050) (.sum 17 17 0x34083a030c19050d01856522f140c8c8ba1c456a0019168c87dd42020300c0b838923050)) (.step 21 (.step 52 (.sum 17 16 0x220415018d82810564a2f090489064402a422e841a0488c845ae2100418028922050) (.sum 18 16 0x19020e406141a01856511783412280c8602a31175a4000d118c45add0808060071243050)) (.step 52 (.step 30 (.sum 20 21 0xe03c1840678034304140a8563c45e0f412244080802a1e038104422c45d090681d4462c45a04444b942010060080640ac4915050) (.step 53 (.sum 15 14 0x6041c0680685050835245e382420f0e01103848ba504122d6420) (.step 49 (.sum 16 21 0xb4202406803464140856445e2412106a806224084038445d144410683446445a4442202a20640c491050) (.sum 18 17 0x8262101a0034290508408411783412180e06c42050b1045d1b0f8206820189045ac90800c22)))) (.sum 18 19 0x14023d01ac034161a00c0c591785c121d020602a2c0e0a44239175e40015118e45a0b113a420201805064)))))))))))))))
  ⟨⟨⟨⟨⟨q0,⟨q1,q2⟩⟩,⟨q3,⟨q5,q6⟩⟩⟩,⟨⟨q7,⟨q8,q9⟩⟩,⟨⟨q10,q12⟩,⟨q13,q14⟩⟩⟩⟩,⟨⟨⟨q16,⟨q17,q18⟩⟩,⟨⟨q19,q20⟩,⟨q21,q22⟩⟩⟩,⟨⟨q25,⟨q26,q27⟩⟩,⟨⟨q28,q29⟩,⟨q30,q31⟩⟩⟩⟩⟩,⟨⟨⟨⟨q32,⟨q34,q36⟩⟩,⟨q37,⟨q38,q39⟩⟩⟩,⟨⟨q40,⟨q41,q42⟩⟩,⟨⟨q43,q44⟩,⟨q45,q46⟩⟩⟩⟩,⟨⟨⟨q50,⟨q52,q53⟩⟩,⟨⟨q55,q56⟩,⟨q65,q67⟩⟩⟩,⟨⟨q71,⟨extra72,extra73⟩⟩,⟨⟨extra74,extra75⟩,⟨extra77,extra78⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 20000000 in
theorem r73NrBase (r:Cell .nr o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .nr k l s a d o i b yy P R H T v)
 (Pay:ℤ) (rootLoc:R-T-(R-T)%4≤Pay)
 (common67:d+2*min g g₁≤P)
 (hard72:e=1→i=0→∀ j:ℤ,o=2*j→m≤a∨2*m≤h):
 0≤3*k-2*s+a-(a%2)+10*i+2*T+Pay:=by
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
 have r36:=r.hh
 have la:=r.large
 obtain ⟨r43,r44,r45,r46⟩:=r.nz rfl
 have nonzero:=pr.1 rfl
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have ext₀:=spec.quo rfl
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨na,nb,⟨nc,nd⟩⟩:=he
 have hardZ:=fun en iz=>hard72 en iz d
 by_contra! bd73
 refine tree73NrBase (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (y:=y) (g₁:=g₁) (zd:=zd) (P:=P) (Pay:=(R-T-(R-T)%4)) (rem67:=((R-T)%4)) (mc:=((m+1)/2)) (w:=w) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r5;omega
 ·clear * - r5;omega
 ·clear * - r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r11;omega
 ·clear * - ;omega
 ·clear * - r15 r18;omega
 ·clear * - r15 r18;omega
 ·clear * - r7 r6 r13;omega
 ·clear * - r23;omega
 ·clear * - r27;omega
 ·clear * - r31;omega
 ·clear * - r38;omega
 ·clear * - r24;omega
 ·clear * - r39;omega
 ·clear * - r23 r6 r9;omega
 ·clear * - r13;omega
 ·clear * - r21 r8;omega
 ·clear * - r21 r8 r10 r9;omega
 ·clear * - r20 r8;omega
 ·clear * - r25 r24 r15 r17;omega
 ·clear * - r25 r18;omega
 ·clear * - r25;omega
 ·clear * - r17;omega
 ·clear * - r41 r8 r19;omega
 ·clear * - r0 r15 r18 r7 hardZ;omega
 ·clear * - r9 r26 r0 r5;omega
 ·clear * - r34;omega
 ·clear * - r35;omega
 ·clear * - r36;omega
 ·clear * - ex;omega
 ·clear * - eu;omega
 ·clear * - ey;omega
 ·clear * - ez;omega
 ·clear * - tx ty tz;omega
 ·clear * - tx ty tz;omega
 ·clear * - tu tv tw;omega
 ·clear * - r0 r13 r29 r27;split_ifs at r29 <;> omega
 ·clear * - yr0;omega
 ·clear * - r12 r8;omega
 ·clear * - r10 r8 r12 r9;omega
 ·clear * - rootLoc na;omega
 ·clear * - ;omega
 ·clear * - bd73 rootLoc r32 na;omega
 ·clear * - r32 r30 r18 r45 ex eu na nb;omega
 ·clear * - r32 r30 r18 r45 ex eu na nb;omega
 ·clear * - r32 r30 r18 r45 ex eu na nb;omega
 ·clear * - r32 r30 r18 r45 ex eu na nb;omega
 ·clear * - r32 r30 r18 r45 ex eu na nb;omega
 ·clear * - r32 r30 r18 r45 ex eu na nb;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
end ProofsCompanionNrBase73
