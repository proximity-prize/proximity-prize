import ProximityPrize.SubmissionBinaryLower.IntSum67
import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option Elab.async false

open ProximityPrize.SubmissionBinaryLower.IntSum67.Short73

set_option linter.all false
private noncomputable abbrev ds730 : Lean.RArray ProximityPrize.SubmissionBinaryLower.IntSum67.Formula := (lR (oF (gF (sE (sE (aE xV3 xV15) xV7) xV16)) (gF (sE (aE (sE (sE xV16 xV3) xV15) xV7) (kE 2)))))
private noncomputable abbrev ds731 : Lean.RArray ProximityPrize.SubmissionBinaryLower.IntSum67.Formula := (lR (oF (gF (sE (cE 2 7) xV1)) (gF (sE (aE (sE (sE (cE 2 16) xV5) (cE 2 14)) (cE 2 7)) xV1))))
private noncomputable abbrev ds732 : Lean.RArray ProximityPrize.SubmissionBinaryLower.IntSum67.Formula := (lR (pF (.le xV21 (sE (sE (aE (aE xV5 xV14) xV9) xV3) xV10)) (.le (sE (sE (aE (aE xV5 xV14) xV9) xV3) xV10) xV21)))
private noncomputable abbrev ds733 : Lean.RArray ProximityPrize.SubmissionBinaryLower.IntSum67.Formula := (lR (oF (gF (sE (aE (aE xV3 (cE 3 7)) (cE 2 16)) xV17)) (gF (sE (aE (sE (cE 4 7) xV15) (cE 4 16)) xV17))))
private noncomputable abbrev ds734 : Lean.RArray ProximityPrize.SubmissionBinaryLower.IntSum67.Formula := (lR (oF (gF (sE (sE (aE xV5 (cE 2 14)) xV16) xV28)) (gF (sE (sE (sE (sE (aE xV5 (cE 2 14)) xV16) xV7) xV3) (cE 2 10)))))
private noncomputable abbrev ds735 : Lean.RArray ProximityPrize.SubmissionBinaryLower.IntSum67.Formula := (lR (pF (.le xV20 (sE (sE (aE (aE xV5 (cE 2 14)) xV12) xV3) (cE 2 10))) (.le (sE (sE (aE (aE xV5 (cE 2 14)) xV12) xV3) (cE 2 10)) xV20)))
private noncomputable abbrev ds736 : Lean.RArray ProximityPrize.SubmissionBinaryLower.IntSum67.Formula := (lR (pF (.le (cE 2 18) (sE (sE (aE xV0 (cE 4 11)) (cE 2 3)) (cE 4 10))) (.le (sE (sE (aE xV0 (cE 4 11)) (cE 2 3)) (cE 4 10)) (cE 2 18))))
private noncomputable abbrev ds737 : Lean.RArray ProximityPrize.SubmissionBinaryLower.IntSum67.Formula := (lR (pF (.le (cE 2 19) (sE (sE (sE (aE xV5 (cE 2 14)) xV1) (cE 2 3)) (cE 4 10))) (.le (sE (sE (sE (aE xV5 (cE 2 14)) xV1) (cE 2 3)) (cE 4 10)) (cE 2 19))))

set_option linter.all false
section ProofsCompanionNqStep30573
set_option linter.all false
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
  (bR 15 (bR 7 (bR 3 (bR 1 (lR k) (bR 2 (lR l) (lR s))) (bR 5 (bR 4 (lR a) (lR d)) (bR 6 (lR o) (lR z)))) (bR 11 (bR 9 (bR 8 (lR i) (lR b)) (bR 10 (lR yy) (lR R))) (bR 13 (bR 12 (lR H) (lR T)) (bR 14 (lR v) (lR g))))) (bR 22 (bR 18 (bR 16 (lR e) (bR 17 (lR m) (lR π₀))) (bR 20 (bR 19 (lR xr) (lR yr)) (bR 21 (lR uu) (lR zz)))) (bR 26 (bR 24 (bR 23 (lR y) (lR g₁)) (bR 25 (lR zd) (lR P))) (bR 28 (bR 27 (lR Pay) (lR rem67)) (bR 29 (lR mc) (lR w))))))
  (bR 20 (bR 10 (bR 5 (bR 2 (bR 1 (lR (gF xV7)) (lR (gF (sE xV15 xV7)))) (bR 3 (lR (gF (sE (kE 1) xV15))) (bR 4 (lR (gF (sE xV3 xV6))) (lR (gF xV6))))) (bR 7 (bR 6 (lR (gF (sE (aE (cE 2 5) (cE 4 14)) xV16))) (lR (gF (sE (aE xV0 (cE 2 7)) xV16)))) (bR 8 (lR (gF (sE (cE 2 28) xV16))) (bR 9 (lR (gF (sE (aE (kE 1) (cE 2 4)) xV5))) (lR (gF (aE (sE (aE (cE 2 5) (kE 1)) xV3) xV7))))))) (bR 15 (bR 12 (bR 11 (lR (gF (aE (sE (aE (cE 2 5) xV22) xV3) xV7))) (lR (gF (aE (aE xV0 (cE 3 7)) xV12)))) (bR 13 (lR (gF (aE (aE (kE 1) (cE 4 12)) xV17))) (bR 14 (lR (gF (aE (aE (sE (kE 1) xV15) (cE 4 10)) xV17))) ds733))) (bR 17 (bR 16 ds734 (lR (oF (gF (dE 14)) (gF (aE (sE (sE (aE (aE xV3 (cE 2 4)) (cE 4 23)) xV16) xV7) xV15))))) (bR 18 ds730 (bR 19 (lR (gF xV11)) (lR (gF (sE xV15 xV11)))))))) (bR 30 (bR 25 (bR 22 (bR 21 ds736 ds735) (bR 23 ds737 (bR 24 ds732 (lR (oF (gF (dE 18)) (gF (dE 19))))))) (bR 27 (bR 26 (lR (oF (gF (sE xV18 xV19)) (gF xV18))) (lR (oF (gF (sE xV20 xV21)) (gF (sE xV20 xV19))))) (bR 28 (lR (oF (gF (dE 15)) (oF (gF (sE xV23 (kE 1))) (gF (aE (dE 5) (cE 2 4)))))) (bR 29 (lR (gF xV9)) ds731)))) (bR 35 (bR 32 (bR 31 (lR (gF (sE (aE (cE 3 16) (cE 4 7)) (cE 2 1)))) (lR (gF (sE xV7 xV8)))) (bR 33 (lR (gF (sE xV25 xV4))) (bR 34 (lR (gF (aE xV25 xV4))) (lR (oF (gF (sE (sE xV25 xV4) (cE 2 14))) (gF (sE (sE xV25 xV4) (cE 2 23)))))))) (bR 37 (bR 36 (lR (oF (gF (aE (aE (sE xV25 xV14) xV7) xV10)) (gF (aE (sE (aE (aE (sE (aE (sE (cE 2 25) xV5) xV3) xV22) xV7) (cE 2 10)) xV28) (kE 1))))) (lR (gF (sE (kE 4) xV27)))) (bR 38 (lR (pF (.le xV26 (sE (sE xV10 xV12) xV27)) (.le (sE (sE xV10 xV12) xV27) xV26))) (bR 39 (lR (gF (sE (nE (kE 8)) (aE (aE (aE (aE (aE (sE (aE (aE (cE 4 0) (cE 4 4)) (cE 24 7)) (cE 8 8)) (cE 4 25)) (cE 2 10)) (cE 8 11)) (cE 6 12)) xV26)))) (lR (oF (gF (sE (kE 0) xV0)) (gF (sE xV0 (kE 2)))))))))))
  (jP 14 (jP 35 (kP 18 17 0x241261059004611108201cc10f81c18191300c02030680c0011028644831040644b111030424) (jP 39 (kP 21 18 0x1d824b24160fa2103a072c087c0ac1816226011008088343a414010270e81185889057410162258751003a81d60424) (kP 18 17 0x1c1239058144206072043e07060444c0813864141100060461112094101112c34400d03a0424))) (jP 24 (jP 35 (jP 15 (kP 18 16 0x4079041630118444204072043e05060444c0b028140019040444805008444b0303a0424) (kP 20 17 0x401e024294241630046104420381c8043e03c181044c040300a40a03c00184101044803c021044b88424)) (jP 26 (jP 16 (kP 17 20 0x41029058185e2442040e030aa887c0c18041a0b130808c441406001104018702c4806010b12c481d4424) (jP 25 (jP 29 (kP 21 25 0x803a022092e90582085e2844204c0e0410ab0087c09c180801a0c11309808c4c41404e000400c89882010438032140210b46089009c02182258990380806168424) (kP 21 25 0x403a022091f90582085e184420240e0410aa0087c04c180801a0811306808c34414026000200c86882010438012140110b44089004c021022586903808060f8424)) (jP 17 (kP 20 18 0x40223e416084420481c8043e04c181044c1c0461c41400c00040321c410024281044800c021044b0e40e78424) (jP 34 (kP 21 22 0x1208804c123d20b0490bc528840a429092153810f8240681c44c0f82307d0501f8000f822142080490e0280601c44807e0107112c1f81d08424) (kP 17 16 0x40e03049082c2044821f03060489830461a0a0208888202448122584080381d0424))))) (jP 16 (kP 17 17 0xc3c420b080802884242a821f09130608c34142208050b44890244b0a200703840690424) (jP 17 (jP 25 (jP 29 (kP 19 21 0x403a3c82c100c842210181c08855010f80e0c0844c1808c310500e000c4100885a211200e010844b0485019038201a38424) (jP 27 (kP 17 19 0x3048104484160a21020d84855043e12260c118682844100a16891202074244b0a200703840690424) (jP 27 (jP 34 (kP 17 16 0x61e21058208814421215410f8489830461a0a11040285a244812258703840690424) (kP 17 17 0xc120411210582884081c821f030604898203618230d05088202448122584110381d0424)) (kP 17 16 0x60902089082c1442040e410f81830244c18230d050806c2448122585100381d0424)))) (kP 20 18 0x4032040223e416084420481c8043e04c181044c1c0461c41400c001c4101044800c021044b024280e40e78424)) (jP 34 (kP 17 16 0x61e21058208814421215410f8489830461a0a11040285a244812258703840690424) (kP 17 16 0x40e2105a087c0c181226040801824341418230208888202448122588110381d0424)))))) (jP 29 (jP 26 (jP 35 (kP 20 22 0x24127841608034020301a4420581c0842af043e05c181e44c0842f1640a05c002f4100142d1e44805c021e44b0103a5e04608438f0424) (kP 17 24 0xa0931058206810301621020702855843e060c0d130285e4046220a03000b8200c2d1a24030086896083a0e200903828718424)) (jP 35 (kP 17 18 0x808c64162221020708855043e1226100d0183414001208090b4489014021225880e848190424) (kP 18 22 0x90490416080c0444202070242a810f8444c080d00c18110500c0021040242d111200c021112c203a1110040460903a0424))) (jP 35 (jP 15 (kP 18 15 0x101e41058444204072043e05060444c05098641011120c0461112c2c0a0303a1424) (kP 17 16 0x6012105818101442040e410f81830244c040f0f0404890704612258301838150424)) (jP 26 (kP 18 24 0x510014124105820340d108081c090aa043e03060444c181186414030007410090bc083a030b4444803008444b090e010300d03a0424) (jP 16 (kP 17 17 0x1440420b080d0187814421215410f8489830461a0a11040285a2448122588080381d0424) (jP 17 (jP 27 (kP 17 19 0x3048106c8416101a051084855043e122605100608c3414041111040285a2448081d0912c381d0424) (jP 27 (jP 34 (kP 17 16 0x61e21058406814421215410f8489830461a0a11040285a2448122584110381d0424) (kP 17 20 0x60903011082c20340a21090aa087c2036122604110608c3414041111040285a2448081d0912c381d0424)) (kP 17 19 0x304818088416101a051084855043e122605100608c34140411100d8285a2448081d0912c381d0424))) (jP 34 (kP 17 16 0x61e21058406814421215410f8489830461a0a11040285a2448122584110381d0424) (kP 17 19 0x3049082c20341215410f81044244c06020c118682810202208050b44890103a12258703840890424)))))))))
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
  (bR 15 (bR 7 (bR 3 (bR 1 (lR k) (bR 2 (lR l) (lR s))) (bR 5 (bR 4 (lR a) (lR d)) (bR 6 (lR o) (lR z)))) (bR 11 (bR 9 (bR 8 (lR i) (lR b)) (bR 10 (lR yy) (lR R))) (bR 13 (bR 12 (lR H) (lR T)) (bR 14 (lR v) (lR g))))) (bR 22 (bR 18 (bR 16 (lR e) (bR 17 (lR m) (lR π₀))) (bR 20 (bR 19 (lR xr) (lR yr)) (bR 21 (lR uu) (lR zz)))) (bR 26 (bR 24 (bR 23 (lR y) (lR g₁)) (bR 25 (lR zd) (lR P))) (bR 28 (bR 27 (lR Pay) (lR rem67)) (bR 29 (lR mc) (lR w))))))
  (bR 27 (bR 13 (bR 6 (bR 3 (bR 1 (lR (gF xV7)) (bR 2 (lR (gF (sE xV15 xV7))) (lR (gF (sE (kE 1) xV15))))) (bR 4 (lR (gF (sE xV3 xV6))) (bR 5 (lR (gF (sE (kE 1) xV6))) (lR (gF xV16))))) (bR 9 (bR 7 (lR (gF (sE (aE (cE 2 5) (cE 4 14)) xV16))) (bR 8 (lR (gF (sE (aE xV0 (cE 2 7)) xV16))) (lR (gF (sE (aE xV0 (cE 2 7)) (cE 2 28)))))) (bR 11 (bR 10 (lR (gF (sE (cE 2 28) xV16))) (lR (gF (sE xV5 (cE 2 4))))) (bR 12 (lR (gF (sE (aE (kE 1) (cE 2 4)) xV5))) (lR (gF (aE (sE (aE (cE 2 5) (kE 1)) xV3) xV7))))))) (bR 20 (bR 16 (bR 14 (lR (gF (aE (sE (sE xV17 (cE 4 16)) (cE 4 7)) xV15))) (bR 15 (lR (gF xV14)) (lR (gF xV2)))) (bR 18 (bR 17 (lR (gF (aE (aE xV0 (cE 3 7)) xV12))) (lR (gF (aE (aE (kE 1) (cE 4 12)) xV17)))) (bR 19 (lR (gF (aE (aE (sE (kE 1) xV15) (cE 4 10)) xV17))) ds733))) (bR 23 (bR 21 (lR (gF (sE (kE 1) xV22))) (bR 22 (lR (oF (gF (sE (aE (aE xV3 (cE 2 10)) xV7) xV28)) (gF (aE (sE (sE (aE (aE xV3 (cE 2 10)) xV7) xV5) (cE 2 14)) xV16)))) (lR (gF (aE (aE (aE (cE 2 3) (cE 2 7)) (cE 4 10)) xV16))))) (bR 25 (bR 24 ds734 (lR (oF (gF (dE 2)) (gF (sE (aE xV17 (kE 1)) (cE 4 2)))))) (bR 26 (lR (oF (gF (dE 2)) (oF (gF (sE (sE xV17 (cE 4 24)) (cE 4 2))) (gF (sE (sE (aE (dE 5) (cE 2 4)) (cE 4 12)) (cE 4 2)))))) (lR (oF (gF (dE 2)) (oF (gF (sE (sE (dE 24) xV10) xV2)) (gF (sE (sE (dE 23) xV12) xV2)))))))))) (bR 40 (bR 33 (bR 30 (bR 28 (lR (gF xV24)) (bR 29 (lR (oF (gF (aE (aE (sE (sE (aE xV4 (cE 2 23)) xV5) xV14) xV3) xV10)) (gF (aE (aE (sE (sE (aE (aE (sE (aE (cE 2 4) (cE 4 23)) xV5) xV3) (cE 2 10)) xV28) xV15) xV7) (kE 1))))) (lR (oF (gF (sE (sE (aE (aE (sE (kE 1) xV15) xV7) xV5) (cE 2 4)) (kE 1))) (oF (gF (sE xV3 xV16)) (gF (sE (sE (aE (cE 2 5) xV22) xV3) (cE 2 16)))))))) (bR 31 ds730 (bR 32 (lR (gF xV11)) (lR (gF (sE (sE (kE 1) xV11) xV7)))))) (bR 36 (bR 34 (lR (gF (sE xV15 xV11))) (bR 35 ds736 ds735)) (bR 38 (bR 37 ds737 ds732) (bR 39 (lR (oF (gF (dE 18)) (gF (dE 19)))) (lR (oF (gF (sE xV19 xV18)) (gF xV19))))))) (bR 47 (bR 43 (bR 41 (lR (oF (gF (sE xV20 xV21)) (gF (sE xV20 xV19)))) (bR 42 (lR (oF (gF (dE 15)) (oF (gF (sE xV14 (kE 1))) (gF (dE 22))))) (lR (gF xV9)))) (bR 45 (bR 44 ds731 (lR (gF (sE (aE (cE 3 16) (cE 4 7)) (cE 2 1))))) (bR 46 (lR (gF (sE (kE 2) xV27))) (lR (pF (.le xV26 (sE (sE xV10 xV12) xV27)) (.le (sE (sE xV10 xV12) xV27) xV26)))))) (bR 50 (bR 48 (lR (gF (sE (nE (kE 2)) (aE (aE (aE (sE (aE (sE (cE 3 0) (cE 2 2)) xV3) xV6) (cE 10 7)) (cE 2 12)) xV26)))) (bR 49 (lR (oF (gF (sE (nE (kE 4)) xV26)) (gF (sE xV26 (kE 0))))) (lR (oF (gF (sE (kE 0) xV23)) (gF (sE xV23 (kE 1))))))) (bR 52 (bR 51 (lR (oF (gF (sE (kE 0) (aE xV18 xV20))) (gF (sE (aE xV18 xV20) (kE 2))))) (lR (oF (gF (sE (nE (kE 1)) xV10)) (gF (sE xV10 (kE 0)))))) (bR 53 (lR (oF (gF (sE (nE (kE 4)) (aE (aE xV0 (mE 2 (sE xV5 (cE 2 4)))) (cE 2 12)))) (gF (sE (aE (aE xV0 (mE 2 (sE xV5 (cE 2 4)))) (cE 2 12)) (kE 0))))) (lR (oF (gF (sE (nE (kE 1)) (sE xV0 xV16))) (gF (sE (sE xV0 xV16) (kE 0)))))))))))
  (jP 24 (jP 48 (kP 14 10 0x5022030916945e418245dd000c2cd03ac0a) (kP 13 8 0xa00301a060c5e607302a840860)) (jP 25 (jP 48 (kP 14 10 0x5022032916945e418245dd000c2cd03ac0a) (kP 13 8 0xa00301a064c5e607302a840860)) (jP 25 (jP 48 (jP 19 (kP 14 13 0xc0220c8c249169026517b40e418245d7002436502140a) (kP 16 14 0x240818320c24645a2026345e940e3060645d4c00142c643614062c02)) (jP 19 (kP 14 10 0x3000c0620ca436517940e41824202098c08) (jP 40 (jP 30 (kP 14 11 0xc0420ca436517940e20994084181400908103c) (jP 21 (kP 15 15 0x3020e031032886c916922f440e1824409841e245d205490012101c02) (kP 14 16 0x3020c0620ca44b90da050517902ad03882691190605000c189150c02))) (jP 28 (jP 26 (kP 15 11 0x80d12030832486c9179207082640c0b0022100c02) (jP 26 (kP 15 13 0x142c280c20cb21b403468bcd038413240860c0b0032100c02) (jP 23 (kP 17 18 0x88b434060c19080b8c86c745e1a0705048304c4038222e8c180b800241422044908100681c02) (jP 30 (kP 15 13 0xc04184491792040826205c80e103024002829908201a103c) (jP 49 (kP 14 7 0x206220f082e40e0c003050c02) (kP 16 13 0x14141406445a445e340820380c0c445d34000c2cc42080344062)))))) (jP 26 (kP 15 11 0x80d12030832486c9179207082640c0b0022100c02) (jP 26 (kP 15 13 0x142c280c20cb21b403468bcd038413240860c0b0032100c02) (jP 50 (jP 23 (jP 30 (kP 18 21 0xc5815018903208192443649179b40e03048902621174845a28180d400240f01445110f9c420040b8144908140d408) (kP 16 19 0x14083406203210648436445e7c0e0c122026445d103c14474400445a0c45243e5420102e3402)) (jP 30 (kP 17 20 0x62c0f018d0642064d21b3517a881c6826322e99168e0c09c00341e05114887d442008170512440a09c08) (kP 15 18 0x6041c062064419221b245e781c409922e883c288e900122d0c45487cd0808171c02))) (jP 21 (jP 30 (kP 16 15 0x3c081c062832a436545e740e0c122826245d30603c00283c102a8420245a) (kP 15 16 0x18107018819083c886c917a2070c12204c710922e9c3e180040a9210245a)) (jP 30 (kP 14 11 0xc0420c940e90d945e2099060500103c9081408) (jP 29 (jP 51 (jP 49 (kP 18 20 0x809854083c19ba0621c0a8545e23048545a280d1103839108503c1517474462f0383c44090891414290087064) (kP 16 15 0x24422406445a2408445e0c12803410381400103a445d243e0c2c4062c420)) (kP 15 17 0xc0e480c9169033245e182500d081c244220749174a23140018895080832102a)) (jP 29 (kP 12 3 0xc0283a83c) (jP 41 (jP 51 (kP 15 21 0x1408280c9168607142848bc304a01a10384884414922e944688388198a0a0c44a840419081d302a) (kP 15 18 0x1033240648b4303922f0c12806840e1221105248ba5119200141418895080832102a)) (jP 41 (kP 17 21 0x2c083e0329168381c1c28522f0b04a806850383221040f148ba3446302911000a8281c44da100c1903074602a) (kP 17 21 0x2c083e0329168381c1852522f0b04a806850383221040f148ba3446320e11000a8281c44da100c1903074602a)))))))))))))) (jP 48 (kP 16 13 0x2400241e4060445e241228324408845d242ca420845a2c142410) (jP 19 (kP 15 12 0x1808501860a245e106450008131408c840818060d0830) (jP 40 (jP 30 (jP 29 (kP 15 11 0x301081d245e20649020a000826407990810300c22) (jP 29 (kP 15 11 0x60e860a245e106490206000826107990810300830) (jP 21 (jP 52 (kP 19 15 0x21168760212c14308bc09048341918408108ba181a02c131403c9c84040180201505830) (kP 17 12 0x26020901840d0845e201919021c8001826301e5908100c01c22)) (kP 15 15 0x40a8e03244b2828814122f103248a83020a002446107590810300c28)))) (jP 21 (kP 15 13 0xc08380c20f0a0a245e182440c8601102a48ba500122d6420) (kP 15 16 0x6820501a225903c18290140a2f202a682420ca22a1402280050622231060))) (jP 28 (jP 26 (kP 15 8 0x4068901860a245e106490032102060) (jP 26 (kP 16 13 0x1410140640340c144436345e141208322408240084203060142c) (jP 39 (kP 17 17 0x445a1a03200d07828745e0c19110208070445d0a2291000488c443eb2100c180409c2050) (jP 49 (kP 13 12 0x83140d1828c5e60440e1800c4642770810c0850) (kP 16 13 0x1414140680340c2c3408445e40620c0c445d3400445a2038c420))))) (jP 43 (jP 30 (jP 50 (kP 18 17 0x14451d018206417050b45e160c8440821174440009118845a110fa24200c1802056091244050) (jP 38 (jP 52 (kP 18 16 0x111687c042705014450a098c45e0e0c8204c31020445d0c1a0a03ca10808060110f82830) (kP 17 12 0x26020901840d01826422f100c8c810e400301e5908100c01c22)) (kP 15 14 0x2220140618285178419404c8800911903214444840418102b2449))) (jP 21 (kP 15 13 0xc08380c505122f0c12206420f122e940048b4300b210102a) (kP 14 17 0x14105018c14517941220c883c5174c00511945a300a4202158c49414082a))) (jP 26 (kP 15 8 0x4068901860a245e106490032102060) (jP 26 (kP 16 13 0x1410140640340c14142c345e1412083224082400443684203060) (jP 23 (jP 52 (jP 30 (kP 18 18 0x200d08404310505856311781412100c8203831020445d0c1a0a03c2d118445a9d080806017124b050) (jP 21 (kP 17 17 0x34082a031905010ac845e1209100c820781402422e841a0288c845aca10100a818921050) (kP 17 18 0x68105406320a0215908bc24122019040f02804845d08340511908b594202015100b818921050))) (kP 15 8 0x382c5018834145e106510012101060)) (jP 50 (jP 52 (kP 17 17 0x44082a0310190d82820564a2f120c908ba2445083421169087de4200830100b848924050) (kP 17 17 0x34083a030c19050d01856522f140c8c8ba1c456a0019168c87dd42020300c0b838923050)) (jP 21 (jP 52 (kP 17 16 0x220415018d82810564a2f090489064402a422e841a0488c845ae2100418028922050) (kP 18 16 0x19020e406141a01856511783412280c8602a31175a4000d118c45add0808060071243050)) (jP 52 (jP 30 (kP 20 21 0xe03c1840678034304140a8563c45e0f412244080802a1e038104422c45d090681d4462c45a04444b942010060080640ac4915050) (jP 53 (kP 15 14 0x6041c0680685050835245e382420f0e01103848ba504122d6420) (jP 49 (kP 16 21 0xb4202406803464140856445e2412106a806224084038445d144410683446445a4442202a20640c491050) (kP 18 17 0x8262101a0034290508408411783412180e06c42050b1045d1b0f8206820189045ac90800c22)))) (kP 18 19 0x14023d01ac034161a00c0c591785c121d020602a2c0e0a44239175e40015118e45a0b113a420201805064)))))))))))))))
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
