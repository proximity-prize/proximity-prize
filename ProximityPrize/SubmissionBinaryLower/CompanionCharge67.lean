import ProximityPrize.SubmissionBinaryLower.TreePack85
import ProximityPrize.SubmissionBinaryLower.Arrays85
import ProximityPrize.SubmissionBinaryLower.Props85
import ProximityPrize.SubmissionBinaryLower.CpBoost62
import ProximityPrize.SubmissionBinaryLower.CompanionNrFlat67Part5
import ProximityPrize.SubmissionBinaryLower.CompanionRoot67
import ProximityPrize.SubmissionBinaryLower.CompanionNqCross67
import ProximityPrize.SubmissionBinaryLower.CompanionNrRoot67
import ProximityPrize.SubmissionBinaryLower.CompanionHaX67
import ProximityPrize.SubmissionBinaryLower.CompanionEight67
import ProximityPrize.SubmissionBinaryLower.CompanionEbFlat67
set_option Elab.async false
set_option linter.all false
open ProximityPrize.SubmissionBinaryLower.Ar85
open ProximityPrize.SubmissionBinaryLower.ue5
open ProximityPrize.SubmissionBinaryLower.IntSum67.Hdr74
open ProximityPrize.SubmissionBinaryLower.IntSum67.ubO
section UnitCompanionNs65
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem uDkQ {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (j4:0<= b)
 (U:0<= -i+e)
 (d0:0<= 1-e)
 (a0:0<= a)
 (d1:0<= z)
 (d4:0<= m)
 (a9:bZAT o g m)
 (Q:0<= k+2*i-m)
 (w:0<= -2*d+o)
 (f3:0<= y)
 (b9:0<= 1-y)
 (b0:0<= g₁)
 (b1:bZBk a o i y)
 (a1:0<= zd)
 (x:0<= -d+P)
 (rowX63:0<= d+P)
 (c5:bZAa i R g P a o m y)
 (p:0<= k+3*i+T)
 (V:bZBx l i o g m)
 (a3:bZm l i m)
 (u:bZAI o g m a i R)
 (c:bZG s R zd T g₁)
 (b4:bZP a d o R g g₁ i e m)
 (A:bZAF g a d i e m g₁)
 (F:0<= 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P):
 0<=2*k-1*l-2*s+1*o+8*i+2*P+1:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (ebd k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB rC)
   jFA
  (jP 21 (wYu 0x8c681be0f38e3985ca233bcf57dc0af) (jP 21 (jP 16 (wST 0x1a5ee009effcc087) (wST 0x1a5c3329effc0087)) (jP 18 (wJv 0x3c31c43e5f892) (jP 20 (jP 23 (wRA 0x343942b3e7f3800a7) (jD 262795 0x403fa122007c3d58e0a04b)) (jP 16 (jP 22 (jD 263179 0x361e047c90411eafa3851820f) (jD 394252 0xec1f023e658916f57c0f0a84f820f)) (jP 23 (jD 664588 0x5dc35cd0a55cf2c7bbf39ae1a1020f) (jD 394253 0x603ffca502640a10f4fc9f068cc820f)))))))
  ⟨⟨⟨⟨j4,⟨U,d0⟩⟩,⟨a0,⟨d1,d4⟩⟩⟩,⟨⟨a9,⟨Q,w⟩⟩,⟨⟨f3,b9⟩,⟨b0,b1⟩⟩⟩⟩,⟨⟨⟨a1,⟨x,rowX63⟩⟩,⟨c5,⟨p,V⟩⟩⟩,⟨⟨a3,⟨u,c⟩⟩,⟨⟨b4,A⟩,⟨F,bad62⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
private theorem uCew (r:Cell .ns o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .ns k l s a d o i b yy P R H T v):
 0<=2*k-1*l-2*s+1*o+8*i+2*P+1:=by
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
 refine uDkQ (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (y:=y) (g₁:=g₁) (zd:=zd) (P:=P) (rA:=((-yy+g)%2)) (rB:=((xr)%2)) (rC:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r3;omega
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r13;omega
 ·clear * - r13;omega
 ·clear * - r28;omega
 ·clear * - r6 r7;omega
 ·clear * - r17;omega
 ·clear * - r43;omega
 ·clear * - r44;omega
 ·clear * - r46 r7 r8;omega
 ·clear * - r38;omega
 ·clear * - r12 r8;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r20 r8;omega
 ·clear * - r18 r25;omega
 ·clear * - r18 r19 r41 r8;omega
 ·clear * - r18 r19 r42;omega
 ·clear * - nonzero;omega
theorem r65ns (r:Cell .ns o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .ns k l s a d o i b yy P R H T v):
 0<=2*k-1*l-2*s+1*o+8*i+2*P:=by
 have hpay:=uCew r pr
 have parity:=r.par
 have deg:=r.data.second_factor
 omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end UnitCompanionNs65
section UnitCompanionNs67
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem uDl2 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (M:0<= i)
 (j4:0<= b)
 (j:0<= a-z)
 (N:0<= 1-z)
 (a9:bZAT o g m)
 (Q:0<= k+2*i-m)
 (e2:0<= 1+2*d-o)
 (f3:0<= y)
 (b9:0<= 1-y)
 (b1:bZBk a o i y)
 (s2:0<= s)
 (x:0<= -d+P)
 (rowX63:0<= d+P)
 (c5:bZAa i R g P a o m y)
 (V:bZBx l i o g m)
 (a3:bZm l i m)
 (u:bZAI o g m a i R)
 (F:bZL k l s a d o z i b P)
 (ueO:0<= (-2)-(d+2*R+P)\/0<= (d+2*R+P)-(0))
 (ufF:0<= (-4)-(k-2*a)\/0<= (k-2*a)-(0))
 (plusintD:bZEt d)
 (ubb:0<= 1-a\/0<= a-3\/0<= -z):
 0<=k-l+d-z+5*i+P:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (ebd k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB rC)
   jFB
  (jP 14 (jP 19 (jD 934797 0x41c51a22f05e2c2c2c904bb9473dbc909c077) (jD 525448 0x2b012b1128d9ecf243e)) (jP 16 (jP 19 (jD 664206 0x560134a8f0f318d2aceae7b7112a603b) (wFr 0x32b048e7b3c205e)) (jP 18 (jP 13 (jD 394506 0x56a8b0d080b097bff2226fa) (jP 20 (jD 394251 0x3d16c49d16adedff6284401af) (jP 21 (jD 398348 0x9dae38e4e5edf83e6a420301af) (jP 21 (jD 263179 0xf4b551cf55eafb0a2201af) (jD 394252 0x3eab66448f7bffc79b2284501af))))) (jD 132615 0x42141dedfe0821c))))
  ⟨⟨⟨⟨M,j4⟩,⟨j,⟨N,a9⟩⟩⟩,⟨⟨Q,⟨e2,f3⟩⟩,⟨b9,⟨b1,s2⟩⟩⟩⟩,⟨⟨⟨x,⟨rowX63,c5⟩⟩,⟨V,⟨a3,u⟩⟩⟩,⟨⟨F,⟨ueO,ufF⟩⟩,⟨plusintD,⟨ubb,bad62⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r67ns (r:Cell .ns o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .ns k l s a d o i b yy P R H T v):
 0<=k-l+d-(a%2)+5*i+P:=by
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
 have prev:=r65ns r pr
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨h0,h1,h2,h3,h4,h5⟩:=he
 refine uDl2 (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (y:=y) (g₁:=g₁) (zd:=zd) (P:=P) (rA:=((-yy+g)%2)) (rB:=((xr)%2)) (rC:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r3;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r13;omega
 ·clear * - r13;omega
 ·clear * - r6 r7;omega
 ·clear * - r31;omega
 ·clear * - r43;omega
 ·clear * - r44;omega
 ·clear * - r46 r7 r8;omega
 ·clear * - r12 r8;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r20 r8;omega
 ·clear * - nonzero;omega
 ·clear * - r32 r30 r45 ex ey eu ez h0 h1 h2 h3 h4 h5;omega
 ·clear * - r32 r30 r45 ex ey eu ez h0 h1 h2 h3 h4 h5;omega
 ·clear * - ;omega
 ·clear * - ;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end UnitCompanionNs67
section UnitCompanionNrFlat67Part6
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
private def bKA:=tree85 jP (fun i=>[jGUB,jGFL,jGof,jGL9,jGHr,jGUC,jGog,jGMA,jGoh,jGoi,jGoj,jGok,jGol,jGom,jGMB,jGUE,jGon,jGoo,jGop,jGMC,jGUD,jGoq].getD i jGUB) (fun i=>[((fun t=>jD (t%268435456) (t >>> 28))),(wDt),(wa4),(wNX),(wDW),(wTu),(wMg),(wAO),(wK),(wA),(wAX),(wCb),(wFy),(wEh),(wOa),(wMn),(wFY),(wAm),(wED),(wBd),(wAe)].getD i ((fun t=>jD (t%268435456) (t >>> 28)))) ((fun t=>jD (t%268435456) (t >>> 28))) 7 5 5
set_option maxHeartbeats 14000000 in
theorem uDlf {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (M:0<= i)
 (j4:0<= b)
 (U:0<= -i+e)
 (a4:0<= H)
 (a0:0<= a)
 (j:0<= a-z)
 (N:0<= 1-z)
 (d4:0<= m)
 (a9:bZAT o g m)
 (Q:0<= k+2*i-m)
 (w:0<= -2*d+o)
 (e2:0<= 1+2*d-o)
 (b9:0<= 1-y)
 (b0:0<= g₁)
 (b1:bZBk a o i y)
 (b3:0<= g)
 (a1:0<= zd)
 (n:0<= yy)
 (x:0<= -d+P)
 (rowX63:0<= d+P)
 (p:0<= k+3*i+T)
 (s3:bZBl R e π₀)
 (L:bZAh T π₀)
 (d6:bZN a i m π₀ e)
 (a3:bZm l i m)
 (b8:bZAK a i R m)
 (I:bZd b m k i)
 (c:bZG s R zd T g₁)
 (b4:bZBD a d o i R e m g₁)
 (A:bZFm a d i e m g₁)
 (b7:bZj k a R H xr)
 (b2:bZl l a o R g yr)
 (B:bZh l a o R g yr)
 (J:bZAs a o R T g uu)
 (c8:0<= a-o-yy+R-g+zz)
 (r:bZF3 a o yy R g zz)
 (n3:0<= xr)
 (C:bZ2 yr uu zz)
 (q:0<= 1+yy+v-g)
 (K:bZFx yy v g zz)
 (c0:bZFv yy v g xr yr zz)
 (F:bZL k l s a d o z i b P)
 (d7:0<= 1-rA)
 (d2:0<= yy+v-g+rA)
 (e0:0<= 1-rB)
 (e1:0<= d)
 (j8:0<= -g)
 (n9:bZH H)
 (e9:0<= yy+g-rA)
 (q2:bZBH g g₁)
 (q4:bZG0 k o yy R g rA)
 (r7:bZY k o T g₁)
 (m4:bZIW a o T g₁ rB)
 (old62:bZAS k l s a d o z i b P R v yy)
 (score61:bZt k l s a d o z i b P R v yy)
 (score62:bZX k l s a d o z i b yy P R T v)
 (ud6:bZBY o d)
 (ubT:0<= 1-i)
 (ubU:0<= 1-b)
 (ub5:bZA1 k i m)
 (ubk:bZR e g₁ o d)
 (ubg:bZb e g₁ o d)
 (ucA:bZn s)
 (ucR:bZAO R g₁)
 (ub1:bZO b a k R)
 (ubb:bZQ a z)
 (pluspolar62:bZM o g m i a R)
 (plusrootb157:bZBF R T)
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (ebc k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB)
   jFC
  (jP 27 (jP 37 (jD 1328275 0x17f1da0e51739380c25cd0b1a8818b015f0110a50f020f11f6083ced7ba61d81bf) (wDt 0x2c037ae668b63b827d828fb3b8b63f229ea28388e51d3d04205a46ced7dc027e9c0df)) (jP 27 (jP 64 jGUB (jP 23 (bKA 0xed010094f9010504650c03c292a29ab0c80a4198013c601a60a4624a008880a2da6c10fb383f43a0192170e2263599316f6241ba522f9010104354c10d162605c6438527050e092870b800b18b4680d825b82b6fe00b91d008e999c1fa97900faf0c72b1191ba85c9b6ffb170bd285824a7c78825806f5cc914c67027d8287d99c531f94324d4a2533e45726a703da08097e96d02be7009f33b4d40bf1449d09522f83429d4a7c827882326d114118e15c215e17c15c249632c124a851e23c1b3e1fc1fc25ba221e351e11566fbe5ec1d88906ab9367c6a3ee2e0f951245f2086890a9457e037f79f2888ce57c99c42df4337b5f12f6fa336bd1f8fbbe45db22eda7555177eb9bf06d79c6e83a815ebe013fddf66d7817e03507303783907c03383f437a3c0d1c38c2f2dee80fc00fb31e3224f4abc69efc8855910ab213c12af400f11e1f55a7e0893ce372b3d02bc1f804fa7bf6449e05f8ee2e3b) (bKA 0x401a403e403b4d348270aae66d2c6c8430b6e7781516ec3bd810f1ea280810d8255968e707d3358c40fff1e06fc435f705669d0dc88e7c5cc05a17332e8008229e10e17bb49771737029f38dfbe623bfcf760c1a229f71315dab402b99348aa6538a624007f31e07428b29e37ef8149670bb1f306c117ca606f80a31c888e0f4608d1c2abc3c43843c00c9eecf5cbb3e49a2e529d9f2691236c71a71cf01df29e00a69e14e68802a22062d453de48995e7040e374713e67815f9e99ee1474881817f1551de209d9f26858b0609d9f24858b04ebb3d4a62b5d9e9a387e898833621b829e16399e81cd841e0e5f86e41b909b2444be2a7f01379c1faf884b222f732fc736b8a27e68e5aa5315a47))) (bKA 0x2541410c6a2f159878427219b0f3816c1c202708e91143ce17309105d06523c9b08148417d3c3a4703cc2c0dff3a797c0df8bb4ea482098c858781ab858d0c0e38322017045e2a614703e00dff4c7037e1ccfafa4be00d841e28e84ee17787be0c1823a74787be177848e10309c84703097a5ba26f8b5fc01a381f8501bfefa657c0df8c32f0c5d01082f4a380a6d97c6c5e77e03b15fa660b0e174f10b39558820b8c09e07df037337dffe030304df31e70e02fe2b47c804f2cc1e84594ccc724599ce713d47560e0b33b13f3501456337ff306009bc5e06f88b0e0441804fbf999453e2a1359794f8d0c0825431569a24b892895a4bd55536dc69bd37ac8fc0937dfac6fbbcec0ef24b809f7db6a9b02fc6b7f8282128db012703ac611a74e7ef38c69d387bce16b448d078963b0163a1341c2f4f0ca341c387f183344b1d87ea74dae570f4f46fbc69ef891a03037eb1da6daef81bf024e4982241d65806f12bf5cf473c5114101eb3b067460311462db23aaee7492cec35b02fce35b52c16b2ab828c66fb9a77241bc0dfcec027e977037c6d77807c54941d080421b8875d0386f108e82e8c85d2cc4d11f61f1bef69c4f725e40c7f530781bf121beec188e7389c4a1aa8513293058074264ca2367141833ce0ff6c117fc06fc3c670217)))
  ⟨⟨⟨⟨⟨⟨M,j4⟩,⟨U,a4⟩⟩,⟨⟨a0,j⟩,⟨N,d4⟩⟩⟩,⟨⟨⟨a9,Q⟩,⟨w,e2⟩⟩,⟨⟨b9,b0⟩,⟨b1,⟨b3,a1⟩⟩⟩⟩⟩,⟨⟨⟨⟨n,x⟩,⟨rowX63,p⟩⟩,⟨⟨s3,L⟩,⟨d6,a3⟩⟩⟩,⟨⟨⟨b8,I⟩,⟨c,b4⟩⟩,⟨⟨A,b7⟩,⟨b2,⟨B,J⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨c8,r⟩,⟨n3,C⟩⟩,⟨⟨q,K⟩,⟨c0,F⟩⟩⟩,⟨⟨⟨d7,d2⟩,⟨e0,e1⟩⟩,⟨⟨j8,n9⟩,⟨e9,⟨q2,q4⟩⟩⟩⟩⟩,⟨⟨⟨⟨r7,m4⟩,⟨old62,score61⟩⟩,⟨⟨score62,ud6⟩,⟨ubT,⟨ubU,ub5⟩⟩⟩⟩,⟨⟨⟨ubk,ubg⟩,⟨ucA,ucR⟩⟩,⟨⟨ub1,ubb⟩,⟨pluspolar62,⟨plusrootb157,bad62⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 14000000 in
theorem uDlg {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (M:0<= i)
 (j4:0<= b)
 (U:0<= -i+e)
 (a4:0<= H)
 (a0:0<= a)
 (j:0<= a-z)
 (N:0<= 1-z)
 (d4:0<= m)
 (a9:bZAT o g m)
 (Q:0<= k+2*i-m)
 (w:0<= -2*d+o)
 (e2:0<= 1+2*d-o)
 (b9:0<= 1-y)
 (b0:0<= g₁)
 (b1:bZBk a o i y)
 (b3:0<= g)
 (a1:0<= zd)
 (n:0<= yy)
 (x:0<= -d+P)
 (rowX63:0<= d+P)
 (p:0<= k+3*i+T)
 (s3:bZBl R e π₀)
 (L:bZAh T π₀)
 (d6:bZN a i m π₀ e)
 (a3:bZm l i m)
 (b8:bZAK a i R m)
 (I:bZd b m k i)
 (c:bZG s R zd T g₁)
 (b4:bZBD a d o i R e m g₁)
 (A:bZFm a d i e m g₁)
 (b7:bZj k a R H xr)
 (B:bZh l a o R g yr)
 (J:bZAs a o R T g uu)
 (c8:0<= a-o-yy+R-g+zz)
 (n3:0<= xr)
 (C:bZ2 yr uu zz)
 (K:bZFx yy v g zz)
 (F:bZL k l s a d o z i b P)
 (d2:0<= yy+v-g+rA)
 (e0:0<= 1-rB)
 (e1:0<= d)
 (j8:0<= -g)
 (n9:bZH H)
 (e9:0<= yy+g-rA)
 (q2:bZBH g g₁)
 (r9:bZk d g₁ P)
 (q4:bZKl k o yy R g rA)
 (r7:bZY k o T g₁)
 (m4:bZIW a o T g₁ rB)
 (old62:bZAS k l s a d o z i b P R v yy)
 (score61:bZt k l s a d o z i b P R v yy)
 (score62:bZX k l s a d o z i b yy P R T v)
 (ud6:bZBY o d)
 (ubT:0<= 1-i)
 (ubU:0<= 1-b)
 (ub5:bZA1 k i m)
 (ucA:bZn s)
 (pluspolar62:bZM o g m i a R)
 (plusrootb157:bZBF R T)
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (ebc k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB)
   jFD
  (jP 27 (wJs 0x9a7e578be1781e268ccd1433402e55447b123c062581bf3c9f6f81bf) (jP 27 (jP 56 jGor (jP 23 (jP 55 (wAD 0x1320b1b71370152c70cc51020f1e170170114066c4558b47018a1c0723e71ef8f198b7) (jD 1737623 0x1069266267e600fc3cf13e4569b15a40473edd0d80f3e2eef03cf80d10d15302955098ecfb7393d5570a8c81bf777b3edc0bf)) (jP 55 (jP 26 (wZs 0x3403fdc013dc1e017e2025021cd9ebe5f4bec43d25841b98e47f00df678ea8005f) (jP 26 (wZ 0x2f8266a727fdcc0c217) (wAX 0x5641d1b989cc05a5fc00105ac20e0fbb0bd05e8a5dc5cdc06bc3bc723e44f7eec11ac5ad7))) (wZ 0x2f8266a727fc0dbc317)))) (jP 58 (jP 56 jGor (jP 57 (jP 35 (wOa 0x4a600fc2b243c697643c052f887512f025c8862be51ca398640a5f9212e6ab3e2046b0e3843471facf706800c67029d2f007f995c0df) (wOa 0x4a600fc2b243c697643c052f8874d2f125c8862be51ca398640b8f91c6e6ab3e2046b0e3843471faa9706800c67029d2f007f995c0df)) (jP 45 (wMk 0x10cf03165835736581af05151203dadc6ea095f8cd0c6762df916c9c2821c91c5fceec0401322a96047fba906df) (wNL 0x163c21464460c24501d41d7649c1bfc7d85c85fb83106338bfcce00c114afd1cbf6)))) (jP 35 (jP 23 (wIE 0x61804711fecf11b3acf065252f9237811b82978b30c0560bbbd462bb9a78fa1311a5b38cd1c7ede702dc8de01ff81db05c0bf) (jP 57 (jP 26 (wCK 0x4e7cf829fe29f0e1c131f06380863e102e8e19f122fc24fe5ef021c046f06102c438bfbf0081ea63e78bf01678b097) (jP 47 (wHe 0x17ade0903965daa7ce5c40e5f737d898cc562f6159727f423b19cf7c38fd1fc54c027f7c04fa47b7b00bf) (jP 26 jGos (wIA 0x2e9aea868be3ee2860be6863de0ee04200ffa0d7d18f9bf58f15be3a05009c5eae0f202bfbc01fd3f11ad7400bf)))) (jP 26 (jP 47 jGot (jP 45 (jP 52 (wMg 0x16785f0c1f105f6f4160295c26bd23cc423c1300fb818090717ef026220f314f8a9f00d71317) (wL8 0xd59fabc154de2d5e021622058aea417366197667f001418118dc05e0ce3fcd78054dc941c40ce0c5046aa1814084ea57)) (wBN 0x5ea1d917e1ab847605f97be077895e5490657c44e73b923e17df0f905114e2f85c19b5a5d3df3d3f86bc492017f))) (jP 47 jGot (jP 26 jGos (jD 2278552 0x15afb91b82f9c277649af09895e277609af036b908f7f011efc84e2f5312f4c566fc1f47c0c7c1c76f82c23a25c869c6f2a85c0af91efef47af84355e4625e817f)))))) (wEI 0x568566ae316011e2d79c5cc87081001ceeb9570e721f11f0cd4af2e6e0e4594717af80b7e7007f8bc0df)))))
  ⟨⟨⟨⟨⟨M,⟨j4,U⟩⟩,⟨⟨a4,a0⟩,⟨j,N⟩⟩⟩,⟨⟨⟨d4,a9⟩,⟨Q,w⟩⟩,⟨⟨e2,b9⟩,⟨b0,b1⟩⟩⟩⟩,⟨⟨⟨b3,⟨a1,n⟩⟩,⟨⟨x,rowX63⟩,⟨p,s3⟩⟩⟩,⟨⟨⟨L,d6⟩,⟨a3,b8⟩⟩,⟨⟨I,c⟩,⟨b4,A⟩⟩⟩⟩⟩,⟨⟨⟨⟨b7,⟨B,J⟩⟩,⟨⟨c8,n3⟩,⟨C,K⟩⟩⟩,⟨⟨⟨F,d2⟩,⟨e0,e1⟩⟩,⟨⟨j8,n9⟩,⟨e9,q2⟩⟩⟩⟩,⟨⟨⟨r9,⟨q4,r7⟩⟩,⟨⟨m4,old62⟩,⟨score61,score62⟩⟩⟩,⟨⟨⟨ud6,ubT⟩,⟨ubU,ub5⟩⟩,⟨⟨ucA,pluspolar62⟩,⟨plusrootb157,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 14000000 in
theorem uDlh {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (M:0<= i)
 (j4:0<= b)
 (U:0<= -i+e)
 (a4:0<= H)
 (a0:0<= a)
 (j:0<= a-z)
 (N:0<= 1-z)
 (d4:0<= m)
 (a9:bZAT o g m)
 (Q:0<= k+2*i-m)
 (w:0<= -2*d+o)
 (e2:0<= 1+2*d-o)
 (b9:0<= 1-y)
 (b0:0<= g₁)
 (b1:bZBk a o i y)
 (b3:0<= g)
 (a1:0<= zd)
 (n:0<= yy)
 (x:0<= -d+P)
 (rowX63:0<= d+P)
 (p:0<= k+3*i+T)
 (s3:bZBl R e π₀)
 (L:bZAh T π₀)
 (d6:bZN a i m π₀ e)
 (a3:bZm l i m)
 (b8:bZAK a i R m)
 (I:bZd b m k i)
 (c:bZG s R zd T g₁)
 (b4:bZBD a d o i R e m g₁)
 (A:bZFm a d i e m g₁)
 (b7:bZj k a R H xr)
 (b2:bZl l a o R g yr)
 (B:bZh l a o R g yr)
 (J:bZAs a o R T g uu)
 (c8:0<= a-o-yy+R-g+zz)
 (r:bZF3 a o yy R g zz)
 (n3:0<= xr)
 (C:bZ2 yr uu zz)
 (q:0<= 1+yy+v-g)
 (K:bZFx yy v g zz)
 (c0:bZFv yy v g xr yr zz)
 (F:bZL k l s a d o z i b P)
 (d7:0<= 1-rA)
 (d2:0<= yy+v-g+rA)
 (e0:0<= 1-rB)
 (e1:0<= d)
 (j8:0<= -g)
 (n9:bZH H)
 (e9:0<= yy+g-rA)
 (q2:bZBH g g₁)
 (r9:bZk d g₁ P)
 (q4:bZr k o yy R g rA)
 (r7:bZY k o T g₁)
 (m4:bZIW a o T g₁ rB)
 (old62:bZAS k l s a d o z i b P R v yy)
 (score61:bZt k l s a d o z i b P R v yy)
 (score62:bZX k l s a d o z i b yy P R T v)
 (ud6:bZBY o d)
 (ubT:0<= 1-i)
 (ubU:0<= 1-b)
 (ub5:bZA1 k i m)
 (ubk:bZR e g₁ o d)
 (ubg:bZb e g₁ o d)
 (ucA:bZn s)
 (ucR:bZAO R g₁)
 (ub1:bZO b a k R)
 (ubb:bZQ a z)
 (pluspolar62:bZM o g m i a R)
 (plusrootb157:bZBF R T)
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 obtain q4|q4:=q4
 ·exact uDlf M j4 U a4 a0 j N d4 a9 Q w e2 b9 b0 b1 b3 a1 n x rowX63 p s3 L d6 a3 b8 I c b4 A b7 b2 B J c8 r n3 C q K c0 F d7 d2 e0 e1 j8 n9 e9 q2 q4 r7 m4 old62 score61 score62 ud6 ubT ubU ub5 ubk ubg ucA ucR ub1 ubb pluspolar62 plusrootb157 bad62
 ·exact uDlg M j4 U a4 a0 j N d4 a9 Q w e2 b9 b0 b1 b3 a1 n x rowX63 p s3 L d6 a3 b8 I c b4 A b7 B J c8 n3 C K F d2 e0 e1 j8 n9 e9 q2 r9 q4 r7 m4 old62 score61 score62 ud6 ubT ubU ub5 ucA pluspolar62 plusrootb157 bad62
set_option maxHeartbeats 14000000 in
theorem uDli {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (M:0<= i)
 (j4:0<= b)
 (U:0<= -i+e)
 (a4:0<= H)
 (a0:0<= a)
 (j:0<= a-z)
 (d1:0<= z)
 (N:0<= 1-z)
 (d4:0<= m)
 (a9:bZAT o g m)
 (Q:0<= k+2*i-m)
 (w:0<= -2*d+o)
 (e2:0<= 1+2*d-o)
 (b9:0<= 1-y)
 (b0:0<= g₁)
 (b1:bZBk a o i y)
 (b3:0<= g)
 (a1:0<= zd)
 (n:0<= yy)
 (x:0<= -d+P)
 (rowX63:0<= d+P)
 (p:0<= k+3*i+T)
 (s3:bZBl R e π₀)
 (L:bZAh T π₀)
 (d6:bZN a i m π₀ e)
 (a3:bZm l i m)
 (b8:bZAK a i R m)
 (I:bZd b m k i)
 (c:bZG s R zd T g₁)
 (b4:bZBD a d o i R e m g₁)
 (A:bZFm a d i e m g₁)
 (b7:bZj k a R H xr)
 (b2:bZl l a o R g yr)
 (B:bZh l a o R g yr)
 (J:bZAs a o R T g uu)
 (c8:0<= a-o-yy+R-g+zz)
 (r:bZF3 a o yy R g zz)
 (n3:bZ9 xr yr)
 (C:bZ2 yr uu zz)
 (q:0<= 1+yy+v-g)
 (K:bZFx yy v g zz)
 (c0:bZFv yy v g xr yr zz)
 (F:bZL k l s a d o z i b P)
 (d7:0<= 1-rA)
 (d2:0<= yy+v-g+rA)
 (e0:0<= 1-rB)
 (e1:0<= d)
 (j8:0<= -g)
 (n9:bZH H)
 (e9:0<= yy+g-rA)
 (q2:bZBH g g₁)
 (r9:bZk d g₁ P)
 (l9:bZCL k a z i)
 (q4:bZr k o yy R g rA)
 (r7:bZY k o T g₁)
 (m4:bZIW a o T g₁ rB)
 (old62:bZAS k l s a d o z i b P R v yy)
 (score61:bZt k l s a d o z i b P R v yy)
 (score62:bZX k l s a d o z i b yy P R T v)
 (ubc:bZC a e i m k z)
 (ud6:bZBY o d)
 (ubT:0<= 1-i)
 (ubU:0<= 1-b)
 (ub5:bZA1 k i m)
 (ubk:bZR e g₁ o d)
 (ubg:bZb e g₁ o d)
 (ucA:bZn s)
 (ucR:bZAO R g₁)
 (ub1:bZO b a k R)
 (ubb:bZQ a z)
 (pluspolar62:bZM o g m i a R)
 (plusrootb157:bZBF R T)
 (plusrootb158:bZBV R T)
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 obtain n3|n3:=n3
 ·exact uDle M j4 U a4 a0 j d1 N d4 a9 Q w e2 b9 b0 b1 b3 a1 n x rowX63 p s3 L d6 a3 b8 I c b4 A b7 b2 B J c8 r n3 C K c0 F d2 e0 e1 j8 n9 e9 q2 r9 l9 q4 r7 m4 old62 score61 score62 ubc ud6 ubT ubU ub5 ubk ubg ucA ucR ub1 ubb pluspolar62 plusrootb157 plusrootb158 bad62
 ·exact uDlh M j4 U a4 a0 j N d4 a9 Q w e2 b9 b0 b1 b3 a1 n x rowX63 p s3 L d6 a3 b8 I c b4 A b7 b2 B J c8 r n3 C q K c0 F d7 d2 e0 e1 j8 n9 e9 q2 r9 q4 r7 m4 old62 score61 score62 ud6 ubT ubU ub5 ubk ubg ucA ucR ub1 ubb pluspolar62 plusrootb157 bad62
set_option maxHeartbeats 14000000 in
theorem uDlj {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (M:0<= i)
 (j4:0<= b)
 (U:0<= -i+e)
 (a4:0<= H)
 (a0:0<= a)
 (j:0<= a-z)
 (d1:0<= z)
 (N:0<= 1-z)
 (d4:0<= m)
 (a9:bZAT o g m)
 (Q:0<= k+2*i-m)
 (w:0<= -2*d+o)
 (e2:0<= 1+2*d-o)
 (b9:0<= 1-y)
 (b0:0<= g₁)
 (b1:bZBk a o i y)
 (b3:0<= g)
 (a1:0<= zd)
 (n:0<= yy)
 (x:0<= -d+P)
 (rowX63:0<= d+P)
 (p:0<= k+3*i+T)
 (s3:bZBl R e π₀)
 (L:bZAh T π₀)
 (d6:bZN a i m π₀ e)
 (a3:bZm l i m)
 (b8:bZAK a i R m)
 (I:bZd b m k i)
 (c:bZG s R zd T g₁)
 (b4:bZBD a d o i R e m g₁)
 (A:bZFm a d i e m g₁)
 (b7:bZj k a R H xr)
 (b2:bZl l a o R g yr)
 (B:bZh l a o R g yr)
 (J:bZAs a o R T g uu)
 (c8:0<= a-o-yy+R-g+zz)
 (r:bZF3 a o yy R g zz)
 (n3:bZ9 xr yr)
 (C:bZ2 yr uu zz)
 (q:0<= 1+yy+v-g)
 (K:bZFx yy v g zz)
 (c0:bZFv yy v g xr yr zz)
 (F:bZL k l s a d o z i b P)
 (d7:0<= 1-rA)
 (d2:0<= yy+v-g+rA)
 (e0:0<= 1-rB)
 (e1:bZAB d)
 (j8:0<= -g)
 (n9:bZH H)
 (e9:0<= yy+g-rA)
 (q2:bZBH g g₁)
 (r9:bZk d g₁ P)
 (l9:bZCL k a z i)
 (q4:bZr k o yy R g rA)
 (r7:bZY k o T g₁)
 (m4:bZIW a o T g₁ rB)
 (old62:bZAS k l s a d o z i b P R v yy)
 (score61:bZt k l s a d o z i b P R v yy)
 (score62:bZX k l s a d o z i b yy P R T v)
 (ubc:bZC a e i m k z)
 (ud6:bZBY o d)
 (ubT:0<= 1-i)
 (ubU:0<= 1-b)
 (ub5:bZA1 k i m)
 (ubk:bZR e g₁ o d)
 (ubg:bZb e g₁ o d)
 (ucA:bZn s)
 (ucR:bZAO R g₁)
 (ub1:bZO b a k R)
 (ubb:bZQ a z)
 (pluspolar62:bZM o g m i a R)
 (plusrootb157:bZBF R T)
 (plusrootb158:bZBV R T)
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 obtain e1|e1:=e1
 ·linarith only[a9,d4,e1,e2,j8]
 ·exact uDli M j4 U a4 a0 j d1 N d4 a9 Q w e2 b9 b0 b1 b3 a1 n x rowX63 p s3 L d6 a3 b8 I c b4 A b7 b2 B J c8 r n3 C q K c0 F d7 d2 e0 e1 j8 n9 e9 q2 r9 l9 q4 r7 m4 old62 score61 score62 ubc ud6 ubT ubU ub5 ubk ubg ucA ucR ub1 ubb pluspolar62 plusrootb157 plusrootb158 bad62
private def bKB:=tree85 jP (fun i=>[jGUF,jGUG,jGUH,jGUI,jGou,jGov].getD i jGUF) (fun i=>[(wA),(wBR),(wU4),(wXE),((fun t=>jD (t%268435456) (t >>> 28))),(wJ),(wE),(wCr),(wFb),(wCd),(wM),(wOF),(wAc),(wAW),(wEC),(wAb),(wC),(wAO),(wEn),(wGr),(wAi),(wAz),(wDL),(wEi),(wZ),(wA0),(waQ)].getD i (wA)) (wA) 7 3 5
set_option maxHeartbeats 14000000 in
theorem uDlk {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (M:0<= i)
 (j4:0<= b)
 (U:0<= -i+e)
 (d0:0<= 1-e)
 (a4:0<= H)
 (a0:0<= a)
 (j:0<= a-z)
 (d1:0<= z)
 (N:0<= 1-z)
 (d4:0<= m)
 (a9:bZAT o g m)
 (Q:0<= k+2*i-m)
 (w:0<= -2*d+o)
 (e2:0<= 1+2*d-o)
 (b9:0<= 1-y)
 (b0:0<= g₁)
 (b1:bZBk a o i y)
 (a1:0<= zd)
 (n:0<= yy)
 (x:0<= -d+P)
 (rowX63:0<= d+P)
 (p:0<= k+3*i+T)
 (s3:bZBl R e π₀)
 (L:bZAh T π₀)
 (d6:bZN a i m π₀ e)
 (a3:bZm l i m)
 (b8:bZAK a i R m)
 (I:bZd b m k i)
 (c:bZG s R zd T g₁)
 (b4:bZBD a d o i R e m g₁)
 (A:bZFm a d i e m g₁)
 (b7:bZj k a R H xr)
 (b2:bZl l a o R g yr)
 (B:bZh l a o R g yr)
 (J:bZAs a o R T g uu)
 (c8:0<= a-o-yy+R-g+zz)
 (r:bZF3 a o yy R g zz)
 (n3:bZ9 xr yr)
 (C:bZ2 yr uu zz)
 (q:0<= 1+yy+v-g)
 (K:bZFx yy v g zz)
 (c0:bZFv yy v g xr yr zz)
 (F:bZL k l s a d o z i b P)
 (d7:0<= 1-rA)
 (d2:0<= yy+v-g+rA)
 (e0:0<= 1-rB)
 (e1:bZAB d)
 (j8:0<= -1+g)
 (e9:0<= yy+g-rA)
 (q2:bZBH g g₁)
 (r9:0<= -d+2*g₁-P)
 (l9:bZCL k a z i)
 (q4:bZr k o yy R g rA)
 (r7:bZLW k o T g₁)
 (m4:bZIW a o T g₁ rB)
 (old62:bZAS k l s a d o z i b P R v yy)
 (score61:bZt k l s a d o z i b P R v yy)
 (score62:bZX k l s a d o z i b yy P R T v)
 (ubc:bZC a e i m k z)
 (ud6:bZBY o d)
 (ubT:0<= 1-i)
 (ubU:0<= 1-b)
 (ub5:bZA1 k i m)
 (ubk:bZR e g₁ o d)
 (ucA:0<= (s)-(1))
 (ubZ:bZi P d g g₁)
 (ucR:bZOI R g₁)
 (ub1:bZO b a k R)
 (pluspolar62:bZM o g m i a R)
 (plusrootb157:bZBF R T)
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (ebc k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB)
   jFE
  (bKB 0x707061146c6d04dc03bb7878994acf1220010e2235cc6426406cf2f8e4bcd700e8dff2af049dd6c2f1aae018e25eb964d01ae0da02c17625a10281a0e84bac5303687f70e8381f4d824fe9c1ad168c0839ec5a407cc0de7fd3843009e3c1260ba2e417c487821e51f123ce652072f0d826047c5615809742fcfef1164489375e3f81ef47e75f3200c78a97f10e8e8e8acf22b0198e45621d0abc48301043360c4038d3157883e0a58ce6e12af37bf9909546e94e0c992706bb62a5bb4700ff4484c74483e108fb81b1a25943052fc8311da74f3406effb12c649a9eddd3b30d45280c789b5f2d384af0571b80e2b926048ce5905ee85094acb3d18586fbd22398e6ab6cd3bf048a4031e24d3d44007ff0e44f1634598b0c9578782a31384e058cd4ef2fe1bae871f124764027d66027fdc2853c031c519fcc33cfda494d7fe8925428829222885016040597f0683a5490f583d6049bd09a670e517f0de79a9c2a6279b81af405cda1c0e7a4fe018f1ba5e21d1d171d1f9a189f9f92b7a62c747f829e610b97e01a8711ffac97c17e053f85884defd6bc41e0a47a9fc271fa65f817c2f860558f87e862c5e0261c4e7a6b0220499c89ac13e09898183e9f127f27d823c368f0eb8defe4424f66bd153c2a5f4fee03b6c517f724f91492504921ea0350873d2a83481cc68b88c3fe0282cc184bdcdefea0514624b2ba5ef5c0317b145dcb9d7804d8320b3109b12262c3e8e9206fbc37f8231bcfda15a0c0e426d77a38bf0426f673822160e4628ba0e98961c069c160a8de7ec2b192d6e8c18f580d59cf24d9278053a0a717841fbc8177c41f8497092e06dc4618fe1a7c2437bf7576f8d3e3260485fa8b422051294b9c2bd2014d1168caf09612c089a7037dc10f37bf4382be497b3ca077e6333440c789cae2cfb396177a169bc0c7e13bca1601fddf8372fb93bcde7e8c2baabb049d2b677818e02487242593be30d941b31379fe370e18c02a9f18a1665dc08c1cb4ce10cb845f62f80ce68bb230b6c193468716fb9bee75828f31b3440c701243951349df12a6e2b12e309420cc29e489e420cca332c313068e848a780bfb018a04f255462b3d66f3f2739a505c332e8d8fc68a7e05e4780441c62c399010b06d80000d049261a230707e8e0b447c0bcfe30d0d0d0d0d0d84507190110c061bb05982547844301a5e60d7c4a5c7aa53c260425e8e1e9e6e029ee11a720fd43fa175057a69cdf70df19f80fe09c04725e023c3f669c0c701443981689d250bad2ed1f65007f33989c03f9f200812fec245247fc10ca9e703bbe09bff607387e3e60d7c4a5c1ea49e130212f470f4f37029ee126e43f53fd3350af53737dc6f8f780fe13808e97808f3fb4dc0c71405d2509835f12970d8a926f27011c2270420047111c323024854508e242a8154794f9453c29c49befe2889a2f9723748a8f19c4e0590f49438f510c0303c1c64000c0e5b)
  ⟨⟨⟨⟨⟨⟨M,j4⟩,⟨U,d0⟩⟩,⟨⟨a4,a0⟩,⟨j,d1⟩⟩⟩,⟨⟨⟨N,d4⟩,⟨a9,Q⟩⟩,⟨⟨w,e2⟩,⟨b9,⟨b0,b1⟩⟩⟩⟩⟩,⟨⟨⟨⟨a1,n⟩,⟨x,rowX63⟩⟩,⟨⟨p,s3⟩,⟨L,⟨d6,a3⟩⟩⟩⟩,⟨⟨⟨b8,I⟩,⟨c,b4⟩⟩,⟨⟨A,b7⟩,⟨b2,⟨B,J⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨c8,r⟩,⟨n3,C⟩⟩,⟨⟨q,K⟩,⟨c0,⟨F,d7⟩⟩⟩⟩,⟨⟨⟨d2,e0⟩,⟨e1,j8⟩⟩,⟨⟨e9,q2⟩,⟨r9,⟨l9,q4⟩⟩⟩⟩⟩,⟨⟨⟨⟨r7,m4⟩,⟨old62,score61⟩⟩,⟨⟨score62,ubc⟩,⟨ud6,⟨ubT,ubU⟩⟩⟩⟩,⟨⟨⟨ub5,ubk⟩,⟨ucA,ubZ⟩⟩,⟨⟨ucR,ub1⟩,⟨pluspolar62,⟨plusrootb157,bad62⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
private def bKC:=tree85 jP (fun i=>[jGMD,jGME,jGow,jGox].getD i jGMD) (fun i=>[((fun t=>jD (t%268435456) (t >>> 28))),(wD7),(wAD),(wBH),(wDr),(wIE),(wAG),(wCj),(wIk),(wAA),(wIw),(wAQ),(wZs),(wEl),(wDX),(wZ),(wPM),(wB6),(wQz),(wAZ),(wEK),(wDf),(wBM),(wK),(wFk)].getD i ((fun t=>jD (t%268435456) (t >>> 28)))) ((fun t=>jD (t%268435456) (t >>> 28))) 6 2 5
set_option maxHeartbeats 14000000 in
theorem uDll {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (M:0<= i)
 (j4:0<= b)
 (U:0<= -i+e)
 (d0:0<= 1-e)
 (a4:0<= H)
 (a0:0<= a)
 (j:0<= a-z)
 (d1:0<= z)
 (N:0<= 1-z)
 (d4:0<= m)
 (a9:bZAT o g m)
 (Q:0<= k+2*i-m)
 (w:0<= -2*d+o)
 (e2:0<= 1+2*d-o)
 (b9:0<= 1-y)
 (b0:0<= g₁)
 (b1:bZBk a o i y)
 (a1:0<= zd)
 (n:0<= yy)
 (x:0<= -d+P)
 (rowX63:0<= d+P)
 (p:0<= k+3*i+T)
 (s3:bZBl R e π₀)
 (L:bZAh T π₀)
 (d6:bZN a i m π₀ e)
 (a3:bZm l i m)
 (b8:bZAK a i R m)
 (I:bZd b m k i)
 (c:bZG s R zd T g₁)
 (b4:bZBD a d o i R e m g₁)
 (A:bZFm a d i e m g₁)
 (b7:bZj k a R H xr)
 (b2:bZl l a o R g yr)
 (B:bZh l a o R g yr)
 (J:bZAs a o R T g uu)
 (c8:0<= a-o-yy+R-g+zz)
 (r:bZF3 a o yy R g zz)
 (n3:bZ9 xr yr)
 (C:bZ2 yr uu zz)
 (q:0<= 1+yy+v-g)
 (K:bZFx yy v g zz)
 (c0:bZFv yy v g xr yr zz)
 (F:bZL k l s a d o z i b P)
 (d7:0<= 1-rA)
 (d2:0<= yy+v-g+rA)
 (e0:0<= 1-rB)
 (e1:bZAB d)
 (j8:0<= -1+g)
 (e9:0<= yy+g-rA)
 (q2:bZBH g g₁)
 (r9:0<= -d+2*g₁-P)
 (l9:bZCL k a z i)
 (q4:bZr k o yy R g rA)
 (r7:bZY k o T g₁)
 (m4:bZIW a o T g₁ rB)
 (old62:bZAS k l s a d o z i b P R v yy)
 (score61:bZt k l s a d o z i b P R v yy)
 (score62:bZX k l s a d o z i b yy P R T v)
 (ubc:bZC a e i m k z)
 (ud6:bZBY o d)
 (ubT:0<= 1-i)
 (ubU:0<= 1-b)
 (ub5:bZA1 k i m)
 (ubk:bZR e g₁ o d)
 (ucA:0<= (s)-(1))
 (ubZ:bZi P d g g₁)
 (ucR:bZOI R g₁)
 (ub1:bZO b a k R)
 (ubb:bZQ a z)
 (pluspolar62:bZM o g m i a R)
 (plusrootb157:bZBF R T)
 (plusrootb158:bZBV R T)
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 obtain r7|r7:=r7
 ·exact uDlk M j4 U d0 a4 a0 j d1 N d4 a9 Q w e2 b9 b0 b1 a1 n x rowX63 p s3 L d6 a3 b8 I c b4 A b7 b2 B J c8 r n3 C q K c0 F d7 d2 e0 e1 j8 e9 q2 r9 l9 q4 r7 m4 old62 score61 score62 ubc ud6 ubT ubU ub5 ubk ucA ubZ ucR ub1 pluspolar62 plusrootb157 bad62
 ·exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
    (ebc k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB)
   jFF
    (bKC 0xa8baf366dd1389b90b8279c2d5cb58237de302c5c437c6cfc4d8655c3a3c2303474e2fdaffb8f8c65c47c7b5fbe34684cd5c39453417c99432413348f945180703470aca1e8707e538f331f473704fe2336e228bbe464fa08c48d112a1c2fce043407fef889b8495fab468d1285c03fe9a6f8cef8f71a92a00c27253e7ac4947fc2fbc4848bd9381e4fc218ef947b8efcd3f035e48005fc55bf4f21d9e89c72a867e437806e3a81df9653f4b784d1f150a9c3f8b8c7a427b81345806737a604e0cb01af1515d1a264296031e4a98b2e0a6b147908dc39c0de71988e0ff2c33b123c04fe68f479580d42975c4bb7f9193e823123444a870bf3810d15fe137086bd7e01fd4c514fbde22ff809e1ea6269665d0bfe5ac1ac0fef838fb7dfc1fb270fcbbe14af68d7d719c0c798fc047e8c4d02fc06a0e586b0739363825414973d7376024c18e715718c04644e02a04c18498e1fca86bae47a7ccef8074c44d71369cc4abc68c07e4edb9c79a241ac0e308786fb98b834c1ac385fa7c1f4375d83d1de1d65c469fea68580c203f07f603ecc3f603b9d3822f0ce0a04e042730d18335b389f2f19004c7d5c6747b1325e446905050e16a9540ed15b8b61b3cc550e8c77b38bf6bb3cf1e3ec368f4bbc8e2703b8b2007b7a17c9662471d192804e743d669eeb781bf0d61c5b36ed116b04cd140d0b6607d206670a6700f44d9f3091964ebc89c2c65a39d0fed49cf57b01aa5901341f8309801335393fee618b826fed1a2b35d1473887382d39e00208c988707dd83d03d279b8593846f9c7fd641779fbb069f1193b894eed9a8c54e1270089e3c222212a146f5c970a230f91c7fc634711279d1bc129c4446e21b79a027eeb7078077880940873678f87d2fb10e00f92d20dcc71ff8073b3c754002f884ce2d9b3b50b58cb5501a4f8c6660a6724ce03d0047b6a1476357d2548ed526d47385be343c9ef7b6da805f80d59c98ae0fc2474d5e3c78f1e3591850f443c1c3c141c7c6c02983ba53d07642353b9c5f0c9acc84f42f521c53ccee05fc040d2604e079c8617508bc4a0f1f8dc052a22554d745522355538be426c25eaf299c6b9aa817f1057e3991ef91f147c0434de421418ac486b4bd3a1facad6545f9c5f7784a614e494e545cf52f3c5e9cd0d605fc56575f1e3c78f1b633df3170fa8a0497c28d08ef8888361c10c0862ad14ef9c5f9010f5060988afc3e9161c677ee26a7cdb45c6c250149f14344e62110e980e407228011695cce2fdc42c219014dc1f51a6373b88c8e2cc8df6f1de3bc6b83e2d2231e378a6b8020044764847a98f38be35cd20936a9ca26e26b998f02fe281fafaf43664931c551383c424e0080238d1c6460922a288e252a3d0f960e24e27cf095029a3a506bba8a8f338902fe2b9baad052e023a39d291a7d68810fd90fd887c1c36b6937f67e1c69869939c5176eb7f4e273d0a97180e813e9db011ff0edbfa05f8cc5e8cde12357007c3ca621e820fbe45b10b8ccce37d4c5cf3f2f237f61b13df3494c290254afbe42847dc1f72ce45e409105e4e08d02344dc65562f90727e02f76e57df8f273f200bf8aa3e266962ee16e02a70e198a2041e3c0e00e02280cd88ab1e8e1314380e3fce3e71e3316e230b8b66c48a7220297109b24e61b0581fc6000171a99a39d5fffe53037e19878931a991ed994bb16c0a709fa804a3604fe04fe097e227e80aa2346767e63f946c0df80b2a490980e253)
    ⟨⟨⟨⟨⟨⟨M,j4⟩,⟨U,d0⟩⟩,⟨⟨a4,a0⟩,⟨j,d1⟩⟩⟩,⟨⟨⟨N,d4⟩,⟨a9,Q⟩⟩,⟨⟨w,e2⟩,⟨b9,b1⟩⟩⟩⟩,⟨⟨⟨⟨a1,n⟩,⟨x,rowX63⟩⟩,⟨⟨p,s3⟩,⟨L,d6⟩⟩⟩,⟨⟨⟨a3,b8⟩,⟨I,c⟩⟩,⟨⟨b4,A⟩,⟨b7,b2⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨B,J⟩,⟨c8,r⟩⟩,⟨⟨n3,C⟩,⟨q,c0⟩⟩⟩,⟨⟨⟨F,d2⟩,⟨e1,j8⟩⟩,⟨⟨e9,q2⟩,⟨r9,l9⟩⟩⟩⟩,⟨⟨⟨⟨r7,old62⟩,⟨score61,score62⟩⟩,⟨⟨ubc,ud6⟩,⟨ubT,ubU⟩⟩⟩,⟨⟨⟨ub5,ucA⟩,⟨ubZ,ucR⟩⟩,⟨⟨ub1,ubb⟩,⟨pluspolar62,⟨plusrootb158,bad62⟩⟩⟩⟩⟩⟩⟩
    (by decide +kernel)
private def bKD:=tree85 jP (fun i=>[jGUJ,jGUK].getD i jGUJ) (fun i=>[(wAY),(wFL),(wM5),(wFa),(wAQ),(wC2),(wCe),(wV),(wTE),(wDv),(wBH),(wAa),(wAK),(wMV),(wEs),(wTk),(wBV),(waZ),(wDb),(wF2),(wAD),(wDD),(wOT),(wC),(wE2),(wA),(wCO),(wM),(wCM),(wS),(wJ),(wE),(wZs),(wAX),(wBI),(wHs),(wBm),(wAN),(wAw)].getD i (wAY)) (wAY) 6 1 6
set_option maxHeartbeats 14000000 in
theorem uDlm {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (M:0<= i)
 (j4:0<= b)
 (U:0<= -i+e)
 (d0:0<= 1-e)
 (a4:0<= H)
 (a0:0<= a)
 (j:0<= a-z)
 (d1:0<= z)
 (N:0<= 1-z)
 (d4:0<= m)
 (a9:bZAT o g m)
 (Q:0<= k+2*i-m)
 (w:0<= -2*d+o)
 (e2:0<= 1+2*d-o)
 (b9:0<= 1-y)
 (b0:0<= g₁)
 (b1:bZBk a o i y)
 (a1:0<= zd)
 (n:0<= yy)
 (x:0<= -d+P)
 (rowX63:0<= d+P)
 (p:0<= k+3*i+T)
 (s3:bZBl R e π₀)
 (L:bZAh T π₀)
 (d6:bZN a i m π₀ e)
 (a3:bZm l i m)
 (b8:bZAK a i R m)
 (I:bZd b m k i)
 (c:bZG s R zd T g₁)
 (b4:bZBD a d o i R e m g₁)
 (A:bZFm a d i e m g₁)
 (b7:bZj k a R H xr)
 (b2:bZl l a o R g yr)
 (B:bZh l a o R g yr)
 (J:bZAs a o R T g uu)
 (c8:0<= a-o-yy+R-g+zz)
 (r:bZF3 a o yy R g zz)
 (n3:bZ9 xr yr)
 (C:bZ2 yr uu zz)
 (q:0<= 1+yy+v-g)
 (K:bZFx yy v g zz)
 (c0:bZFv yy v g xr yr zz)
 (F:bZL k l s a d o z i b P)
 (d7:0<= 1-rA)
 (d2:0<= yy+v-g+rA)
 (e0:0<= 1-rB)
 (e1:bZAB d)
 (j8:0<= -1+g)
 (e9:0<= yy+g-rA)
 (q2:bZBH g g₁)
 (r9:0<= -d+2*g₁-P)
 (l9:bZCL k a z i)
 (q4:bZr k o yy R g rA)
 (r7:bZY k o T g₁)
 (m4:bZIW a o T g₁ rB)
 (old62:bZAS k l s a d o z i b P R v yy)
 (score61:bZt k l s a d o z i b P R v yy)
 (score62:bZX k l s a d o z i b yy P R T v)
 (ubc:bZC a e i m k z)
 (ud6:bZBY o d)
 (ubT:0<= 1-i)
 (ubU:0<= 1-b)
 (ub5:bZA1 k i m)
 (ubk:bZR e g₁ o d)
 (ucA:0<= (s)-(1))
 (ubZ:bZi P d g g₁)
 (ucR:bZAO R g₁)
 (ub1:bZO b a k R)
 (ubb:bZQ a z)
 (pluspolar62:bZM o g m i a R)
 (plusrootb157:bZBF R T)
 (plusrootb158:bZBV R T)
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 obtain ucR|ucR:=ucR
 ·exact uDll M j4 U d0 a4 a0 j d1 N d4 a9 Q w e2 b9 b0 b1 a1 n x rowX63 p s3 L d6 a3 b8 I c b4 A b7 b2 B J c8 r n3 C q K c0 F d7 d2 e0 e1 j8 e9 q2 r9 l9 q4 r7 m4 old62 score61 score62 ubc ud6 ubT ubU ub5 ubk ucA ubZ ucR ub1 ubb pluspolar62 plusrootb157 plusrootb158 bad62
 ·exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
    (ebc k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB)
   jFG
    (jP 42 (bKD 0x80c18489d6868466100a56300216056b522a822a00fe6e83b1d54633540481ac26d477fea803fbbe06389c9fd8a172e2b9041e243753b52d8b9d5f2005108e4f9c13af07b0bd905de4e6f023982a8e4f87af9c047e75e0aff211c814f1692f4710bf0a4f37ca9c04c26037c0b9c0f82f81f82c786f094f06206a393f7cb7d1b9c047898504a43f2e45241c19427ac800deb40b23e24b265805865e453b7e2190b1583580342b978c35053b38fc65a8e802f8a5c08fc85b29d814e321fe8be2301dfa7360cf1119bc51a07cdb180ba660887671ba15c02ff011fbd91029c413b8a1797744603bf4e6c19168c4139c51a03e56c8ba330071f94ae017f808fe7600538866f50b972bb089e9daf380f97382d806ff9005211cc8cf87b17b4177a73782398551c9e1e03be33e15fe84720538a68fbc42fc293cdf2a70130980df02e703e0be07e0b1e1bc253c1881a8e4fdf2cbf8dce023c4c282521f9722920e0ca13d64006f5a0591f125932c02c32f229dbf10c858ac1ac01a15cbc61a829d9c7e32d474017c706047e42d94ec0a7190fea2f88c077e9cd833c4466f14681f36c602e998221d9c6e85700bebc08fdec8814e211dc50bcbba2301dfa7360c8b46209ce28d01f2b645d198038fca5700be5e047f3b0029c4437960c3b28e9b0642f431383c4e4f497859c830ee7e660b0d3810094e2fd8fc057cbde3cc8053c4033ac4979d70dd1811f701b1d206fe75792d012e0fb81202e1c5fa5c77abb8fa71a4a0845f5cb94d8a704bc485115c32f0834f87030cf881c0ca86e72f00443b8e18805a0717c96033f873dcb853f9620053c572bc804f8cf5535cea2404e93890e0d14d5d157c189688666848281874717a6035c8700fe0b077a740538a24fd96bb03e66f21fd97c05ee82b7767a0fc69e0813538bec68f82be17de3e1c48053c3f23d8c183008c180964e13424b358d61298513037328908d10c82c389e50187e2e403fca6eef0e00bf8903fb569422d3e3e14e04de06eba934e54c48e27b04199582804b4efbc1194014f0f85e65ba25ff0e884640ce4670cb805c2663000dd88654d207ea2a8c2ec717ccd57948a00f16e5cf51c134576029e2c8ded5a508b4f8f853813781baea4d395312389ec1066560a03ad3bef04650053c3e17936caa1b0806c7612b0a3906ac60686242cfa0438bea03690d95bd18149100a788027f2d8245290904e30484440bce379c34d814d3a021a4bba1fcc2104e81a01820238be7981571ed602bf4d9f3361558901014f1903f3d1a2c4994201a31a004ae141cc0826cc264e372035e803fcde014e1b85c9f9fe2600807e4478a1c88fcf23c26f0984e2e10de0f159c221881e12381817119c7e3abe8f937bd9c0c789207239) (bKD 0x60c3a6c444642130085842820e19d2938180a61838bf2232ab4718f80c66ea244799ca1934ca0b66c019f8b6211c855021c1a3040010e2fd0e327af68f1c70504197d625e82981d9023a2b980a1227300b4e0205ec14754c205760b9b9c7fbd860e5b6cc61546f6a0992724a060e021610f0a841c308f29f1a00b0d338ff8f4f18f80be3ea3331be09ad39bff58ca023175cb9598745e61f30169bf000416b08383eec0f417a2177173701af06f1ccf913d7bb046b16b504987d3404bdc00fdc1e01be2025021cd9e3e5f4bea43d25841998e67f00d7678ea8005310a0f99f68d13b870e1c3870c1a830c6a870031fec0e60651890e006bdd6665c8b44e01c5380f00e41c6183e32d69fba9ce3b8d6b391ec0fb03df657b9d6dfb9ad6053c4c77e374233a9f486bc01ee72cdf88b4de33c1792f1ae0f86489114b7d5191dc6889c8fb0738145bbce4db5be688814f121be6645dbc6f0095418c47d130abea791a0cfa723e23581337f394dabe67d029e1f35f1921c0066798de8218084819d5f85f73c02ec7c508688540257e2b67bfa75b99ad0e69ccdc80e6b3e4aaa838fbd8402808ec48bbb88f399cce43dc813e567bdedaaa814e2a2def6d355f63ef60e013fec3ec8b02d4b6c51ca11c3e8be84f8a039b73db1cde80a04f9f7e8477b6029c5157899858bb87b80a9a38662881078f0380b808a033612ac5a380c5060399f38f5c78cc5a08ca7229))
    ⟨⟨⟨⟨⟨M,⟨U,a4⟩⟩,⟨⟨a0,j⟩,⟨N,d4⟩⟩⟩,⟨⟨⟨Q,w⟩,⟨e2,b9⟩⟩,⟨⟨b0,b1⟩,⟨a1,n⟩⟩⟩⟩,⟨⟨⟨x,⟨rowX63,p⟩⟩,⟨⟨s3,L⟩,⟨d6,a3⟩⟩⟩,⟨⟨⟨b8,I⟩,⟨c,b7⟩⟩,⟨⟨b2,B⟩,⟨J,c8⟩⟩⟩⟩⟩,⟨⟨⟨⟨r,⟨n3,C⟩⟩,⟨⟨q,K⟩,⟨c0,F⟩⟩⟩,⟨⟨⟨d2,e0⟩,⟨e1,j8⟩⟩,⟨⟨e9,q2⟩,⟨r9,l9⟩⟩⟩⟩,⟨⟨⟨⟨r7,m4⟩,⟨score61,ubc⟩⟩,⟨⟨ubT,ubU⟩,⟨ub5,ubk⟩⟩⟩,⟨⟨⟨ucA,ubZ⟩,⟨ucR,ub1⟩⟩,⟨⟨ubb,pluspolar62⟩,⟨plusrootb157,bad62⟩⟩⟩⟩⟩⟩
    (by decide +kernel)
private def bKE:=tree85 jP (fun _=>(wA 0)) (fun i=>[(wA),((fun t=>jD (t%268435456) (t >>> 28))),(wXh),(wIg),(wBk),(wHA),(wAB),(wHi),(wTa),(wac),(wDY),(wAf),(wA1),(wAL),(wEQ),(wAG),(wAz),(wAC),(wRc),(wV),(wHV),(wCC),(wLd),(wAS),(wQa),(wT),(wW),(wAK),(wAd),(wA3),(wIa),(wDM),(wBL),(wAU)].getD i (wA)) (wA) 7 1 6
set_option maxHeartbeats 14000000 in
theorem uDln {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (M:0<= i)
 (j4:0<= b)
 (U:0<= -i+e)
 (d0:0<= 1-e)
 (a4:0<= H)
 (a0:0<= a)
 (j:0<= a-z)
 (d1:0<= z)
 (N:0<= 1-z)
 (d4:0<= m)
 (a9:bZAT o g m)
 (Q:0<= k+2*i-m)
 (w:0<= -2*d+o)
 (e2:0<= 1+2*d-o)
 (b9:0<= 1-y)
 (b0:0<= g₁)
 (b1:bZBk a o i y)
 (a1:0<= zd)
 (n:0<= yy)
 (x:0<= -d+P)
 (rowX63:0<= d+P)
 (p:0<= k+3*i+T)
 (s3:bZBl R e π₀)
 (L:bZAh T π₀)
 (d6:bZN a i m π₀ e)
 (a3:bZm l i m)
 (b8:bZAK a i R m)
 (I:bZd b m k i)
 (c:bZG s R zd T g₁)
 (b4:bZBD a d o i R e m g₁)
 (A:bZFm a d i e m g₁)
 (b7:bZj k a R H xr)
 (b2:bZl l a o R g yr)
 (B:bZh l a o R g yr)
 (J:bZAs a o R T g uu)
 (c8:0<= a-o-yy+R-g+zz)
 (r:bZF3 a o yy R g zz)
 (n3:bZ9 xr yr)
 (C:bZ2 yr uu zz)
 (q:0<= 1+yy+v-g)
 (K:bZFx yy v g zz)
 (c0:bZFv yy v g xr yr zz)
 (F:bZL k l s a d o z i b P)
 (d7:0<= 1-rA)
 (d2:0<= yy+v-g+rA)
 (e0:0<= 1-rB)
 (e1:bZAB d)
 (j8:0<= -1+g)
 (n9:bZH H)
 (e9:0<= yy+g-rA)
 (q2:bZBH g g₁)
 (r9:bZk d g₁ P)
 (l9:bZCL k a z i)
 (q4:bZr k o yy R g rA)
 (r7:bZY k o T g₁)
 (m4:bZIW a o T g₁ rB)
 (old62:bZAS k l s a d o z i b P R v yy)
 (score61:bZt k l s a d o z i b P R v yy)
 (score62:bZX k l s a d o z i b yy P R T v)
 (ubc:bZC a e i m k z)
 (ud6:bZBY o d)
 (ubT:0<= 1-i)
 (ubU:0<= 1-b)
 (ub5:bZA1 k i m)
 (ubk:bZR e g₁ o d)
 (ubg:bZb e g₁ o d)
 (ucA:0<= (s)-(1))
 (ubZ:bZi P d g g₁)
 (ucR:bZAO R g₁)
 (ub1:bZO b a k R)
 (ubb:bZQ a z)
 (pluspolar62:bZM o g m i a R)
 (plusrootb157:bZBF R T)
 (plusrootb158:bZBV R T)
 (plusrootb160:bZDM R T)
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 obtain r9|r9:=r9
 ·exact uDlm M j4 U d0 a4 a0 j d1 N d4 a9 Q w e2 b9 b0 b1 a1 n x rowX63 p s3 L d6 a3 b8 I c b4 A b7 b2 B J c8 r n3 C q K c0 F d7 d2 e0 e1 j8 e9 q2 r9 l9 q4 r7 m4 old62 score61 score62 ubc ud6 ubT ubU ub5 ubk ucA ubZ ucR ub1 ubb pluspolar62 plusrootb157 plusrootb158 bad62
 ·exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
    (ebc k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB)
   jFH
    (bKE 0x1a1a31240e24e08100a85d8a715da3b85d8cd0c40d678f717c09c1f11cc116a1ca39de6d9dd2d340d78948f2c8032327e7ac970d618a224190b6161aca5131926380581928a04502703f01780c796e61e0fd228816f1213e225074407a30111e151a10a5c3f42fc2b4e07cd86308d3ac19448ec1bc3d5a5ac4060170c1a20c63e31f0a1f0874ed0a0c7a6141e6c61330f371da0fb0e07a180d7a1f9b8e14fcb6805bc59838d2b2cc431a78cc2303c8f0dc0309cfc37ca30d38b38f02c1bff3ba1f2e9cf0e72e00b788eff7e64826e6e6e7a1fe892a4c84c049c7863a708905227c4b9c0f1a2949a0d272dc08819f0e5eef8981448110c49010b8e1311c440780521a06c703f4027018b49492df41c3bd789329884c10363cb0b158781c0290a90f1c0f913993b289a5b808e43673c03fd84e5623909c246e789172b8d84a628a3e381f40d312baa89e5bc08c0cf87edf7a4eac4e80e0d02bc1f82b10a1f81a02fa38b381fa02b150c8837a4d383413d60f9ae2004bd7546459858380bc856e3195113947e0de4e7e703d2a2595ee8435673f705097202de2533cc04bcf1a3d0f21e1dc0984701e698d39da6398560a14df78e98ba12051e6e96f84629805bc4a5f8a03beb93b03a30cae060e0b81717e19c718df61009c66fbf70d2745a22ded34f0d44e00b7894bf44a2834c1a9c54c8e20582e8b04d17083401a00cc06d11eb6df7fac1206a5378938b836321258ee01ffb89f2ee47c9b81b1a231425076e2f94315e3a78dc158703eb626ddd3bf04791402de24afdd9d89e6c983826c18587829c04d3038c03d24c2834c30274e07f0cfd93a778118a58030966047078cff08c5f0dc0709c14f013a601c70580e21b8dc1f069c300949c0fd86df64f4ef811c50b092b76e6e6e7a8441f511506a80684a825982c2e5d04601a113e123c8b83000bc849b0ba37bf0c264726e459a5f7014391495e53e810c05306800c08a0ca07b01d08522e60345a477d85d0631bdf801120922c69764d3c1ab22629fb002e98ee3d19c67098c30b95a2825f430460a7890458381ea0e8a41025e6398285c067c484f99e6e4e0f04dc1c2e1f053c04e93d10f94fc7de160d38fdce07f87123c7927a77c08e23db09297601fe988f1a3c5311e43c3b81308e03cd33130afc730ac1b86ffc7445d56f9ba5be118a6016f1310e5807fa62bc738531de3bc2778769395abf1bc7739bee77f9bff5c098e393c7d657c3be69f035c8e502de2a1bd7b038ab8bf8caf8d7087395f0ae3782c0c62046164e24bc7ef8f90b0b37ff4bf9c3e15f991e06bc4f4790960400010c627068f18c439070fe06c219eb37c1602af1479d64fb1cefa59fa6527580b7894878048274967a908a7ca4239f25d86b464c30c1d4d895b8a281efc1140a247513478a68e0f90ff165e15bcc5f81af15cfeace9009e8c1465cf8b2e9cd835c7be6f3d48306670fb5520239302df781ae1c9dcb1f8b49af17aaf21de1d8cf2b01d9c6f096097c0b01e4fc4fb8f01106ffc9f029f50fc3be69f36005bc4f37dd26bd540af8400678540000af0ef04ef87749d0e3b4aee37c8d44fbc4e8e0fae027698bc3bf34fcce80b78ac674299541c8e0c6321871c3860c082944aa200fde02028962f23b2670fd0cb8e83729f9a0d3c1cd12816f14cbef804fbe40c8b8ad667c4b8a3e87cc780f5726a75f41e80f3495b28c450cbf3a5dc2e4b021e0b81ae2815f58c9210b84222895ce1a62c06d419dac8a071f383621c6dc362383f1abb8ed6573e84427b1199b4887821ee40f7062586002110c8081a3cc1d83d8448613cb09138621c626673be87768f3d09a47562c32322166c9444f83e313c60334c13842600dc113c63afac09d053a457ee1519c241f9cef914e5a7a15f582a27113c7616c7e8b3af440d9d03f9b8fcae3f4f9bc1e2f30c28dabe9f5f5d4e65d59d0e31e89f021fa787e28da816e028a7302b83c74be0fc4f9a40e611747bf0100b8040bca12074f0b3c2e939df2a94af0df811e22ed8451bba2d79d52da0cc39940089f1cd63382e3808100ee527c050363a5fa7e5358c9fb07a2f46933de5c8c723e15c8bac9511c6a09733f3d51d1ccac99c7f8df0b31bce95c79e6b9816f11c4f491b231d3ea98298813017931a380d88d8f451c7fa58e3fb1377a78473602de1f87f36d243c21ee81ee18b0310c020440e71e61e87d122588db9c43890b889b9c5f23303ff1e6640e05bc510b8b19e9036d69809f4c451322e08f24784bc8a745308e8f03ec8e043a2e06b80911c98880f834c780180e53)
    ⟨⟨⟨⟨⟨⟨M,j4⟩,⟨U,d0⟩⟩,⟨⟨a4,a0⟩,⟨j,d1⟩⟩⟩,⟨⟨⟨N,d4⟩,⟨Q,w⟩⟩,⟨⟨e2,b9⟩,⟨b0,⟨b1,a1⟩⟩⟩⟩⟩,⟨⟨⟨⟨n,x⟩,⟨p,s3⟩⟩,⟨⟨L,d6⟩,⟨a3,b8⟩⟩⟩,⟨⟨⟨I,c⟩,⟨b4,A⟩⟩,⟨⟨b7,b2⟩,⟨B,⟨J,c8⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r,n3⟩,⟨C,q⟩⟩,⟨⟨K,c0⟩,⟨F,d2⟩⟩⟩,⟨⟨⟨e0,e1⟩,⟨j8,n9⟩⟩,⟨⟨e9,q2⟩,⟨r9,⟨l9,r7⟩⟩⟩⟩⟩,⟨⟨⟨⟨m4,old62⟩,⟨score61,score62⟩⟩,⟨⟨ubc,ubT⟩,⟨ubU,ub5⟩⟩⟩,⟨⟨⟨ubg,ucA⟩,⟨ubZ,ucR⟩⟩,⟨⟨pluspolar62,plusrootb157⟩,⟨plusrootb158,⟨plusrootb160,bad62⟩⟩⟩⟩⟩⟩⟩
    (by decide +kernel)
set_option maxHeartbeats 14000000 in
theorem uDlp {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (M:0<= i)
 (j4:0<= b)
 (U:0<= -i+e)
 (d0:0<= 1-e)
 (a4:0<= H)
 (a0:0<= a)
 (j:0<= a-z)
 (d1:0<= z)
 (N:0<= 1-z)
 (d4:0<= m)
 (a9:bZAT o g m)
 (Q:0<= k+2*i-m)
 (w:0<= -2*d+o)
 (e2:0<= 1+2*d-o)
 (b9:0<= 1-y)
 (b0:0<= g₁)
 (b1:bZBk a o i y)
 (a1:0<= zd)
 (n:0<= yy)
 (x:0<= -d+P)
 (rowX63:0<= d+P)
 (p:0<= k+3*i+T)
 (s3:bZBl R e π₀)
 (L:bZAh T π₀)
 (d6:bZN a i m π₀ e)
 (a3:bZm l i m)
 (b8:bZAK a i R m)
 (I:bZd b m k i)
 (c:bZG s R zd T g₁)
 (b4:bZBD a d o i R e m g₁)
 (A:bZFm a d i e m g₁)
 (b7:bZj k a R H xr)
 (b2:bZl l a o R g yr)
 (B:bZh l a o R g yr)
 (J:bZAs a o R T g uu)
 (c8:0<= a-o-yy+R-g+zz)
 (r:bZF3 a o yy R g zz)
 (n3:bZ9 xr yr)
 (C:bZ2 yr uu zz)
 (q:0<= 1+yy+v-g)
 (K:bZFx yy v g zz)
 (c0:bZFv yy v g xr yr zz)
 (F:bZL k l s a d o z i b P)
 (d7:0<= 1-rA)
 (d2:0<= yy+v-g+rA)
 (e0:0<= 1-rB)
 (e1:bZAB d)
 (j8:0<= -1+g)
 (n9:bZH H)
 (e9:0<= yy+g-rA)
 (q2:bZBH g g₁)
 (r9:bZk d g₁ P)
 (l9:bZCL k a z i)
 (q4:bZr k o yy R g rA)
 (r7:bZY k o T g₁)
 (m4:bZIW a o T g₁ rB)
 (old62:bZAS k l s a d o z i b P R v yy)
 (score61:bZt k l s a d o z i b P R v yy)
 (score62:bZX k l s a d o z i b yy P R T v)
 (ubc:bZC a e i m k z)
 (ud6:bZBY o d)
 (ubT:0<= 1-i)
 (ubU:0<= 1-b)
 (ub5:bZA1 k i m)
 (ubk:bZR e g₁ o d)
 (ubg:bZb e g₁ o d)
 (ucA:bZn s)
 (ubZ:bZi P d g g₁)
 (ucR:bZAO R g₁)
 (ub1:bZO b a k R)
 (ubb:bZQ a z)
 (pluspolar62:bZM o g m i a R)
 (plusrootb157:bZBF R T)
 (plusrootb158:bZBV R T)
 (plusrootb160:bZDM R T)
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 obtain ucA|ucA:=ucA
 ·linarith only[F,M,Q,a0,a3,a4,b1,b2,b7,b8,b9,bad62,c0,d4,j,j8,old62,ucA,r]
 ·exact uDln M j4 U d0 a4 a0 j d1 N d4 a9 Q w e2 b9 b0 b1 a1 n x rowX63 p s3 L d6 a3 b8 I c b4 A b7 b2 B J c8 r n3 C q K c0 F d7 d2 e0 e1 j8 n9 e9 q2 r9 l9 q4 r7 m4 old62 score61 score62 ubc ud6 ubT ubU ub5 ubk ubg ucA ubZ ucR ub1 ubb pluspolar62 plusrootb157 plusrootb158 plusrootb160 bad62
set_option maxHeartbeats 14000000 in
theorem uDlq {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (M:0<= i)
 (j4:0<= b)
 (U:0<= -i+e)
 (d0:0<= 1-e)
 (a4:0<= H)
 (a0:0<= a)
 (j:0<= a-z)
 (d1:0<= z)
 (N:0<= 1-z)
 (d4:0<= m)
 (a9:bZAT o g m)
 (Q:0<= k+2*i-m)
 (w:0<= -2*d+o)
 (e2:0<= 1+2*d-o)
 (b9:0<= 1-y)
 (b0:0<= g₁)
 (b1:bZBk a o i y)
 (b3:0<= g)
 (a1:0<= zd)
 (n:0<= yy)
 (x:0<= -d+P)
 (rowX63:0<= d+P)
 (p:0<= k+3*i+T)
 (s3:bZBl R e π₀)
 (L:bZAh T π₀)
 (d6:bZN a i m π₀ e)
 (a3:bZm l i m)
 (b8:bZAK a i R m)
 (I:bZd b m k i)
 (c:bZG s R zd T g₁)
 (b4:bZBD a d o i R e m g₁)
 (A:bZFm a d i e m g₁)
 (b7:bZj k a R H xr)
 (b2:bZl l a o R g yr)
 (B:bZh l a o R g yr)
 (J:bZAs a o R T g uu)
 (c8:0<= a-o-yy+R-g+zz)
 (r:bZF3 a o yy R g zz)
 (n3:bZ9 xr yr)
 (C:bZ2 yr uu zz)
 (q:0<= 1+yy+v-g)
 (K:bZFx yy v g zz)
 (c0:bZFv yy v g xr yr zz)
 (F:bZL k l s a d o z i b P)
 (d7:0<= 1-rA)
 (d2:0<= yy+v-g+rA)
 (e0:0<= 1-rB)
 (e1:bZAB d)
 (j8:bZH g)
 (n9:bZH H)
 (e9:0<= yy+g-rA)
 (q2:bZBH g g₁)
 (r9:bZk d g₁ P)
 (l9:bZCL k a z i)
 (q4:bZr k o yy R g rA)
 (r7:bZY k o T g₁)
 (m4:bZIW a o T g₁ rB)
 (old62:bZAS k l s a d o z i b P R v yy)
 (score61:bZt k l s a d o z i b P R v yy)
 (score62:bZX k l s a d o z i b yy P R T v)
 (ubc:bZC a e i m k z)
 (ud6:bZBY o d)
 (ubT:0<= 1-i)
 (ubU:0<= 1-b)
 (ub5:bZA1 k i m)
 (ubk:bZR e g₁ o d)
 (ubg:bZb e g₁ o d)
 (ucA:bZn s)
 (ubZ:bZi P d g g₁)
 (ucR:bZAO R g₁)
 (ub1:bZO b a k R)
 (ubb:bZQ a z)
 (pluspolar62:bZM o g m i a R)
 (plusrootb157:bZBF R T)
 (plusrootb158:bZBV R T)
 (plusrootb160:bZDM R T)
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 obtain j8|j8:=j8
 ·exact uDlj M j4 U a4 a0 j d1 N d4 a9 Q w e2 b9 b0 b1 b3 a1 n x rowX63 p s3 L d6 a3 b8 I c b4 A b7 b2 B J c8 r n3 C q K c0 F d7 d2 e0 e1 j8 n9 e9 q2 r9 l9 q4 r7 m4 old62 score61 score62 ubc ud6 ubT ubU ub5 ubk ubg ucA ucR ub1 ubb pluspolar62 plusrootb157 plusrootb158 bad62
 ·exact uDlp M j4 U d0 a4 a0 j d1 N d4 a9 Q w e2 b9 b0 b1 a1 n x rowX63 p s3 L d6 a3 b8 I c b4 A b7 b2 B J c8 r n3 C q K c0 F d7 d2 e0 e1 j8 n9 e9 q2 r9 l9 q4 r7 m4 old62 score61 score62 ubc ud6 ubT ubU ub5 ubk ubg ucA ubZ ucR ub1 ubb pluspolar62 plusrootb157 plusrootb158 plusrootb160 bad62
set_option maxHeartbeats 14000000 in
theorem uDlr {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (M:0<= i)
 (j4:0<= b)
 (U:0<= -i+e)
 (d0:0<= 1-e)
 (a4:0<= H)
 (a0:0<= a)
 (j:0<= a-z)
 (d1:0<= z)
 (N:0<= 1-z)
 (d4:0<= m)
 (a9:bZAT o g m)
 (Q:0<= k+2*i-m)
 (w:0<= -2*d+o)
 (e2:0<= 1+2*d-o)
 (b9:0<= 1-y)
 (b0:0<= g₁)
 (b1:bZBk a o i y)
 (b3:0<= g)
 (a1:0<= zd)
 (n:0<= yy)
 (x:0<= -d+P)
 (rowX63:0<= d+P)
 (p:0<= k+3*i+T)
 (s3:bZBl R e π₀)
 (L:bZAh T π₀)
 (d6:bZN a i m π₀ e)
 (a3:bZm l i m)
 (b8:bZAK a i R m)
 (c1:bZBj b a k i m)
 (I:bZd b m k i)
 (c:bZG s R zd T g₁)
 (b4:bZBD a d o i R e m g₁)
 (A:bZFm a d i e m g₁)
 (b7:bZj k a R H xr)
 (b2:bZl l a o R g yr)
 (B:bZh l a o R g yr)
 (J:bZAs a o R T g uu)
 (c8:0<= a-o-yy+R-g+zz)
 (r:bZF3 a o yy R g zz)
 (n3:bZ9 xr yr)
 (C:bZ2 yr uu zz)
 (q:0<= 1+yy+v-g)
 (K:bZFx yy v g zz)
 (c0:bZFv yy v g xr yr zz)
 (F:bZL k l s a d o z i b P)
 (d7:0<= 1-rA)
 (d2:0<= yy+v-g+rA)
 (e0:0<= 1-rB)
 (c9:0<= yy+v-g+zz+rB)
 (e1:bZAB d)
 (j8:bZH g)
 (n9:bZH H)
 (e9:0<= yy+g-rA)
 (q2:bZBH g g₁)
 (r9:bZk d g₁ P)
 (l9:bZCL k a z i)
 (q4:bZr k o yy R g rA)
 (r7:bZY k o T g₁)
 (m4:bZ1 a o T g₁ rB)
 (old62:bZAS k l s a d o z i b P R v yy)
 (score61:bZt k l s a d o z i b P R v yy)
 (score62:bZX k l s a d o z i b yy P R T v)
 (ubc:bZC a e i m k z)
 (ud6:bZBY o d)
 (ubT:0<= 1-i)
 (ubU:0<= 1-b)
 (ub5:bZA1 k i m)
 (ucX:bZAl e g y)
 (ubk:bZR e g₁ o d)
 (ubg:bZb e g₁ o d)
 (ucI:0<= 1+o)
 (ucA:bZn s)
 (ubZ:bZi P d g g₁)
 (ucR:bZAO R g₁)
 (pluslocal67:bZg e i a m y o d)
 (ub1:bZO b a k R)
 (ubb:bZQ a z)
 (pluspolar62:bZM o g m i a R)
 (plusrootb157:bZBF R T)
 (plusrootb158:bZBV R T)
 (plusrootb159:bZCZ R T)
 (plusrootb160:bZDM R T)
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 obtain m4|m4:=m4
 ·exact uDla M j4 U d0 a4 a0 j d1 N d4 a9 Q w e2 b9 b0 b1 b3 a1 n x rowX63 p s3 L d6 a3 b8 c1 I c b4 A b7 b2 B J c8 r n3 C q K c0 F d7 d2 c9 e1 j8 n9 e9 q2 r9 l9 q4 r7 m4 old62 score61 score62 ubc ud6 ubT ubU ub5 ucX ubk ubg ucI ucA ubZ ucR pluslocal67 ub1 ubb pluspolar62 plusrootb157 plusrootb158 plusrootb159 plusrootb160 bad62
 ·exact uDlq M j4 U d0 a4 a0 j d1 N d4 a9 Q w e2 b9 b0 b1 b3 a1 n x rowX63 p s3 L d6 a3 b8 I c b4 A b7 b2 B J c8 r n3 C q K c0 F d7 d2 e0 e1 j8 n9 e9 q2 r9 l9 q4 r7 m4 old62 score61 score62 ubc ud6 ubT ubU ub5 ubk ubg ucA ubZ ucR ub1 ubb pluspolar62 plusrootb157 plusrootb158 plusrootb160 bad62
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end UnitCompanionNrFlat67Part6
section UnitCompanionNrFlat67
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
set_option maxHeartbeats 14000000 in
private theorem uDls {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (M:0<= i)
 (j4:0<= b)
 (U:0<= -i+e)
 (d0:0<= 1-e)
 (a4:0<= H)
 (a0:0<= a)
 (j:0<= a-z)
 (d1:0<= z)
 (N:0<= 1-z)
 (d4:0<= m)
 (a9:bZAT o g m)
 (Q:0<= k+2*i-m)
 (w:0<= -2*d+o)
 (e2:0<= 1+2*d-o)
 (b9:0<= 1-y)
 (b0:0<= g₁)
 (b1:bZBk a o i y)
 (b3:0<= g)
 (a1:0<= zd)
 (n:0<= yy)
 (x:0<= -d+P)
 (rowX63:0<= d+P)
 (p:0<= k+3*i+T)
 (s3:bZBl R e π₀)
 (L:bZAh T π₀)
 (d6:bZN a i m π₀ e)
 (a3:bZm l i m)
 (b8:bZAK a i R m)
 (c1:bZBj b a k i m)
 (I:bZd b m k i)
 (c:bZG s R zd T g₁)
 (b4:bZBD a d o i R e m g₁)
 (A:bZAF g a d i e m g₁)
 (b7:bZj k a R H xr)
 (b2:bZl l a o R g yr)
 (B:bZh l a o R g yr)
 (J:bZAs a o R T g uu)
 (c8:0<= a-o-yy+R-g+zz)
 (r:bZF3 a o yy R g zz)
 (n3:bZ9 xr yr)
 (C:bZ2 yr uu zz)
 (q:0<= 1+yy+v-g)
 (K:bZFx yy v g zz)
 (c0:bZFv yy v g xr yr zz)
 (F:bZL k l s a d o z i b P)
 (d7:0<= 1-rA)
 (d2:0<= yy+v-g+rA)
 (e0:0<= 1-rB)
 (c9:0<= yy+v-g+zz+rB)
 (e1:bZAB d)
 (j8:bZH g)
 (n9:bZH H)
 (e9:0<= yy+g-rA)
 (q2:bZBH g g₁)
 (r9:bZk d g₁ P)
 (l9:bZCL k a z i)
 (q4:bZr k o yy R g rA)
 (r7:bZY k o T g₁)
 (m4:bZ1 a o T g₁ rB)
 (old62:bZAS k l s a d o z i b P R v yy)
 (score61:bZt k l s a d o z i b P R v yy)
 (score62:bZX k l s a d o z i b yy P R T v)
 (ubc:bZC a e i m k z)
 (ud6:bZBY o d)
 (ubT:0<= 1-i)
 (ubU:0<= 1-b)
 (ub5:bZA1 k i m)
 (ucX:bZAl e g y)
 (ubk:bZR e g₁ o d)
 (ubg:bZb e g₁ o d)
 (ucI:0<= 1+o)
 (ucA:bZn s)
 (ubZ:bZi P d g g₁)
 (ucR:bZAO R g₁)
 (pluslocal67:bZg e i a m y o d)
 (ub1:bZO b a k R)
 (ubb:bZQ a z)
 (pluspolar62:bZM o g m i a R)
 (plusrootb157:bZBF R T)
 (plusrootb158:bZBV R T)
 (plusrootb159:bZCZ R T)
 (plusrootb160:bZDM R T)
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 rcases A with A|A
 ·exact uDlP M j4 U a4 a0 j d1 N d4 a9 Q w e2 b9 b0 b1 b3 a1 n x rowX63 p s3 L d6 a3 b8 c1 I c b4 A b7 b2 B J c8 r n3 C q K c0 F d7 d2 e0 c9 e1 n9 e9 q2 r9 l9 q4 r7 m4 old62 score61 score62 ubc ud6 ubT ubU ub5 ubk ubg ucA ucR ub1 ubb pluspolar62 plusrootb157 plusrootb158 bad62
 ·exact uDlr M j4 U d0 a4 a0 j d1 N d4 a9 Q w e2 b9 b0 b1 b3 a1 n x rowX63 p s3 L d6 a3 b8 c1 I c b4 A b7 b2 B J c8 r n3 C q K c0 F d7 d2 e0 c9 e1 j8 n9 e9 q2 r9 l9 q4 r7 m4 old62 score61 score62 ubc ud6 ubT ubU ub5 ucX ubk ubg ucI ucA ubZ ucR pluslocal67 ub1 ubb pluspolar62 plusrootb157 plusrootb158 plusrootb159 plusrootb160 bad62
set_option maxHeartbeats 14000000 in
private theorem uDlt {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (M:0<= i)
 (j4:0<= b)
 (U:0<= -i+e)
 (d0:0<= 1-e)
 (a4:0<= H)
 (a0:0<= a)
 (j:0<= a-z)
 (d1:0<= z)
 (N:0<= 1-z)
 (d4:0<= m)
 (a9:bZAT o g m)
 (Q:0<= k+2*i-m)
 (w:0<= -2*d+o)
 (e2:0<= 1+2*d-o)
 (b9:0<= 1-y)
 (b0:0<= g₁)
 (b1:bZBk a o i y)
 (b3:0<= g)
 (a1:0<= zd)
 (n:0<= yy)
 (x:0<= -d+P)
 (rowX63:0<= d+P)
 (p:0<= k+3*i+T)
 (s3:bZBl R e π₀)
 (L:bZAh T π₀)
 (d6:bZN a i m π₀ e)
 (a3:bZm l i m)
 (b8:bZAK a i R m)
 (c1:bZBj b a k i m)
 (I:bZd b m k i)
 (c:bZG s R zd T g₁)
 (b4:bZP a d o R g g₁ i e m)
 (A:bZAF g a d i e m g₁)
 (b7:bZj k a R H xr)
 (b2:bZl l a o R g yr)
 (B:bZh l a o R g yr)
 (J:bZAs a o R T g uu)
 (c8:0<= a-o-yy+R-g+zz)
 (r:bZF3 a o yy R g zz)
 (n3:bZ9 xr yr)
 (C:bZ2 yr uu zz)
 (q:0<= 1+yy+v-g)
 (K:bZFx yy v g zz)
 (c0:bZFv yy v g xr yr zz)
 (F:bZL k l s a d o z i b P)
 (d7:0<= 1-rA)
 (d2:0<= yy+v-g+rA)
 (e0:0<= 1-rB)
 (c9:0<= yy+v-g+zz+rB)
 (e1:bZAB d)
 (j8:bZH g)
 (n9:bZH H)
 (e9:0<= yy+g-rA)
 (q2:bZBH g g₁)
 (r9:bZk d g₁ P)
 (l9:bZCL k a z i)
 (q4:bZr k o yy R g rA)
 (r7:bZY k o T g₁)
 (m4:bZ1 a o T g₁ rB)
 (old62:bZAS k l s a d o z i b P R v yy)
 (score61:bZt k l s a d o z i b P R v yy)
 (score62:bZX k l s a d o z i b yy P R T v)
 (ubc:bZC a e i m k z)
 (ud6:bZBY o d)
 (ubT:0<= 1-i)
 (ubU:0<= 1-b)
 (ub5:bZA1 k i m)
 (ucX:bZAl e g y)
 (ubk:bZR e g₁ o d)
 (ubg:bZb e g₁ o d)
 (ucI:0<= 1+o)
 (ucA:bZn s)
 (ubZ:bZi P d g g₁)
 (ucR:bZAO R g₁)
 (pluslocal67:bZg e i a m y o d)
 (ub1:bZO b a k R)
 (ubb:bZQ a z)
 (pluspolar62:bZM o g m i a R)
 (plusrootb157:bZBF R T)
 (plusrootb158:bZBV R T)
 (plusrootb159:bZCZ R T)
 (plusrootb160:bZDM R T)
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 obtain b4|b4:=b4
 ·exact uDlA M j4 U d0 a4 a0 j d1 N d4 a9 Q w e2 b9 b0 b1 b3 a1 n x rowX63 p s3 L d6 a3 b8 c1 I c b4 A b7 b2 B J c8 r n3 C q K c0 F d7 d2 e0 c9 e1 j8 n9 e9 q2 r9 l9 q4 r7 m4 old62 score61 score62 ubc ud6 ubT ubU ub5 ucX ubk ubg ucI ucA ubZ ucR pluslocal67 ub1 ubb pluspolar62 plusrootb157 plusrootb158 plusrootb159 plusrootb160 bad62
 ·exact uDls M j4 U d0 a4 a0 j d1 N d4 a9 Q w e2 b9 b0 b1 b3 a1 n x rowX63 p s3 L d6 a3 b8 c1 I c b4 A b7 b2 B J c8 r n3 C q K c0 F d7 d2 e0 c9 e1 j8 n9 e9 q2 r9 l9 q4 r7 m4 old62 score61 score62 ubc ud6 ubT ubU ub5 ucX ubk ubg ucI ucA ubZ ucR pluslocal67 ub1 ubb pluspolar62 plusrootb157 plusrootb158 plusrootb159 plusrootb160 bad62
set_option maxHeartbeats 140000000 in
private theorem uDki {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (M:0<= i)
 (j4:0<= b)
 (U:0<= -i+e)
 (d0:0<= 1-e)
 (a4:0<= H)
 (a0:0<= a)
 (j:0<= a-z)
 (d1:0<= z)
 (N:0<= 1-z)
 (d4:0<= m)
 (a9:bZAT o g m)
 (Q:0<= k+2*i-m)
 (w:0<= -2*d+o)
 (e2:0<= 1+2*d-o)
 (b9:0<= 1-y)
 (b0:0<= g₁)
 (b1:bZBk a o i y)
 (b3:0<= g)
 (a1:0<= zd)
 (n:0<= yy)
 (x:0<= -d+P)
 (rowX63:0<= d+P)
 (p:0<= k+3*i+T)
 (s3:bZBl R e π₀)
 (L:bZAh T π₀)
 (d6:bZN a i m π₀ e)
 (a3:bZm l i m)
 (b8:bZAK a i R m)
 (c1:bZBj b a k i m)
 (I:bZd b m k i)
 (c:bZG s R zd T g₁)
 (b4:bZP a d o R g g₁ i e m)
 (A:bZAF g a d i e m g₁)
 (b7:bZj k a R H xr)
 (b2:bZl l a o R g yr)
 (B:bZh l a o R g yr)
 (J:bZAs a o R T g uu)
 (c8:0<= a-o-yy+R-g+zz)
 (r:bZF3 a o yy R g zz)
 (n3:bZ9 xr yr)
 (C:bZ2 yr uu zz)
 (q:0<= 1+yy+v-g)
 (K:bZFx yy v g zz)
 (c0:bZFv yy v g xr yr zz)
 (F:bZL k l s a d o z i b P)
 (d7:0<= 1-rA)
 (d2:0<= yy+v-g+rA)
 (e0:0<= 1-rB)
 (c9:0<= yy+v-g+zz+rB)
 (e1:bZAB d)
 (j8:bZH g)
 (n9:bZH H)
 (e9:bZGZ yy g rA)
 (q2:bZBH g g₁)
 (r9:bZk d g₁ P)
 (l9:bZCL k a z i)
 (q4:bZr k o yy R g rA)
 (r7:bZY k o T g₁)
 (m4:bZ1 a o T g₁ rB)
 (old62:bZAS k l s a d o z i b P R v yy)
 (score61:bZt k l s a d o z i b P R v yy)
 (score62:bZX k l s a d o z i b yy P R T v)
 (ubc:bZC a e i m k z)
 (ud6:bZBY o d)
 (ubT:0<= 1-i)
 (ubU:0<= 1-b)
 (ub5:bZA1 k i m)
 (ucX:bZAl e g y)
 (ubk:bZR e g₁ o d)
 (ubg:bZb e g₁ o d)
 (ucI:0<= 1+o)
 (ucA:bZn s)
 (ubZ:bZi P d g g₁)
 (ucR:bZAO R g₁)
 (pluslocal67:bZg e i a m y o d)
 (ub1:bZO b a k R)
 (ubb:bZQ a z)
 (pluspolar62:bZM o g m i a R)
 (plusrootb157:bZBF R T)
 (plusrootb158:bZBV R T)
 (plusrootb159:bZCZ R T)
 (plusrootb160:0<= 12-(R-T)\/0<= (R-T)-(16)):
 0<=25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v:=by
 by_contra! bad62
 obtain e9|e9:=e9
 ·exact uDlt M j4 U d0 a4 a0 j d1 N d4 a9 Q w e2 b9 b0 b1 b3 a1 n x rowX63 p s3 L d6 a3 b8 c1 I c b4 A b7 b2 B J c8 r n3 C q K c0 F d7 d2 e0 c9 e1 j8 n9 e9 q2 r9 l9 q4 r7 m4 old62 score61 score62 ubc ud6 ubT ubU ub5 ucX ubk ubg ucI ucA ubZ ucR pluslocal67 ub1 ubb pluspolar62 plusrootb157 plusrootb158 plusrootb159 plusrootb160 bad62
 ·linarith only[b3,d7,e9,n]
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem uDBa (r:Cell .nr o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .nr k l s a d o i b yy P R H T v)
 (rootLoc:(R-T)%4=0)
 (common67:bZOs d g g₁ P)
 (strong67:e=1->i=0->a=1->∀ j:ℤ,h=4*j->2*j<m->m≤1):
 0<=25*k-5*l-28*s+6*a+12*d-6*(a%2)+87*i-9*b+8*yy+4*P-2*R+21*H+4*v:=by
 have old62:=row_r r pr
 simp only[grade] at old62
 have score61:=u2t r pr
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
 refine uDki (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (y:=y) (g₁:=g₁) (zd:=zd) (P:=P) (rA:=((-yy+g)%2)) (rB:=((xr)%2)) (rC:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r3;omega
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
 ·clear * - r28;omega
 ·clear * - r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r17;omega
 ·clear * - yr0;omega
 ·clear * - r43;omega
 ·clear * - r44;omega
 ·clear * - r38;omega
 ·clear * - r39;omega
 ·clear * - r24;omega
 ·clear * - r23 r6 r7 r9;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r0 r3 r33 r5;omega
 ·clear * - r0 r3 r33;omega
 ·clear * - r18 r25;omega
 ·clear * - r18 r19 r41 r8;omega
 ·clear * - r18 r19 r42;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - ez;omega
 ·clear * - tx;omega
 ·clear * - tw;omega
 ·clear * - ext₀;omega
 ·clear * - nc;omega
 ·clear * - nd;omega
 ·clear * - nonzero;omega
 ·clear * - ;omega
 ·clear * - ext₀;omega
 ·clear * - ;omega
 ·clear * - nc;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r45;omega
 ·clear * - r32;omega
 ·clear * - eu ex na nb;omega
 ·clear * - eu ex nb;omega
 ·clear * - eu ex nb;omega
 ·clear * - old62;omega
 ·simp only[ue7] at score61;linarith only[score61]
 ·clear * - score62;omega
 ·clear * - r26 r32 r0 r11;omega
 ·clear * - ;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r11;omega
 ·clear * - r29 r0;omega
 ·clear * - r29 r18 r0;omega
 ·clear * - r29 r18 r0;omega
 ·clear * - r0 r7 r6 r5 r13;omega
 ·clear * - rootLoc r32 r30 r18 r45 na nb;omega
 ·clear * - common67;omega
 ·clear * - rootLoc r32 r30 r18 r45 na nb;omega
 ·clear * - strong67 r7 r18 r15 r13 r0;by_contra! bad;have b67:=strong67 (by omega) (by omega) (by omega) d (by omega) (by omega);omega
 ·clear * - r40;omega
 ·clear * - ;omega
 ·clear * - r20 r8;omega
 ·clear * - rootLoc na r32;omega
 ·clear * - rootLoc na r32;omega
 ·clear * - rootLoc na r32;omega
 ·clear * - rootLoc na r32;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end UnitCompanionNrFlat67
section UnitCompanionFourUFlat67
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
private def bKF:=tree85 jP (fun i=>[jGMF,jGoy,jGoz,jGo0,jGo1,jGo2].getD i jGMF) (fun i=>[(wWJ),(wG2),(wE5),(wIW),(wFS),(wNA),(wIY),(wA),((fun t=>jD (t%268435456) (t >>> 28))),(wWZ),(wAZ),(wGB),(wC1),(wFd),(wVC),(wFG),(wBM),(wFj),(wEA)].getD i (wWJ)) (wWJ) 6 3 5
set_option maxHeartbeats 140000000 in
private theorem uDkg {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA fee restU restZ:ℤ}
 (w:0<= i)
 (D:0<= -i+e)
 (g9:0<= 1-e)
 (j:0<= H)
 (c6:0<= 1-i-H)
 (b3:0<= -H+e)
 (e0:0<= a)
 (y:0<= a-z)
 (f7:0<= z)
 (t:0<= 1-z)
 (p9:0<= m)
 (f3:bZAT o g m)
 (C:0<= k+2*i-m)
 (d6:0<= -2*d+o)
 (r:0<= 1+2*d-o)
 (b6:bZDN a d o i)
 (f:0<= yy)
 (g6:bZAC g yy)
 (J:0<= -l+2*s-o)
 (a8:0<= -d+o-z+i)
 (u:0<= k+3*i+T)
 (h6:bZm l i m)
 (rowX63:bZ7 a d o R g i e m)
 (I:bZq k a R H xr)
 (a0:bZj k a R H xr)
 (A:bZl l a o R g yr)
 (P:bZh l a o R g yr)
 (c0:bZAs a o R T g uu)
 (N:bZBJ a o R T g uu)
 (k6:0<= a-o-yy+R-g+zz)
 (e4:bZF3 a o yy R g zz)
 (Q:bZAC xr yr)
 (b2:bZGC l o yy R T g)
 (L:0<= 4-R-T+v)
 (a5:bZC7 k l s a d o z i H)
 (b0:0<= 4-rA)
 (b4:bZQZ R T v rA)
 (e6:bZH z)
 (d9:bZH i)
 (g0:bZJK R T rA)
 (n4:bZFR k z xr)
 (e7:bZDY k z xr)
 (score62:bZJy k s a d z i v)
 (uCrZ:0<= 0-(yr-2*uu)\/0<= (yr-2*uu)-(8))
 (ucr:bZR e g o d)
 (ud9:0<= 1+o)
 (ull:bZE7 zz restZ g yy)
 (ub3:0<= 1-i)
 (pluscongrestU2:0<= restU-(uu)+(-8)\/0<= (uu)-restU-(0))
 (plushirestU:0<= 4-restU)
 (plushirestZ:0<= 4-restZ)
 (plusintrestZ:bZHr restZ)
 (pluslorestU:0<= restU)
 (pluslorestZ:0<= restZ)
 (plusplX:bZJL xr)
 (plustail2:0<= -(rA-restZ+restU)+(0)\/0<= (rA-restZ+restU)-(8)):
 0<=4*k-1*l+2*a-1*z+13*i+2*v:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (eba k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA fee restU restZ)
   jFI
  (bKF 0xd8fab560508cedd81463421e1fe34f017c119715210f47f1252003a3ee22ccb2558b0a1551c050e2f70543891b8c18259ea8d04780b80828737fee27b83720508b862b2b40a0973e2264395b1109005890118b9505788b9cbf974df005c40bb054bf03de4960a02142584a6340a2942af4d849cdfde4de1a86650e097c20229f023e203f907bd258502144b129aa511a150a6639bf7a6f550d40b52f011d0253e047878ef642c9c683080733f899a12b25e20db78c7dfd44681cfc006ce7ff8fcd81ff83cceb0ad8884802c4808c5ca82bc45ce5fcba82e20592fc42a5f334f382285de11b00604180be0b613382501241d40aa0248727e64a6e1e74147267f11155e54ca49320047e60269dc4123484f3abf4c0238080ff00823900b11ca7900fe7609cee21009ef3abcf4e9f0101fe010271e1523ae053d780705eea40890824e43c828146be77ce4fa3e5ef4c0ff8689e8c0570c23c03eb32347047a998f9588d5857003e6f4dd5c72747815d1e59c0fe020c52623a3c1f43600c7f5ab3b760804142b5216242215b900c4b9cbf80a588e68041e139b85b420443730409889519d013ecd7e87a3a49a084baba6cc58f318eef9cbe742f00fcea12d08cc053d9023c452fc35d29e20c8988408a23c2e90e1c81446b9ccf96a2467824a3b10d09e3403ff3a4053cc78e67c54e030654083c211f0b604aa531254b8a359b203b9dc204468a4b1cdf8f912399020f0a05e5c4b15c66c80ee778458e6fc7ca90c3344083c260f08a053d60005c9508412a0d004b4211c9f5f2c13f8500e47)
  ⟨⟨⟨⟨⟨w,⟨D,g9⟩⟩,⟨⟨j,c6⟩,⟨b3,e0⟩⟩⟩,⟨⟨y,⟨f7,t⟩⟩,⟨⟨p9,f3⟩,⟨C,d6⟩⟩⟩⟩,⟨⟨⟨r,⟨b6,f⟩⟩,⟨⟨g6,J⟩,⟨a8,u⟩⟩⟩,⟨⟨h6,⟨rowX63,I⟩⟩,⟨⟨a0,A⟩,⟨P,c0⟩⟩⟩⟩⟩,⟨⟨⟨⟨N,⟨k6,e4⟩⟩,⟨⟨Q,b2⟩,⟨L,a5⟩⟩⟩,⟨⟨b0,⟨b4,e6⟩⟩,⟨⟨d9,g0⟩,⟨n4,e7⟩⟩⟩⟩,⟨⟨⟨score62,⟨uCrZ,ucr⟩⟩,⟨⟨ud9,ull⟩,⟨ub3,pluscongrestU2⟩⟩⟩,⟨⟨⟨plushirestU,plushirestZ⟩,⟨plusintrestZ,pluslorestU⟩⟩,⟨⟨pluslorestZ,plusplX⟩,⟨plustail2,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem uDBZ (r:Cell .four o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .four k l s a d o i b yy P R H T v)
 (det0:umA .four false (k+4*H) o l a g yy R T v fee):
 0<=4*k-1*l+2*a-1*(a%2)+13*i+2*v:=by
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
 simp only[Tag.route,score,ufZ,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 have pe:=old₂ (by simp[Tag.route])
 simp only[Tag.route,uey] at pe
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 have na:=he
 subst zd
 obtain ⟨x₀,y₀,u₀,z₀,hx,hy,hu,hz,det⟩:=det0
 rw[show x₀=xr by omega,show y₀=yr by omega,show u₀=uu by omega,show z₀=zz by omega] at det
 simp only[ujk,Bool.false_eq_true,if_false,if_true] at det
 obtain ⟨a₀,a₁,a₂,a₃,a₄,⟨a₅,a₆,a₇⟩⟩:=det
 refine uDkg (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%8)) (fee:=fee) (restU:=((uu)%8)) (restZ:=((zz)%8)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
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
 ·clear * - r17;omega
 ·clear * - red;omega
 ·clear * - r45;omega
 ·clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
 ·clear * - r38;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r18 r19 r41 r43 r8;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - ez;omega
 ·clear * - tz;omega
 ·clear * - la;omega
 ·clear * - ex ey je op we;omega
 ·clear * - pa;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ex ey je op we;omega
 ·clear * - score62;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r0 r7 r6 r5 r13;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r0;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ eu ez;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end UnitCompanionFourUFlat67
section UnitCompanionQaRoot67
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
private def bKG:=tree85 jP (fun i=>[jGo3,jGo4,jGo5,jGDj].getD i jGo3) (fun i=>[(wD7),(wIi),(wAl),(wDO),((fun t=>jD (t%268435456) (t >>> 28))),(wRG),(wNW),(wCg),(wV2),(wAs),(wHt),(wM3),(wCs),(wEu),(wBj),(wXB),(wSU),(wE4),(wNL),(wE5),(wC),(wE),(wAV),(wCy),(wG1),(wBk),(wB1),(wHy),(wQT),(wIR),(wGp),(wMM),(wJC),(wEO),(wOi),(wHu),(wWB),(wDA),(wBE)].getD i (wD7)) (wD7) 6 2 6
set_option maxHeartbeats 140000000 in
private theorem uDlx {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rC rD Pay rem67:ℤ}
 (vb65:0<= i)
 (I:0<= -i+e)
 (f:0<= H)
 (c5:0<= 1-i-H)
 (d6:0<= a)
 (c6:0<= z)
 (h0:0<= m)
 (f0:bZAT o g m)
 (r:0<= k+2*i-m)
 (d3:0<= -2*d+o)
 (a0:0<= 1+2*d-o)
 (h:bZDN a d o i)
 (M:0<= g)
 (q:0<= yy)
 (u:0<= -l+2*s-o)
 (F:0<= k+3*i+T)
 (a9:bZm l i m)
 (c0:bZAK a i R m)
 (U:bZAI o g m a i R)
 (b6:bZq k a R H xr)
 (a4:bZj k a R H xr)
 (b9:bZl l a o R g yr)
 (j:bZh l a o R g yr)
 (b0:bZAs a o R T g uu)
 (D:0<= a-o-yy+R-g+zz)
 (f1:bZF3 a o yy R g zz)
 (a6:bZC4 uu zz yr)
 (y:bZ2 yr uu zz)
 (d1:bZBE k s a d o z i b)
 (c2:0<= 1-rA)
 (g8:0<= rC)
 (a2:0<= 1-rC)
 (P:bZDa yy g rA)
 (A:bZAB d)
 (f5:bZEl yy g rA)
 (e5:bZHm k z rC)
 (a3:bZH yr)
 (rowX63:bZH d)
 (e7:bZEl k xr rC)
 (score62:0<= 2*k+d+z+7*i-2*b+2*T)
 (ucr:bZR e g o d)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ubd:bZs b i)
 (ubg:bZBZ rA)
 (plusboost63:bZo b m k i)
 (plusqrr:0<= g+a+R+d-o\/0<= 4*(g+a+R+d-o)+2*(o+2*g-a-e+i+1)-m)
 (plusrcap:0<= Pay-R+T+rem67)
 (plusrhi:0<= 2-rem67)
 (plusrr4:0<= Pay-(0)\/0<= (-2)-R+T)
 (plusrr6:bZJe Pay R T)
 (plusrr8:0<= Pay-(8)\/0<= (6)-R+T)
 (plusv1:0<= v-g+yy+rA):
 0<=4*k-2*l+1*a+2*d-1*o+1*z+17*i-5*b+4*yy+2*T+2*v+1*Pay:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (ebd k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rC rD Pay rem67)
   jFJ
  (jP 32 (bKG 0x568d8ad5ab440738249dd8044f28ec7c6d19b847041e10b1da1e80f73f41e9233b25c4d13e33c6b091706bc5a05c50074bfd1ac18c5e511eeaf80d788acf9101ce08087d8044f285a75be398cdc23820f0918fada9814f975ca9a038438d5f1ae45629e0ffc5501e0558c70e97d32b72e0c4a7a2be06fc455fdab56a664103b852605b8a4f5007e739fe8b3b9211c10700813900b04e92e58954281702f9dc1724b9453700c8b014a00a7847ba4691d2f20a5cb224b4b916808097880b7840850858c1a0315f8050a10ac04a9e240ae712c9df317170a9cefe1c05637ada55f9025f804128806027303cf064b969cb812c2bc22474bc03c6f19b01bf0a13e2c82b31fa07a26722f4a8cbe0193c1598e10f20310b339dfdc1d204ee0acc18be044a22a5e82b1e0626a2c9ad928ab3c74bf839c17873c0942717a01d3391c11403c2f144811d1fc65a8e43a0904a8f1908dceaf8c826f03d0e87043e557225e9c9e07285e24f843e20061188593a5e43990e27ed21e9e037e1f9fe604f3982674a66012880207a0772285c02058000eb7c98bbd4c083c373becc6d8a1341209dc84a5b015d484acd444885386f20b49c743cacf86402e09ed80d70e8df283320513015eb716495f2c133060125ce872b3ca9c1a701be1897c60e95c99e9971a24202dc48186048d73a1ecb7a52f22e06fc31339c1f7c3ab19c03fbc03ffc3e8afe27445020e0c78edf649a7e7e06f86e5f5c4d0703ef87012e4b9b3249c2f2820922601b139dfac7015cfde035c342b9d01dcfa0e9c6a289de2ef5608ee2ef0682e1a8500f918673be36b03a3babbc0d78844f8491b0d8c90c001c3f0122e102478737f0af044c04c990a4130fe25ce03d5aee084b900f40cc4803c00a02a40b6b9bfdc1c816351e9e4a500e56110f84e6b5d9018d85097737f83c2ca33c4a0e91f34300070fc048b84091e1ccfc33c1113042e42904c3fb821b086e659c0b3b927986e17a9203a0fc0efc21ba8a512a6118b30647399e2cd19177b057e250de82b1e063e4d6c945592f14266e67f0938b5c0942717c4b9c07abc25c807a0662401e005015205b5cefee0a406ee0c6a3d3c94a01cac221f09f047f819b144bb9df8586e198de012fc0185434261393813e738273a6a1d44893e0ef110050890b60006e53a7f3823f1381178741f6c3605805e3b02c7b3d1c0464200802f0c3884550cece9fc9c08e97015c88e83483d0b9c0757096403a04c0e8090502400406b273bee13a046e0890600f5058cc06734dac00a2b0f81dc7c04110139d2f1295ccf821f0c40e51) (bKG 0xdab62b56ad2039c124f1f6046f18c08e9fc6f17d1c10784717912a30f01f9f83c92f6460fe02a40282c04e2fe783ade6390cba938c08fc1078753798703ef8747e9803f266bc2e6942875c10e294b0649ceb7bf09d6f0b81be1d4bd48668293019dfb44e5979811d3eabebc3de041c26938e0f3381d3e43009eff3e25521d3858446e28018ecfdb4cd7e7c06f86f1f2039c1011f7d811bc6178811d3f8e62fa3820f09a2fac07cae5a6f43c72204738a13c0003a9f957a7d0f037e1643e4110477108808f9b01328bd2431098b3958dc48134833a9eaf64d4e1406f87707219a0808f8e2655012bc60592cc0a1e753a78b6dc4c0df0b9ff89a3879b83a2f4e013fcfc6f8f46132fe14246c51579cef1c0afbe3c06b870f770f370745e9c027f9f8df1e8c265fc2848d8a2af39de3815efc780d70e1ef0ab5ab56ae181e78325cb4fd70258777448e978078de9e980df8529f2073824f227f23b60eb7c163b203820f081de21821e55644b987832703285c49e317402159d2f2199144ff340874e037e1e39ca60a7323811c08fd3c1d5001017c13e2d7171704c674fd478318fc89c14e083c406fea4b9c07ab5dc1097201e819890078014054816d73bfb82902c6abd3494a01cac221f09cd6bb2031b0a12ee77f058595668941d239c075677004b201d0260a78502400406b273bee16355d34890620f20010d25514894380220c008a506617c0828a21154e97e07e1404320db0e9ae2b))
  ⟨⟨⟨⟨⟨vb65,⟨I,f⟩⟩,⟨c5,⟨d6,c6⟩⟩⟩,⟨⟨h0,⟨f0,r⟩⟩,⟨⟨d3,a0⟩,⟨h,M⟩⟩⟩⟩,⟨⟨⟨q,⟨u,F⟩⟩,⟨⟨a9,c0⟩,⟨U,b6⟩⟩⟩,⟨⟨a4,⟨b9,j⟩⟩,⟨⟨b0,D⟩,⟨f1,a6⟩⟩⟩⟩⟩,⟨⟨⟨⟨y,⟨d1,c2⟩⟩,⟨g8,⟨a2,P⟩⟩⟩,⟨⟨A,⟨f5,e5⟩⟩,⟨⟨a3,rowX63⟩,⟨e7,score62⟩⟩⟩⟩,⟨⟨⟨ucr,⟨ub3,ubn⟩⟩,⟨⟨ubd,ubg⟩,⟨plusboost63,plusqrr⟩⟩⟩,⟨⟨plusrcap,⟨plusrhi,plusrr4⟩⟩,⟨⟨plusrr6,plusrr8⟩,⟨plusv1,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem uD2k (r:Cell .qa o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .qa k l s a d o i b yy P R H T v)
 (Pay:ℤ) (rootLoc:R-T-(R-T)%4<=Pay):
 0<=4*k-2*l+1*a+2*d-1*o+1*(a%2)+17*i-5*b+4*yy+2*T+2*v+1*Pay:=by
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
 refine uDlx (Pay:=Pay) (rem67:=((R-T)%4)) (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%2)) (rB:=((xr+uu)%2)) (rC:=((xr)%2)) (rD:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r35;omega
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
 ·clear * - r45;omega
 ·clear * - r38;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r20 r8;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - ez;omega
 ·clear * - tv;omega
 ·clear * - tw;omega
 ·clear * - previous;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ex;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r32;omega
 ·clear * - score62;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - rootLoc r32 r30 na;omega
 ·clear * - r33 r0 r3 r5 r11;omega
 ·clear * - r41 r19 r43 r8;omega
 ·clear * - rootLoc;omega
 ·clear * - rootLoc na;omega
 ·clear * - rootLoc na;omega
 ·clear * - rootLoc na;omega
 ·clear * - rootLoc na;omega
 ·clear * - op;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end UnitCompanionQaRoot67
section UnitCompanionCharge67
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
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
private theorem uBjP (p:K[X]) (pn:p≠0):planeMap p≠0:=
 fun z=> pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
private theorem uAsi (x:L) (a b:K[X]):
    ext (planeMap a)*ext (planeMap b)=0 \/
      ord x (ext (planeMap a))<=ord x (ext (planeMap a)*ext (planeMap b)):=by
 by_cases za:ext (planeMap a)=0
 ·left;rw[za,zero_mul]
 by_cases zb:ext (planeMap b)=0
 ·left;rw[zb,mul_zero]
 right
 rw[ord_mul x za zb]
 have nn:0<=ord x (ext (planeMap b)):=by rw[ucj];positivity
 omega
theorem uAAM {D:ubN} {s:ubh D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (x:L) (Pn:A.P≠0):
  ord x (ext B.next)+2*min (ord x (ext (planeMap A.G)))
    (ord x (ext (planeMap (A.secondG B))))<=ord x (ext A.P):=by
 have cross:=A.cross_eq B
 have Wn:ext (planeMap (A.cross B))≠0:=by
  intro z
  have aux:=congrArg ext cross
  simp only[map_mul,map_pow,z,zero_pow (by decide:(2:ℕ)≠0),mul_zero] at aux
  exact (_root_.map_ne_zero ext).mpr Pn aux
 have order:ord x (ext A.P)=ord x (ext B.next)+2*ord x (ext (planeMap (A.cross B))):=by
  have h:=congrArg ext cross
  simp only[map_mul,map_pow] at h
  rw[h,ord_mul x ((_root_.map_ne_zero ext).mpr B.next_ne) (pow_ne_zero _ Wn),ord_pow x Wn]
  rfl
 have lc:=congrArg ext (congrArg planeMap (A.uAEZ B))
 simp only[map_add,map_mul] at lc
 have gn:=(_root_.map_ne_zero ext).mpr (uBjP _ (C_ne_zero.mpr A.gamma_ne))
 have nz:=mul_ne_zero gn Wn
 rw[lc] at nz
 have bound:=uhn x nz (uAsi x A.G B.den)
   (uAsi x (A.secondG B) A.layer.den)
 rw[←lc,ord_mul x gn Wn,uiZ x A.gamma,zero_add] at bound
 rw[order]
 omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open scoped Classical BigOperators
open ucs
set_option maxHeartbeats 2400000
set_option maxRecDepth 6400
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee exc:ℤ}
def ufH (c:Tag) (flag flat:Bool) (k l s a d o z i b yy P R H T v w fee Pay:ℤ):ℤ:=match c with
 | .ns => 0
 | .four => if flag then 0 else 4*k-1*l+2*a-1*z+13*i+2*v
 | .ha => 0
 | .eight => 15*k-3*l-13*s+5*a+13*d-7*o-3*z+50*i-24*b+13*yy+3*R+23*H
 | .eb => 14*k-9*l+12*s+10*a+8*d-11*o+24*z+24*i-12*b+12*H+12*v
 | .nq => 5*k-3*l-6*s+4*a+3*o-4*z+20*i-1*b+6*P-4*R+2*H+4*w
 | .qa => 0
 | .nr => if flat then 25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v else 0
 | _ => 0
theorem uArV {c:Tag} {flag active flat:Bool} {Pay:ℤ} (r:Cell c o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)
    (p:Prior c k l s a d o i b yy P R H T v)
    (det0:ulN c flag active (k+4*H) o l a g yy R T v w fee)
    (local66:e=1->i=0->a=1->∀ j:ℤ,h=4*j->2*j<m->m≤1)
    (common:c.zero=false->d+2*min g g₁<=P) (root:u2s c flat R T Pay)
    (exc0:0<=exc) (exc1:e=1->i=0->H=0->0<a->1<=exc):
    0 <= ufH c flag flat k l s a d o (a%2) i b yy P R H T v w fee Pay := by
  have pole0:e=1->i=0->a=1->h=0->m<=1:=by
   intro en iz an hn
   by_contra! hm
   exact (not_le.mpr hm) (local66 en iz an 0 (by clear * - hn;omega) (by omega))
  cases c with
  | nq => exact uBCl r p exc exc0 exc1 (common rfl) pole0
  | ns => exact le_refl (0:ℤ)
  | eb => exact uBCk r p
  | eight => exact uAkq r p det0
  | four =>
    cases flag
    ·exact uDBZ r p det0
    ·exact le_refl (0:ℤ)
  | ha => exact le_refl (0:ℤ)
  | qa => exact le_refl (0:ℤ)
  | nr =>
    cases flat
    ·exact le_refl (0:ℤ)
    ·exact uDBa r p (root rfl) (common rfl) local66
  | _ => exact le_refl (0:ℤ)
theorem uCMa {F:Type} (c:Tag) (flag flat:Bool) (set:Finset F) (k l s a d o z i b yy P R H T v w fee Pay:F->ℤ):
    (∑ x∈set,ufH c flag flat (k x) (l x) (s x) (a x) (d x) (o x) (z x) (i x) (b x) (yy x) (P x) (R x) (H x) (T x) (v x) (w x) (fee x) (Pay x))=
    ufH c flag flat (∑ x∈set,k x) (∑ x∈set,l x) (∑ x∈set,s x) (∑ x∈set,a x) (∑ x∈set,d x) (∑ x∈set,o x) (∑ x∈set,z x)
     (∑ x∈set,i x) (∑ x∈set,b x) (∑ x∈set,yy x) (∑ x∈set,P x) (∑ x∈set,R x) (∑ x∈set,H x) (∑ x∈set,T x)
     (∑ x∈set,v x) (∑ x∈set,w x) (∑ x∈set,fee x) (∑ x∈set,Pay x):=by
  cases c<;>cases flag<;>cases flat<;>simp only[ufH,Bool.false_eq_true,ite_false,ite_true,Finset.sum_const_zero,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]
theorem uCMZ (c:Tag) (flag flat:Bool) (k l s a d o z i b yy P R H T v w fee Pay j V₀ W₀ F₀ E₀:ℤ)
    (r:0<=ufH c flag flat k l s a d o z i b yy P R H T v w fee Pay) (ij:i<=j) (vv:v<=V₀) (ww:w<=W₀) (ff:fee<=F₀) (ef:Pay<=E₀):
    0<=ufH c flag flat k l s a d o z j b yy P R H T V₀ W₀ F₀ E₀:=by
  cases c<;>cases flag<;>cases flat<;>simp only[ufH,Bool.false_eq_true,ite_false,ite_true] at *<;>omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end UnitCompanionCharge67
