import ProximityPrize.SubmissionBinaryLower.TableDigits75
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
open ProximityPrize.SubmissionBinaryLower (n75)
open ProximityPrize.SubmissionBinaryLower.Ar85
open ProximityPrize.SubmissionBinaryLower.ue5
open ProximityPrize.SubmissionBinaryLower.IntSum67.Hdr74
open ProximityPrize.SubmissionBinaryLower.IntSum67.ubO
section UnitCompanionNs65
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem ab {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (j4:0<=b)
 (U:0<= -i+e)
 (d0:0<=1-e)
 (a0:0<=a)
 (d1:0<=z)
 (d4:0<=m)
 (a9:x6B o g m)
 (Q:0<=k+2*i-m)
 (w:0<= -2*d+o)
 (f3:0<=y)
 (b9:0<=1-y)
 (b0:0<=g₁)
 (b1:x7w a o i y)
 (a1:0<=zd)
 (x:0<= -d+P)
 (av:0<=d+P)
 (c5:xnX i R g P a o m y)
 (p:0<=k+3*i+T)
 (V:xKC l i o g m)
 (a3:bZm l i m)
 (u:xKv o g m a i R)
 (c:bZG s R zd T g₁)
 (b4:bZP a d o R g g₁ i e m)
 (A:x8G g a d i e m g₁)
 (F:0<=6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P):
 0<=2*k-1*l-2*s+1*o+8*i+2*P+1:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (ebd k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB rC)
   jFA
  (jP 21 (wYu 0x8c681be0f38e3985ca233bcf57dc0af) (jP 21 (jP 16 (wST 0x1a5ee009effcc087) (wST 0x1a5c3329effc0087)) (jP 18 (wJv 0x3c31c43e5f892) (jP 20 (jP 23 (wRA 0x343942b3e7f3800a7) (jD 262795 0x403fa122007c3d58e0a04b)) (jP 16 (jP 22 (jD 263179 0x361e047c90411eafa3851820f) (jD 394252 0xec1f023e658916f57c0f0a84f820f)) (jP 23 (jD 664588 0x5dc35cd0a55cf2c7bbf39ae1a1020f) (jD 394253 0x603ffca502640a10f4fc9f068cc820f)))))))
  ⟨⟨⟨⟨j4,⟨U,d0⟩⟩,⟨a0,⟨d1,d4⟩⟩⟩,⟨⟨a9,⟨Q,w⟩⟩,⟨⟨f3,b9⟩,⟨b0,b1⟩⟩⟩⟩,⟨⟨⟨a1,⟨x,av⟩⟩,⟨c5,⟨p,V⟩⟩⟩,⟨⟨a3,⟨u,c⟩⟩,⟨⟨b4,A⟩,⟨F,bad62⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
private theorem ai (r:Cell .ns o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:klv .ns k l s a d o i b yy P R H T v):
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
 have aA:=r.data.second_source
 have aC:=r.data.denominator
 have r18:=r.data.second_factor
 have av:=r.data.second_wronskian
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
 have aD:=r.tp
 have r39:=r.ro
 have r40:=r.one
 have r41:=r.sharp
 have aB:=r.sharper
 have tr:=r.tr
 have red:=r.red
 have yr0:=r.yr
 have hh:=r.hh
 have la:=r.large
 obtain ⟨r43,r44,r45,aw⟩:=r.nz rfl
 have nonzero:=pr.1 rfl
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 refine ab (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (y:=y) (g₁:=g₁) (zd:=zd) (P:=P) (rA:=((-yy+g)%2)) (rB:=((xr)%2)) (rC:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear*-r3;omega
 ·clear*-r0;omega
 ·clear*-r0;omega
 ·clear*-r5;omega
 ·clear*-;omega
 ·clear*-r9;omega
 ·clear*-r10 r8;omega
 ·clear*-r11;omega
 ·clear*-aA r18;omega
 ·clear*-r13;omega
 ·clear*-r13;omega
 ·clear*-r28;omega
 ·clear*-r6 r7;omega
 ·clear*-aC;omega
 ·clear*-r43;omega
 ·clear*-r44;omega
 ·clear*-aw r7 r8;omega
 ·clear*-aD;omega
 ·clear*-r12 r8;omega
 ·clear*-r10 r12 r8 r9;omega
 ·clear*-r20 r8;omega
 ·clear*-r18 r25;omega
 ·clear*-r18 av r41 r8;omega
 ·clear*-r18 av aB;omega
 ·clear*-nonzero;omega
theorem kMc (r:Cell .ns o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:klv .ns k l s a d o i b yy P R H T v):
 0<=2*k-1*l-2*s+1*o+8*i+2*P:=by
 have hpay:=ai r pr
 have parity:=r.par
 have deg:=r.data.second_factor
 omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end UnitCompanionNs65
section UnitCompanionNs67
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem aj {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (M:0<=i)
 (j4:0<=b)
 (j:0<=a-z)
 (N:0<=1-z)
 (a9:x6B o g m)
 (Q:0<=k+2*i-m)
 (e2:0<=1+2*d-o)
 (f3:0<=y)
 (b9:0<=1-y)
 (b1:x7w a o i y)
 (s2:0<=s)
 (x:0<= -d+P)
 (av:0<=d+P)
 (c5:xnX i R g P a o m y)
 (V:xKC l i o g m)
 (a3:bZm l i m)
 (u:xKv o g m a i R)
 (F:bZL k l s a d o z i b P)
 (ueO:0<=(-2)-(d+2*R+P)\/0<=(d+2*R+P)-(0))
 (ufF:0<=(-4)-(k-2*a)\/0<=(k-2*a)-(0))
 (plusintD:J4f d)
 (ubb:0<=1-a\/0<=a-3\/0<= -z):
 0<=k-l+d-z+5*i+P:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (ebd k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB rC)
   jFB
  (jP 14 (jP 19 (jD 934797 0x41c51a22f05e2c2c2c904bb9473dbc909c077) (jD 525448 0x2b012b1128d9ecf243e)) (jP 16 (jP 19 (jD 664206 0x560134a8f0f318d2aceae7b7112a603b) (wFr 0x32b048e7b3c205e)) (jP 18 (jP 13 (jD 394506 0x56a8b0d080b097bff2226fa) (jP 20 (jD 394251 0x3d16c49d16adedff6284401af) (jP 21 (jD 398348 0x9dae38e4e5edf83e6a420301af) (jP 21 (jD 263179 0xf4b551cf55eafb0a2201af) (jD 394252 0x3eab66448f7bffc79b2284501af))))) (jD 132615 0x42141dedfe0821c))))
  ⟨⟨⟨⟨M,j4⟩,⟨j,⟨N,a9⟩⟩⟩,⟨⟨Q,⟨e2,f3⟩⟩,⟨b9,⟨b1,s2⟩⟩⟩⟩,⟨⟨⟨x,⟨av,c5⟩⟩,⟨V,⟨a3,u⟩⟩⟩,⟨⟨F,⟨ueO,ufF⟩⟩,⟨plusintD,⟨ubb,bad62⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem kMg (r:Cell .ns o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:klv .ns k l s a d o i b yy P R H T v):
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
 have aC:=r.data.second_source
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
 have av:=r.par
 have r31:=r.s0
 have aA:=r.ke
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
 obtain ⟨r43,r44,aw,aB⟩:=r.nz rfl
 have nonzero:=pr.1 rfl
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have prev:=kMc r pr
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨h0,h1,h2,h3,h4,h5⟩:=he
 refine aj (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (y:=y) (g₁:=g₁) (zd:=zd) (P:=P) (rA:=((-yy+g)%2)) (rB:=((xr)%2)) (rC:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear*-r0;omega
 ·clear*-r3;omega
 ·clear*-r5;omega
 ·clear*-;omega
 ·clear*-r10 r8;omega
 ·clear*-r11;omega
 ·clear*-aC r18;omega
 ·clear*-r13;omega
 ·clear*-r13;omega
 ·clear*-r6 r7;omega
 ·clear*-r31;omega
 ·clear*-r43;omega
 ·clear*-r44;omega
 ·clear*-aB r7 r8;omega
 ·clear*-r12 r8;omega
 ·clear*-r10 r12 r8 r9;omega
 ·clear*-r20 r8;omega
 ·clear*-nonzero;omega
 ·clear*-aA av aw ex ey eu ez h0 h1 h2 h3 h4 h5;omega
 ·clear*-aA av aw ex ey eu ez h0 h1 h2 h3 h4 h5;omega
 ·clear*-;omega
 ·clear*-;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end UnitCompanionNs67
section UnitCompanionNrFlat67Part6
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
private def bKA:=tree85 jP (fun i=>[JSM,v00,wm0,wm1,v01,wm2,wm3,JSN,wm4,wm5,wm6,wm7,wm8,wm9,wma,wmb,wmc,wmd,wme,v03,v02,wmf].getD i JSM) (fun i=>[((fun t=>jD (t%268435456) (t >>> 28))),(wDt),(wa4),(wNX),(wDW),(wTu),(wMg),(wAO),(wK),(wA),(wAX),(wCb),(wFy),(wEh),(wOa),(wMn),(wFY),(wAm),(wED),(wBd),(wAe)].getD i ((fun t=>jD (t%268435456) (t >>> 28)))) ((fun t=>jD (t%268435456) (t >>> 28))) 7 5 5
set_option maxHeartbeats 14000000 in
theorem _c {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (M:0<=i)
 (j4:0<=b)
 (U:0<= -i+e)
 (a4:0<=H)
 (a0:0<=a)
 (j:0<=a-z)
 (N:0<=1-z)
 (d4:0<=m)
 (a9:x6B o g m)
 (Q:0<=k+2*i-m)
 (w:0<= -2*d+o)
 (e2:0<=1+2*d-o)
 (b9:0<=1-y)
 (b0:0<=g₁)
 (b1:x7w a o i y)
 (b3:0<=g)
 (a1:0<=zd)
 (n:0<=yy)
 (x:0<= -d+P)
 (aC:0<=d+P)
 (p:0<=k+3*i+T)
 (s3:x7U R e π₀)
 (L:x6X T π₀)
 (d6:bZN a i m π₀ e)
 (a3:bZm l i m)
 (b8:x7r a i R m)
 (I:bZd b m k i)
 (c:bZG s R zd T g₁)
 (b4:xeu a d o i R e m g₁)
 (A:xem a d i e m g₁)
 (b7:bZj k a R H xr)
 (b2:bZl l a o R g yr)
 (B:bZh l a o R g yr)
 (J:x74 a o R T g uu)
 (c8:0<=a-o-yy+R-g+zz)
 (r:x7y a o yy R g zz)
 (n3:0<=xr)
 (C:bZ2 yr uu zz)
 (q:0<=1+yy+v-g)
 (K:x8Y yy v g zz)
 (c0:x8T yy v g xr yr zz)
 (F:bZL k l s a d o z i b P)
 (d7:0<=1-rA)
 (d2:0<=yy+v-g+rA)
 (e0:0<=1-rB)
 (e1:0<=d)
 (j8:0<= -g)
 (n9:bZH H)
 (e9:0<=yy+g-rA)
 (q2:xf4 g g₁)
 (q4:J5E k o yy R g rA)
 (r7:bZY k o T g₁)
 (m4:J4i a o T g₁ rB)
 (aD:xbI k l s a d o z i b P R v yy)
 (aA:bZt k l s a d o z i b P R v yy)
 (aB:bZX k l s a d o z i b yy P R T v)
 (aG:xvs o d)
 (ubT:0<=1-i)
 (ubU:0<=1-b)
 (aH:xbs k i m)
 (ubk:bZR e g₁ o d)
 (ubg:bZb e g₁ o d)
 (ucA:bZn s)
 (ucR:xgw R g₁)
 (aI:bZO b a k R)
 (ubb:bZQ a z)
 (aw:bZM o g m i a R)
 (av:xvo R T)
 (aF:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0):False:=by
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (ebc k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB)
   jFC
  (jP 27 (jP 37 (jD 1328275 0x17f1da0e51739380c25cd0b1a8818b015f0110a50f020f11f6083ced7ba61d81bf) (wDt (n75 ["$+hXXX>{({t/z|h","i'=ekYRoR2cp5xz","LS5ur3+R`7]r@"]))) (jP 27 (jP 64 JSM (jP 23 (bKA (n75 ["EE\\Dn*dTmHDv[:j2(o6H","E5\\48Ir:Y`PCw9JK)bl}","VusbpNFHXi*?Zp6UsU0^","IYb?93E.&&D7.nX^v^7V","S^@ME:#a&QY*UD,jd}a9","w{s~h+\\{I=;2`~8^P>NU","|k('Qc@E3|:t0{#ndTO\\","Ug>R^}x23)}k/gD=*nTz","Z;lLymP{{S&9VR'9<G(X","ciAj,Y.@|$^L((i)j$@N","_cWqXlY5ri/_Apv1h<J)","AU}g%GQ#oPym/\\<()7pI","]7V|:K9Md`@W%;2$3'a#","}cGP,Ow@QF<;eLgo/A`D","#qU1?#V#h~?<,Q.L,6Mp","*k0k\\a@Xk@Z/fJ%*MOBI","JL*|'c,~snF59U(BE2?{","uOiw}(i)fQ6=|sh0KAtP","j5^#*s8)jhJ@5{'|3OHj","KNtC`^r_j~Pk>LoMqe^t",":Y|H7c?.W/&2*@M#u57W","[hjyuSa{"])) (bKA (n75 ["(GJ5CRZ'M3yagB{D2][0","QDJD;;jb'X9TtzARwF0(",".6DsC/s2pdA~#G7m]&A|","ON=lX~:4b|'dm1{Mo[<x","fy+eA72N6cW\\DoK0+Pp}","4OLMP3JdBThCse*b:.L{","Jql|hM))CCTM8p?dN539","zN`%^/H`OvVtva8QzA`I","]?}*gFa/lbtyHawmRF_G","~'\\~uV=@TtovBh|sM_y/","?*G6adEy{=Rc)O6+fguv","tXiMz8D<uItGaffQTY<{","NS@%G8u@;vV=LQUN$;H.","41662a`RBp_:9+k.~&2^",">2pZo(6rh{AB:|DsFI%U","%,*'mu0Dn7yz,\\_nBJ,*","{uL1/4:fz7l"])))) (bKA (n75 ["5PK@K.N>\\SUMB}2IvLAX","3.M%WN1K2w?oFp64WMl@","t]rk+6a5XC*p_F)t+nvB","9JE%1eARJtNP23VI&Z$Z","zjN)Bl1TZBs?CrJQA)[V","i\\E_taq?6b`aAb,Mh0h`","Qh]<c~G.<g*2psW5B{OE","YzGc)Cr;2<X^F{;QU3C>","2=VsUz4l5&]sZ}'sf/Cd",";$<kwCaGzN))\\v.xk(~=","&ltr=l&=*faL@bXt'L\\0","M|mvUAZkpqLgedr|9fN(","yB.w|'G7>e7tZ>tiE4#5","MrU2BkPfZb0Pp)K|5RO>","=oPF*J.]J4R~}>G]eE3?","RfB3GQWpA=kKlhgmU^$4","_pX|E3b8YUH,]bXr1SCd","FIed^m.,BkGCR]ZaOJ?{","*{CxJZ^C~P?rVnxj?qk~",">^'tMZ$>vmXCC\\+[PiQ'","D0v/IHmKo>`7:TD'Z/**",".)@P.3aO$dtQ,>m7I;pg","|(=<e8(8t6&T&3xQ7]q8","w]T)NY:{NYEYmp#U>AWS","LB~3EAb,V7MIta2fMj]H","LOhoD@[ruJq[6pnI@6?G","G8P|<jal)@o4>DHuFa'<","fr^Z>tPDXxmriU|]|^~K","2l<6tq,:8;v,LK)X7h15","[^a[oFd`u2"]))))
  ⟨⟨⟨⟨⟨⟨M,j4⟩,⟨U,a4⟩⟩,⟨⟨a0,j⟩,⟨N,d4⟩⟩⟩,⟨⟨⟨a9,Q⟩,⟨w,e2⟩⟩,⟨⟨b9,b0⟩,⟨b1,⟨b3,a1⟩⟩⟩⟩⟩,⟨⟨⟨⟨n,x⟩,⟨aC,p⟩⟩,⟨⟨s3,L⟩,⟨d6,a3⟩⟩⟩,⟨⟨⟨b8,I⟩,⟨c,b4⟩⟩,⟨⟨A,b7⟩,⟨b2,⟨B,J⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨c8,r⟩,⟨n3,C⟩⟩,⟨⟨q,K⟩,⟨c0,F⟩⟩⟩,⟨⟨⟨d7,d2⟩,⟨e0,e1⟩⟩,⟨⟨j8,n9⟩,⟨e9,⟨q2,q4⟩⟩⟩⟩⟩,⟨⟨⟨⟨r7,m4⟩,⟨aD,aA⟩⟩,⟨⟨aB,aG⟩,⟨ubT,⟨ubU,aH⟩⟩⟩⟩,⟨⟨⟨ubk,ubg⟩,⟨ucA,ucR⟩⟩,⟨⟨aI,ubb⟩,⟨aw,⟨av,aF⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 14000000 in
theorem _d {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (M:0<=i)
 (j4:0<=b)
 (U:0<= -i+e)
 (a4:0<=H)
 (a0:0<=a)
 (j:0<=a-z)
 (N:0<=1-z)
 (d4:0<=m)
 (a9:x6B o g m)
 (Q:0<=k+2*i-m)
 (w:0<= -2*d+o)
 (e2:0<=1+2*d-o)
 (b9:0<=1-y)
 (b0:0<=g₁)
 (b1:x7w a o i y)
 (b3:0<=g)
 (a1:0<=zd)
 (n:0<=yy)
 (x:0<= -d+P)
 (aC:0<=d+P)
 (p:0<=k+3*i+T)
 (s3:x7U R e π₀)
 (L:x6X T π₀)
 (d6:bZN a i m π₀ e)
 (a3:bZm l i m)
 (b8:x7r a i R m)
 (I:bZd b m k i)
 (c:bZG s R zd T g₁)
 (b4:xeu a d o i R e m g₁)
 (A:xem a d i e m g₁)
 (b7:bZj k a R H xr)
 (B:bZh l a o R g yr)
 (J:x74 a o R T g uu)
 (c8:0<=a-o-yy+R-g+zz)
 (n3:0<=xr)
 (C:bZ2 yr uu zz)
 (K:x8Y yy v g zz)
 (F:bZL k l s a d o z i b P)
 (d2:0<=yy+v-g+rA)
 (e0:0<=1-rB)
 (e1:0<=d)
 (j8:0<= -g)
 (n9:bZH H)
 (e9:0<=yy+g-rA)
 (q2:xf4 g g₁)
 (r9:bZk d g₁ P)
 (q4:J6Y k o yy R g rA)
 (r7:bZY k o T g₁)
 (m4:J4i a o T g₁ rB)
 (aD:xbI k l s a d o z i b P R v yy)
 (aA:bZt k l s a d o z i b P R v yy)
 (aB:bZX k l s a d o z i b yy P R T v)
 (aG:xvs o d)
 (ubT:0<=1-i)
 (ubU:0<=1-b)
 (aH:xbs k i m)
 (ucA:bZn s)
 (aw:bZM o g m i a R)
 (av:xvo R T)
 (aF:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0):False:=by
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (ebc k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB)
   jFD
  (jP 27 (wJs 0x9a7e578be1781e268ccd1433402e55447b123c062581bf3c9f6f81bf) (jP 27 (jP 56 v04 (jP 23 (jP 55 (wAD (n75 ["*\\\\soAX:.8`uL]r","RJLF7OQzZQNqo|6","5r^Fro9sdk>vL"])) (jD 1737623 (n75 ["+CPff&T9AK){W?P3","=B'4])N`g&5bM*#q","1xg7:W{Abt_pThd4","0[VH5[KYtkQ)Og"]))) (jP 55 (jP 26 (wZs 0x3403fdc013dc1e017e2025021cd9ebe5f4bec43d25841b98e47f00df678ea8005f) (jP 26 (wZ 0x2f8266a727fdcc0c217) (wAX (n75 ["5#2+BVA0eUmcNAq","{N%TlBs]?@HY~B6","|\\0F>{2(Cg{EM#}"])))) (wZ 0x2f8266a727fc0dbc317)))) (jP 58 (jP 56 v04 (jP 57 (jP 35 (wOa (n75 ["$])%SI~Rte1;E]CWz","2`j/m\\WEDg2:(w?W6","9/^gsnIKShp,c9L]W","IFOaf?1*xohgh&oI"])) (wOa (n75 ["$])%SI~Rte1;E]CWz","2/GnAR`_rc$J\\:4]5","O04|mUuazD8/11R}T",";xV+zq@d]K+Jml9S"]))) (jP 45 (wMk (n75 ["'Iixp.S7x=F5^Nm~55r","zc}BaQ?KT7d&9/7*$5^","BXP+pHHs5JLCTJj}{7"])) (wNL 0x163c21464460c24501d41d7649c1bfc7d85c85fb83106338bfcce00c114afd1cbf6)))) (jP 35 (jP 23 (wIE (n75 ["UYE4lMM6.KvI(&<8","@9AT~]k'qU):uk?h","{/NL<')o\\L@2<q\\2","54Q?%m=PZw9LhF"])) (jP 57 (jP 26 (wCK (n75 [".5zM8WT&|`whY05e3.JT","A?n)AqX.?L$]sZ1KG0WY","v6HfUb::),@V}hR6^|"])) (jP 47 (wHe (n75 ["=JK#n8+HzO.C9ILhh;","R8;=.pf|S*}l9&u[$G","'e#'5.Uxa\\M*&<w,"])) (jP 26 v05 (wIA (n75 ["09}.+v4EZxA+k[UM8>R","D%|0^RwF=KB5,,Sfpsa","DqzkbeyO7PLVt|HjT<"]))))) (jP 26 (jP 47 v06 (jP 45 (jP 52 (wMg (n75 ["%5D0):yp_65.c~R<","$MgXBuA>t21~'TfA","|+kFnk2mVb%X{m+"])) (wL8 (n75 ["r*)THOFh&YeEHwJfi_{E","QNB0i]FPkQWF2tlO+vgz","lHrbkfG}%@?B(~t*8wm"]))) (wBN (n75 ["<qz.O4ef<}EwZ:Y$37S","xBMqfG6`IhUNK~*]3bS","w9XdF80rCQC{/]SGh8"])))) (jP 47 v06 (jP 26 v05 (jD 2278552 (n75 ["(#A1E.(RwXpM9mZ>;$?Q","rzCNCjZ4`xp`$qpbM_B#","C>,3]Q'u1HjYUoJU\\HM]","Q\\u#x#e7D+}P<b}~^\\F*"]))))))) (wEI (n75 ["(m@LlYC.Ehjp,Ld\\C*","KVX/XL_|0/f)z9%W]I","Fc~t=y.YqIQ/]C@w"]))))))
  ⟨⟨⟨⟨⟨M,⟨j4,U⟩⟩,⟨⟨a4,a0⟩,⟨j,N⟩⟩⟩,⟨⟨⟨d4,a9⟩,⟨Q,w⟩⟩,⟨⟨e2,b9⟩,⟨b0,b1⟩⟩⟩⟩,⟨⟨⟨b3,⟨a1,n⟩⟩,⟨⟨x,aC⟩,⟨p,s3⟩⟩⟩,⟨⟨⟨L,d6⟩,⟨a3,b8⟩⟩,⟨⟨I,c⟩,⟨b4,A⟩⟩⟩⟩⟩,⟨⟨⟨⟨b7,⟨B,J⟩⟩,⟨⟨c8,n3⟩,⟨C,K⟩⟩⟩,⟨⟨⟨F,d2⟩,⟨e0,e1⟩⟩,⟨⟨j8,n9⟩,⟨e9,q2⟩⟩⟩⟩,⟨⟨⟨r9,⟨q4,r7⟩⟩,⟨⟨m4,aD⟩,⟨aA,aB⟩⟩⟩,⟨⟨⟨aG,ubT⟩,⟨ubU,aH⟩⟩,⟨⟨ucA,aw⟩,⟨av,aF⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 14000000 in
theorem _f {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (M:0<=i)
 (j4:0<=b)
 (U:0<= -i+e)
 (a4:0<=H)
 (a0:0<=a)
 (j:0<=a-z)
 (N:0<=1-z)
 (d4:0<=m)
 (a9:x6B o g m)
 (Q:0<=k+2*i-m)
 (w:0<= -2*d+o)
 (e2:0<=1+2*d-o)
 (b9:0<=1-y)
 (b0:0<=g₁)
 (b1:x7w a o i y)
 (b3:0<=g)
 (a1:0<=zd)
 (n:0<=yy)
 (x:0<= -d+P)
 (aC:0<=d+P)
 (p:0<=k+3*i+T)
 (s3:x7U R e π₀)
 (L:x6X T π₀)
 (d6:bZN a i m π₀ e)
 (a3:bZm l i m)
 (b8:x7r a i R m)
 (I:bZd b m k i)
 (c:bZG s R zd T g₁)
 (b4:xeu a d o i R e m g₁)
 (A:xem a d i e m g₁)
 (b7:bZj k a R H xr)
 (b2:bZl l a o R g yr)
 (B:bZh l a o R g yr)
 (J:x74 a o R T g uu)
 (c8:0<=a-o-yy+R-g+zz)
 (r:x7y a o yy R g zz)
 (n3:0<=xr)
 (C:bZ2 yr uu zz)
 (q:0<=1+yy+v-g)
 (K:x8Y yy v g zz)
 (c0:x8T yy v g xr yr zz)
 (F:bZL k l s a d o z i b P)
 (d7:0<=1-rA)
 (d2:0<=yy+v-g+rA)
 (e0:0<=1-rB)
 (e1:0<=d)
 (j8:0<= -g)
 (n9:bZH H)
 (e9:0<=yy+g-rA)
 (q2:xf4 g g₁)
 (r9:bZk d g₁ P)
 (q4:bZr k o yy R g rA)
 (r7:bZY k o T g₁)
 (m4:J4i a o T g₁ rB)
 (aD:xbI k l s a d o z i b P R v yy)
 (aA:bZt k l s a d o z i b P R v yy)
 (aB:bZX k l s a d o z i b yy P R T v)
 (aG:xvs o d)
 (ubT:0<=1-i)
 (ubU:0<=1-b)
 (aH:xbs k i m)
 (ubk:bZR e g₁ o d)
 (ubg:bZb e g₁ o d)
 (ucA:bZn s)
 (ucR:xgw R g₁)
 (aI:bZO b a k R)
 (ubb:bZQ a z)
 (aw:bZM o g m i a R)
 (av:xvo R T)
 (aF:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0):False:=by
 obtain q4|q4:=q4
 ·exact _c M j4 U a4 a0 j N d4 a9 Q w e2 b9 b0 b1 b3 a1 n x aC p s3 L d6 a3 b8 I c b4 A b7 b2 B J c8 r n3 C q K c0 F d7 d2 e0 e1 j8 n9 e9 q2 q4 r7 m4 aD aA aB aG ubT ubU aH ubk ubg ucA ucR aI ubb aw av aF
 ·exact _d M j4 U a4 a0 j N d4 a9 Q w e2 b9 b0 b1 b3 a1 n x aC p s3 L d6 a3 b8 I c b4 A b7 B J c8 n3 C K F d2 e0 e1 j8 n9 e9 q2 r9 q4 r7 m4 aD aA aB aG ubT ubU aH ucA aw av aF
set_option maxHeartbeats 14000000 in
theorem _h {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (M:0<=i)
 (j4:0<=b)
 (U:0<= -i+e)
 (a4:0<=H)
 (a0:0<=a)
 (j:0<=a-z)
 (d1:0<=z)
 (N:0<=1-z)
 (d4:0<=m)
 (a9:x6B o g m)
 (Q:0<=k+2*i-m)
 (w:0<= -2*d+o)
 (e2:0<=1+2*d-o)
 (b9:0<=1-y)
 (b0:0<=g₁)
 (b1:x7w a o i y)
 (b3:0<=g)
 (a1:0<=zd)
 (n:0<=yy)
 (x:0<= -d+P)
 (aD:0<=d+P)
 (p:0<=k+3*i+T)
 (s3:x7U R e π₀)
 (L:x6X T π₀)
 (d6:bZN a i m π₀ e)
 (a3:bZm l i m)
 (b8:x7r a i R m)
 (I:bZd b m k i)
 (c:bZG s R zd T g₁)
 (b4:xeu a d o i R e m g₁)
 (A:xem a d i e m g₁)
 (b7:bZj k a R H xr)
 (b2:bZl l a o R g yr)
 (B:bZh l a o R g yr)
 (J:x74 a o R T g uu)
 (c8:0<=a-o-yy+R-g+zz)
 (r:x7y a o yy R g zz)
 (n3:bZ9 xr yr)
 (C:bZ2 yr uu zz)
 (q:0<=1+yy+v-g)
 (K:x8Y yy v g zz)
 (c0:x8T yy v g xr yr zz)
 (F:bZL k l s a d o z i b P)
 (d7:0<=1-rA)
 (d2:0<=yy+v-g+rA)
 (e0:0<=1-rB)
 (e1:0<=d)
 (j8:0<= -g)
 (n9:bZH H)
 (e9:0<=yy+g-rA)
 (q2:xf4 g g₁)
 (r9:bZk d g₁ P)
 (l9:x_D k a z i)
 (q4:bZr k o yy R g rA)
 (r7:bZY k o T g₁)
 (m4:J4i a o T g₁ rB)
 (aF:xbI k l s a d o z i b P R v yy)
 (aB:bZt k l s a d o z i b P R v yy)
 (aC:bZX k l s a d o z i b yy P R T v)
 (ubc:bZC a e i m k z)
 (aH:xvs o d)
 (ubT:0<=1-i)
 (ubU:0<=1-b)
 (aI:xbs k i m)
 (ubk:bZR e g₁ o d)
 (ubg:bZb e g₁ o d)
 (ucA:bZn s)
 (ucR:xgw R g₁)
 (aJ:bZO b a k R)
 (ubb:bZQ a z)
 (aw:bZM o g m i a R)
 (av:xvo R T)
 (aA:xvz R T)
 (aG:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0):False:=by
 obtain n3|n3:=n3
 ·exact K8P M j4 U a4 a0 j d1 N d4 a9 Q w e2 b9 b0 b1 b3 a1 n x aD p s3 L d6 a3 b8 I c b4 A b7 b2 B J c8 r n3 C K c0 F d2 e0 e1 j8 n9 e9 q2 r9 l9 q4 r7 m4 aF aB aC ubc aH ubT ubU aI ubk ubg ucA ucR aJ ubb aw av aA aG
 ·exact _f M j4 U a4 a0 j N d4 a9 Q w e2 b9 b0 b1 b3 a1 n x aD p s3 L d6 a3 b8 I c b4 A b7 b2 B J c8 r n3 C q K c0 F d7 d2 e0 e1 j8 n9 e9 q2 r9 q4 r7 m4 aF aB aC aH ubT ubU aI ubk ubg ucA ucR aJ ubb aw av aG
set_option maxHeartbeats 14000000 in
theorem _j {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (M:0<=i)
 (j4:0<=b)
 (U:0<= -i+e)
 (a4:0<=H)
 (a0:0<=a)
 (j:0<=a-z)
 (d1:0<=z)
 (N:0<=1-z)
 (d4:0<=m)
 (a9:x6B o g m)
 (Q:0<=k+2*i-m)
 (w:0<= -2*d+o)
 (e2:0<=1+2*d-o)
 (b9:0<=1-y)
 (b0:0<=g₁)
 (b1:x7w a o i y)
 (b3:0<=g)
 (a1:0<=zd)
 (n:0<=yy)
 (x:0<= -d+P)
 (aD:0<=d+P)
 (p:0<=k+3*i+T)
 (s3:x7U R e π₀)
 (L:x6X T π₀)
 (d6:bZN a i m π₀ e)
 (a3:bZm l i m)
 (b8:x7r a i R m)
 (I:bZd b m k i)
 (c:bZG s R zd T g₁)
 (b4:xeu a d o i R e m g₁)
 (A:xem a d i e m g₁)
 (b7:bZj k a R H xr)
 (b2:bZl l a o R g yr)
 (B:bZh l a o R g yr)
 (J:x74 a o R T g uu)
 (c8:0<=a-o-yy+R-g+zz)
 (r:x7y a o yy R g zz)
 (n3:bZ9 xr yr)
 (C:bZ2 yr uu zz)
 (q:0<=1+yy+v-g)
 (K:x8Y yy v g zz)
 (c0:x8T yy v g xr yr zz)
 (F:bZL k l s a d o z i b P)
 (d7:0<=1-rA)
 (d2:0<=yy+v-g+rA)
 (e0:0<=1-rB)
 (e1:x8v d)
 (j8:0<= -g)
 (n9:bZH H)
 (e9:0<=yy+g-rA)
 (q2:xf4 g g₁)
 (r9:bZk d g₁ P)
 (l9:x_D k a z i)
 (q4:bZr k o yy R g rA)
 (r7:bZY k o T g₁)
 (m4:J4i a o T g₁ rB)
 (aF:xbI k l s a d o z i b P R v yy)
 (aB:bZt k l s a d o z i b P R v yy)
 (aC:bZX k l s a d o z i b yy P R T v)
 (ubc:bZC a e i m k z)
 (aH:xvs o d)
 (ubT:0<=1-i)
 (ubU:0<=1-b)
 (aI:xbs k i m)
 (ubk:bZR e g₁ o d)
 (ubg:bZb e g₁ o d)
 (ucA:bZn s)
 (ucR:xgw R g₁)
 (aJ:bZO b a k R)
 (ubb:bZQ a z)
 (aA:bZM o g m i a R)
 (aw:xvo R T)
 (av:xvz R T)
 (aG:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0):False:=by
 obtain e1|e1:=e1
 ·linarith only[a9,d4,e1,e2,j8]
 ·exact _h M j4 U a4 a0 j d1 N d4 a9 Q w e2 b9 b0 b1 b3 a1 n x aD p s3 L d6 a3 b8 I c b4 A b7 b2 B J c8 r n3 C q K c0 F d7 d2 e0 e1 j8 n9 e9 q2 r9 l9 q4 r7 m4 aF aB aC ubc aH ubT ubU aI ubk ubg ucA ucR aJ ubb aA aw av aG
private def bKB:=tree85 jP (fun i=>[v07,wmg,wmh,wmi,wmj,wmk].getD i v07) (fun i=>[(wA),(wBR),(wU4),(wXE),((fun t=>jD (t%268435456) (t >>> 28))),(wJ),(wE),(wCr),(wFb),(wCd),(wM),(wOF),(wAc),(wAW),(wEC),(wAb),(wC),(wAO),(wEn),(wGr),(wAi),(wAz),(wDL),(wEi),(wZ),(wA0),(waQ)].getD i (wA)) (wA) 7 3 5
set_option maxHeartbeats 14000000 in
theorem _k {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (M:0<=i)
 (j4:0<=b)
 (U:0<= -i+e)
 (d0:0<=1-e)
 (a4:0<=H)
 (a0:0<=a)
 (j:0<=a-z)
 (d1:0<=z)
 (N:0<=1-z)
 (d4:0<=m)
 (a9:x6B o g m)
 (Q:0<=k+2*i-m)
 (w:0<= -2*d+o)
 (e2:0<=1+2*d-o)
 (b9:0<=1-y)
 (b0:0<=g₁)
 (b1:x7w a o i y)
 (a1:0<=zd)
 (n:0<=yy)
 (x:0<= -d+P)
 (aC:0<=d+P)
 (p:0<=k+3*i+T)
 (s3:x7U R e π₀)
 (L:x6X T π₀)
 (d6:bZN a i m π₀ e)
 (a3:bZm l i m)
 (b8:x7r a i R m)
 (I:bZd b m k i)
 (c:bZG s R zd T g₁)
 (b4:xeu a d o i R e m g₁)
 (A:xem a d i e m g₁)
 (b7:bZj k a R H xr)
 (b2:bZl l a o R g yr)
 (B:bZh l a o R g yr)
 (J:x74 a o R T g uu)
 (c8:0<=a-o-yy+R-g+zz)
 (r:x7y a o yy R g zz)
 (n3:bZ9 xr yr)
 (C:bZ2 yr uu zz)
 (q:0<=1+yy+v-g)
 (K:x8Y yy v g zz)
 (c0:x8T yy v g xr yr zz)
 (F:bZL k l s a d o z i b P)
 (d7:0<=1-rA)
 (d2:0<=yy+v-g+rA)
 (e0:0<=1-rB)
 (e1:x8v d)
 (j8:0<= -1+g)
 (e9:0<=yy+g-rA)
 (q2:xf4 g g₁)
 (r9:0<= -d+2*g₁-P)
 (l9:x_D k a z i)
 (q4:bZr k o yy R g rA)
 (r7:J6l k o T g₁)
 (m4:J4i a o T g₁ rB)
 (aD:xbI k l s a d o z i b P R v yy)
 (aA:bZt k l s a d o z i b P R v yy)
 (aB:bZX k l s a d o z i b yy P R T v)
 (ubc:bZC a e i m k z)
 (aG:xvs o d)
 (ubT:0<=1-i)
 (ubU:0<=1-b)
 (aH:xbs k i m)
 (ubk:bZR e g₁ o d)
 (ucA:0<=(s)-(1))
 (ubZ:bZi P d g g₁)
 (ucR:J78 R g₁)
 (aI:bZO b a k R)
 (aw:bZM o g m i a R)
 (av:xvo R T)
 (aF:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0):False:=by
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (ebc k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB)
   jFE
  (bKB (n75 ["0{#2N<Y.N?d*HboPGSMj","h{cV5&Ft+Q1N_P_)ivl|","y%c=u3^p&mWl3NltJr,H","Qs=`(6;^{Djsbn+;X92r","d%cv64rPYh}1*wv@&x<d","Vz:hpVP[|D,FUP8[MR}S","<r0Ho;,cF)'q]t.;gb_/","QzCyw[Mz.[H19p1+pjsw","SsTyK$=4]aaJ8)cFb]NT","wxJigf#0xA.0<gv'ENI)","xW1_+Y_6,Azx+H^N9MF=","M09ZwvA&\\6E6V/Vh},G*","q`1|Gru4`P[FBh,v3<i=","5=p7F=G6=Qo`rtlahK9?","x@*0&s%W`ye9f(<b|?|j",">Ika,xRJ2TViQeSgj1gy","{utq.,r9{;=n3AZz?,{#","~OC{IJ=ev0%%wQU}bz@=","#R@yVaWT%vvUF_33.NyX",".mZ%+d\\}X5\\lDmuF&^.+","l1@$jhT9&?qR(4vO|Pd&","iFi6;PGQzE%P>>/|MtbG","iEENEfVHg.S`1.J~?f_{",",O=6+D\\xKK8gMNfGkf9j","pu^PF6t3&Y9OS$W)/?d:","PD0MV=Rpup^4@Yy$W&`[","KB4,*#.keV&JP4u0~WH(","moFx7z(DU^$hg8o.X$l)","%Mb:4s&@owc;kpC%Tk:~","aXlUGoEDHRsNuq(YX=[i","1&%U8weOwa+q;uCm#ke5","IzGJP7k5NjE1Vq5#9'qQ","VJ9NYqp[Ui%2FHQ4*3>Y",";Upc8?~]=^al\\2T{mCpE","|u;8oBS+(FM~J^oywOJR","ngH3Sdz9SRA[]}TuH/*w","I&DNA/[<>6O[8[\\#\\e4&","l8i+)?.U;y|A::UoP]NN","0=x5FpapWMg_:A=zTN{K","J;}#mV,|]NCNGh\\Nhj5I","n4&PO_Si)=2WvDZxu<~k","<if8wM_MAHe&[FK}_z@X","Y6s(%newK/gL=Sw'xXxF","u,I3Vh2?BFnQ3_L[>%FY","@&^*YeWOuzXZsBT]t^2J","06BUyP~vVFtVM}%$]y0$","iH4ONF)]H'l;*tr\\$5?O","~;Z*#DFGBPY7MLVB1@(r","A~{D[5)/lA\\e1@SDYI0_","H@mFQn\\=fW*ak>>3|I$t","'RLkHnD@kD_`AGn=kFAX","Pqh;Oo/:Q8;Ud\\Yf%6o.","*uz\\P+N4SK~Sdoh5LqFo","eg9%N^J](DA;IxrSgG0~","\\LNXF5N%2|Bz7>}/h8xH","Yg(1Jr4bD)'ON+J.yjeh","9Z=(o/i#1%z0Y=B.39AA","BM}Z,7:Vl@zg<lY=|cH(","Hcr\\'L~a5{?^L6izB6mX","\\Fnce}g)D=W?k30)#7Hn","<Uc]9au8s{S092fC,^Sg","~U<yR=v5G#~U<I;c4cPX","$1T7f+ikyc=0k69cDt&Y","T<>;4;M'*&7eK.16j}<z","8D[BXIVDLI*csjGn>z%"]))
  ⟨⟨⟨⟨⟨⟨M,j4⟩,⟨U,d0⟩⟩,⟨⟨a4,a0⟩,⟨j,d1⟩⟩⟩,⟨⟨⟨N,d4⟩,⟨a9,Q⟩⟩,⟨⟨w,e2⟩,⟨b9,⟨b0,b1⟩⟩⟩⟩⟩,⟨⟨⟨⟨a1,n⟩,⟨x,aC⟩⟩,⟨⟨p,s3⟩,⟨L,⟨d6,a3⟩⟩⟩⟩,⟨⟨⟨b8,I⟩,⟨c,b4⟩⟩,⟨⟨A,b7⟩,⟨b2,⟨B,J⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨c8,r⟩,⟨n3,C⟩⟩,⟨⟨q,K⟩,⟨c0,⟨F,d7⟩⟩⟩⟩,⟨⟨⟨d2,e0⟩,⟨e1,j8⟩⟩,⟨⟨e9,q2⟩,⟨r9,⟨l9,q4⟩⟩⟩⟩⟩,⟨⟨⟨⟨r7,m4⟩,⟨aD,aA⟩⟩,⟨⟨aB,ubc⟩,⟨aG,⟨ubT,ubU⟩⟩⟩⟩,⟨⟨⟨aH,ubk⟩,⟨ucA,ubZ⟩⟩,⟨⟨ucR,aI⟩,⟨aw,⟨av,aF⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
private def bKC:=tree85 jP (fun i=>[v08,JSO,wml,wmm].getD i v08) (fun i=>[((fun t=>jD (t%268435456) (t >>> 28))),(wD7),(wAD),(wBH),(wDr),(wIE),(wAG),(wCj),(wIk),(wAA),(wIw),(wAQ),(wZs),(wEl),(wDX),(wZ),(wPM),(wB6),(wQz),(wAZ),(wEK),(wDf),(wBM),(wK),(wFk)].getD i ((fun t=>jD (t%268435456) (t >>> 28)))) ((fun t=>jD (t%268435456) (t >>> 28))) 6 2 5
set_option maxHeartbeats 14000000 in
theorem _o {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (M:0<=i)
 (j4:0<=b)
 (U:0<= -i+e)
 (d0:0<=1-e)
 (a4:0<=H)
 (a0:0<=a)
 (j:0<=a-z)
 (d1:0<=z)
 (N:0<=1-z)
 (d4:0<=m)
 (a9:x6B o g m)
 (Q:0<=k+2*i-m)
 (w:0<= -2*d+o)
 (e2:0<=1+2*d-o)
 (b9:0<=1-y)
 (b0:0<=g₁)
 (b1:x7w a o i y)
 (a1:0<=zd)
 (n:0<=yy)
 (x:0<= -d+P)
 (aD:0<=d+P)
 (p:0<=k+3*i+T)
 (s3:x7U R e π₀)
 (L:x6X T π₀)
 (d6:bZN a i m π₀ e)
 (a3:bZm l i m)
 (b8:x7r a i R m)
 (I:bZd b m k i)
 (c:bZG s R zd T g₁)
 (b4:xeu a d o i R e m g₁)
 (A:xem a d i e m g₁)
 (b7:bZj k a R H xr)
 (b2:bZl l a o R g yr)
 (B:bZh l a o R g yr)
 (J:x74 a o R T g uu)
 (c8:0<=a-o-yy+R-g+zz)
 (r:x7y a o yy R g zz)
 (n3:bZ9 xr yr)
 (C:bZ2 yr uu zz)
 (q:0<=1+yy+v-g)
 (K:x8Y yy v g zz)
 (c0:x8T yy v g xr yr zz)
 (F:bZL k l s a d o z i b P)
 (d7:0<=1-rA)
 (d2:0<=yy+v-g+rA)
 (e0:0<=1-rB)
 (e1:x8v d)
 (j8:0<= -1+g)
 (e9:0<=yy+g-rA)
 (q2:xf4 g g₁)
 (r9:0<= -d+2*g₁-P)
 (l9:x_D k a z i)
 (q4:bZr k o yy R g rA)
 (r7:bZY k o T g₁)
 (m4:J4i a o T g₁ rB)
 (aF:xbI k l s a d o z i b P R v yy)
 (aB:bZt k l s a d o z i b P R v yy)
 (aC:bZX k l s a d o z i b yy P R T v)
 (ubc:bZC a e i m k z)
 (aH:xvs o d)
 (ubT:0<=1-i)
 (ubU:0<=1-b)
 (aI:xbs k i m)
 (ubk:bZR e g₁ o d)
 (ucA:0<=(s)-(1))
 (ubZ:bZi P d g g₁)
 (ucR:J78 R g₁)
 (aJ:bZO b a k R)
 (ubb:bZQ a z)
 (av:bZM o g m i a R)
 (aA:xvo R T)
 (aw:xvz R T)
 (aG:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0):False:=by
 obtain r7|r7:=r7
 ·exact _k M j4 U d0 a4 a0 j d1 N d4 a9 Q w e2 b9 b0 b1 a1 n x aD p s3 L d6 a3 b8 I c b4 A b7 b2 B J c8 r n3 C q K c0 F d7 d2 e0 e1 j8 e9 q2 r9 l9 q4 r7 m4 aF aB aC ubc aH ubT ubU aI ubk ucA ubZ ucR aJ av aA aG
 ·exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
    (ebc k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB)
   jFF
    (bKC (n75 ["CX'+$eU$jUHF+k,v#1#0","5L?LM'4ql:Tfh\\i5CpWI",",6GxcU%T/H^8CAQkXY,[","jcfN2nCDj,j3u@3ou@b7","7E%#2CCj1m&D$SeA92*h","pyH$ZZV3,f<)sx;_kZHL","5{Z0sAYW3'mKY;f#AB(Y","eM=2'uI0lt%1R7z/H)}N","d_jh@C:Ll0x/3Gh,15/a","mDATJrbt&Jq\\ydP&a<jN","#4Yc<R2)OpmcWcT&dO*h","#0h28d~mlFmcT0L:Bf]c","sKb029C&GqB2M*ZN>9nP","JDtU@L?e)'=R>B`fD^U^","yz_NtAQCtj&BA5:E{ZI}","4fJS+3$z~1@vD;d,AJ|s","#R/&$RcX?xvz].&ouKqy","m:?VHzNgYV+}wIrK#H{D","YpSEw`iR:pB)\\KR,]PnM","4{NuZb*EXoywO%FY%xex","zv=EboV7dpowYmpkO:ud","la%sO/|:Az<6+{oZtt8Q","/zsCcGas&Cxo53BeD'Mi","m(mC/?f^~}9(9]ht&r\\n","I)S83'*bX9mHCcm(\\6rR","kH%u;IFL9JW?acaA@;_J","8^h9gxQA6sgn/8dbj}K8","a7|zin:r;BzA[jwq0[cV","Q~Bsl<RZ#r%9yKn)m@/#","u'I`W./vOzBq5r,Tj8oW","3*G%'4fUH,y@%h4^jt\\C","*\\@~RZT;DPzgfK@9mp@p","`i{gs/\\H])Zj/`B%Fcn*","eRl?qvNxL**3kQxfiV5#","6D>?pNmc:1:Q^z&Ft%tw","T@?aICNRri=O|dl8Kz^H","[g^```<Y[u@+}+i_+b?a","1R>?IPbhnonKs_H+Ay`E","*Nba{hOgvEAWZbGI~(sZ","Y|@9=c\\Njof,h<w4#]DE",".JS(*R.zP~'F9d;V8CvC","}pI;YmYK&ouG0FuS'e$Y","#DTQ}dt*lq1pe;{et:S7","ubxHlZ<)2{P9Sw'N}\\#3","kTHAkUD:_o,'aokVbXaI","OOsh?aH_?T7r0r.$t]Sk","^y;2~r>|eeONOTTRbxBX","$*x'pL^7?cP`^oQ%ysjV","jbOGnNNzb>kCM+YR38nB","N*~L9K\\?Q($:.^/jDd:g","wv3JfQak7$(J{T^j+W:G","yI~Y*A+lEvJMK{V&6^&e","$foVc?e=<V3kowF*EPZ]","r;ZfgEu[Z,e@hn~^rdk/","$S<V'QC{dsE*9+grnJ1Q","3s|X14ztcr2SI5HVLzEQ","_<AV^OdUr]^KgTn+m~$+","cUqSj]woAZdvLeP;xZYT","*Wx6jz&LK*='wms{/qPT","u$*WBJ9?g^]sX@%,daOO","D\\wSMFm37k[(khFh@I<4","ieV\\<NHitVW[}T1JM^@Y","t,<KAaXFctt~n)q1x\\>`","_x]nEeT/Nn>V~a2D[tTY","I4<*3,eFb]2}4m*Y75k$","nU@L~3~hoTZ3)A,8z]qN","M\\)1eb0:lpV'2aaWrlC{","T():#5du[g/W+J$i(D'f","{/6Mdmyp3g<n;l'*,^dR","4ONS|%GabY<@<oWDiLX(","::qBp|A/X(v>g)La]GWt","tYr)<AzOAgm6N)rOKz.:","QB'uDtOv%7sAe3k4l[[h","De8XQ1:/W$2Q|d(0ueU?","tAo|4mXug}<'~wo>CzUq","x;rZo#9[%O^>}UhZ$2iT",",yjccM(G\\V"]))
    ⟨⟨⟨⟨⟨⟨M,j4⟩,⟨U,d0⟩⟩,⟨⟨a4,a0⟩,⟨j,d1⟩⟩⟩,⟨⟨⟨N,d4⟩,⟨a9,Q⟩⟩,⟨⟨w,e2⟩,⟨b9,b1⟩⟩⟩⟩,⟨⟨⟨⟨a1,n⟩,⟨x,aD⟩⟩,⟨⟨p,s3⟩,⟨L,d6⟩⟩⟩,⟨⟨⟨a3,b8⟩,⟨I,c⟩⟩,⟨⟨b4,A⟩,⟨b7,b2⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨B,J⟩,⟨c8,r⟩⟩,⟨⟨n3,C⟩,⟨q,c0⟩⟩⟩,⟨⟨⟨F,d2⟩,⟨e1,j8⟩⟩,⟨⟨e9,q2⟩,⟨r9,l9⟩⟩⟩⟩,⟨⟨⟨⟨r7,aF⟩,⟨aB,aC⟩⟩,⟨⟨ubc,aH⟩,⟨ubT,ubU⟩⟩⟩,⟨⟨⟨aI,ucA⟩,⟨ubZ,ucR⟩⟩,⟨⟨aJ,ubb⟩,⟨av,⟨aw,aG⟩⟩⟩⟩⟩⟩⟩
    (by decide +kernel)
private def bKD:=tree85 jP (fun i=>[v09,wmn].getD i v09) (fun i=>[(wAY),(wFL),(wM5),(wFa),(wAQ),(wC2),(wCe),(wV),(wTE),(wDv),(wBH),(wAa),(wAK),(wMV),(wEs),(wTk),(wBV),(waZ),(wDb),(wF2),(wAD),(wDD),(wOT),(wC),(wE2),(wA),(wCO),(wM),(wCM),(wS),(wJ),(wE),(wZs),(wAX),(wBI),(wHs),(wBm),(wAN),(wAw)].getD i (wAY)) (wAY) 6 1 6
set_option maxHeartbeats 14000000 in
theorem _p {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (M:0<=i)
 (j4:0<=b)
 (U:0<= -i+e)
 (d0:0<=1-e)
 (a4:0<=H)
 (a0:0<=a)
 (j:0<=a-z)
 (d1:0<=z)
 (N:0<=1-z)
 (d4:0<=m)
 (a9:x6B o g m)
 (Q:0<=k+2*i-m)
 (w:0<= -2*d+o)
 (e2:0<=1+2*d-o)
 (b9:0<=1-y)
 (b0:0<=g₁)
 (b1:x7w a o i y)
 (a1:0<=zd)
 (n:0<=yy)
 (x:0<= -d+P)
 (aC:0<=d+P)
 (p:0<=k+3*i+T)
 (s3:x7U R e π₀)
 (L:x6X T π₀)
 (d6:bZN a i m π₀ e)
 (a3:bZm l i m)
 (b8:x7r a i R m)
 (I:bZd b m k i)
 (c:bZG s R zd T g₁)
 (b4:xeu a d o i R e m g₁)
 (A:xem a d i e m g₁)
 (b7:bZj k a R H xr)
 (b2:bZl l a o R g yr)
 (B:bZh l a o R g yr)
 (J:x74 a o R T g uu)
 (c8:0<=a-o-yy+R-g+zz)
 (r:x7y a o yy R g zz)
 (n3:bZ9 xr yr)
 (C:bZ2 yr uu zz)
 (q:0<=1+yy+v-g)
 (K:x8Y yy v g zz)
 (c0:x8T yy v g xr yr zz)
 (F:bZL k l s a d o z i b P)
 (d7:0<=1-rA)
 (d2:0<=yy+v-g+rA)
 (e0:0<=1-rB)
 (e1:x8v d)
 (j8:0<= -1+g)
 (e9:0<=yy+g-rA)
 (q2:xf4 g g₁)
 (r9:0<= -d+2*g₁-P)
 (l9:x_D k a z i)
 (q4:bZr k o yy R g rA)
 (r7:bZY k o T g₁)
 (m4:J4i a o T g₁ rB)
 (aG:xbI k l s a d o z i b P R v yy)
 (aB:bZt k l s a d o z i b P R v yy)
 (aF:bZX k l s a d o z i b yy P R T v)
 (ubc:bZC a e i m k z)
 (aJ:xvs o d)
 (ubT:0<=1-i)
 (ubU:0<=1-b)
 (aH:xbs k i m)
 (ubk:bZR e g₁ o d)
 (ucA:0<=(s)-(1))
 (ubZ:bZi P d g g₁)
 (ucR:xgw R g₁)
 (aI:bZO b a k R)
 (ubb:bZQ a z)
 (aw:bZM o g m i a R)
 (av:xvo R T)
 (aA:xvz R T)
 (aD:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0):False:=by
 obtain ucR|ucR:=ucR
 ·exact _o M j4 U d0 a4 a0 j d1 N d4 a9 Q w e2 b9 b0 b1 a1 n x aC p s3 L d6 a3 b8 I c b4 A b7 b2 B J c8 r n3 C q K c0 F d7 d2 e0 e1 j8 e9 q2 r9 l9 q4 r7 m4 aG aB aF ubc aJ ubT ubU aH ubk ucA ubZ ucR aI ubb aw av aA aD
 ·exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
    (ebc k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB)
   jFG
    (jP 42 (bKD (n75 ["'$f27'?:)E4T([z,{3m'","fL@w#r,l.JSJd.`}R:\\|","BBvH=h9K,^uI:7g'7Nav","})Bqcz.L3FRJx\\ySleX0","V30`&r`nwOxlJGvv9oDv","Za}3)RiI:GG/mv|RGieh","YDS}*#sBO>&uP+Eb^O4<","MjR02.q5'.>fOc'@/?Ub","z|N26>mnl99`d?`85&9%","p$wPuCV|on,v3k`R_[k#","@r^glAbp`*I3#]n)cKM<","m8Xg?`_pfgBga3[s>L.H","%qNB_/g:]KJ$][=_1#`s","6DOTWX>4rt6gCB1*EIcs",",OQ$<f%/izT8yPE|mSDY","o[,Bvdr4B@KED(Z/':_Y","@i|Jk:D^P#r[bwgt3),>","5r_8DC:judY|fC{2L&g3",";OBmtxAW>ONv,,+o1dqQ","VI;$7.Wd4Qh<(+]wDY]L","Ee]YV@\\a,A\\i0gs~DT{+","+aRa9?bZ>KWHqVvnM:Fg","I^|kyZxT,o<{T6^.Li6O","FB$`X(0/v[#'AK^<+p35","VDqb_:LOGi.P3?F>iXVT","7;2T?cg1$F_b_p8LQ`lJ","L&.NLRRi)lQVL3:P]D1;","n2aF48_wp#2jZc8mREkS",":x(z=0]eSxg2oXu+iF%t","Pv)W+[ErgMI\\c.n]hve=","A~m.9L8YE=hsCn(j0E/A","|loKn]@GA^c2Vm20:a7N",",o{kt='uamJ*5gheG{Q=","F~(dIj}CbP,FQv>0jkWO","/NB'|v$AXC{nvbUa(B^\\","GG=J0SqAB7s&W@S:4%21","R#QNhgm[tCbYD)C2&H<y","0,dC_a`M**Fe&gNj+aQn","RD^DV%JFl'RgBO`#|tah","nPs,5@dp}y=.$~]^'l>i","Xn`0[5G_Q)4F9mbf`5+I","K\\Se>[J5Y)XuV8\\gWEm:","pUg}1/>NZB)Yh{?kpEEp","AN=2Z.$]juGdss'FBd^n","Fgl8u^3W[&qee'~^+f4^","GTfz=u'.~+KJH/1DMB_b","i]_c**Z<#P1+qT50m=r?","(fyPk_&_#'@s:@?j\\gKM","UB@@3/)8b]/exPIAT>B>","@At(_tM*))(_|8q\\H4Zw","fCR,phaGp+i3EjBPiCq<","p{<^]&4K>RZ(*wD>z4gL","@h25?6HjD@I9s@T:l_IO","8qlrAq*~e;Za}/eJTBdm","\\i({5a:]Zz:mp4@7+$#.","5)Z?&&a52rwf;B4CvFdf","'QcEC/%mzQW/kO4Rmd*)","4o$*v5G[$~|6t/8#Q}(K","Xfj(IGAPqpM^T][Cf.h6","UfTq.G&CU6njy|5ezOZc","rafAQ[UfO,+}Kbr&xg^7"])) (bKD (n75 ["$R5CUfdffB0_\\{5nNT,b","J0[v'%Y6=M0galjdCh={","ag:?'bY;K&PY7vXO\\nZA","P|b^mF@US3Gh7p[\\0jQ|","I$?0;Ra<|*OFQV?$=vQ)","znUmN1An(kJDc%$G$f1{","(>9hsFa@'|]r*G[S(prG","XRf%~T.z&cwiy>w(qNm+","72WAC_&N,E95>yyKzicn","l|\\VRbLZVyX&8PT^T_Cc","~:8h2Z$(m8,31?:MpKT#","YU?55Y0oCTJwDg,h\\x7~","oBec3<8BFYc9fVaf<=L}","QD_o3lDaU|7g?EOG,P1t","uwaMOS<cNh]u~%cJ{K__","FJ,g#9rg292X_U,U*m{8","b\\/U\\2G^]Vos4\\HufG@D","q2Sd8Y6FK$/_HMZtNH{U","<<{Xcv{]\\Lb=5dY6Zzs:","6+5j&AOrvIAHi_)Qjv[b","ohxsSXwFy37A8tp<POBf","'.'Wz8:<pV}VG0Vq:H'l","`apksBO8(MuUY2R'G?3h","<cqq='>{q9]:e{+w;QjE",")X44R]v[oz#+++)~,pc@","i?u>t*1;S~SrY~DNci\\C","gVOoPr$g`_Gt<#Y`e8%B","R2y?Ej2;{K0%FoG`TN0*","KbuwJEJ7}xqJ.8|3)JBF","+Nqg1O;U2Z{DhZs')#^X","s5Iuj@TCAH,I=&A`k7$_","nO|LB1F3W>s]z[S=EYge","Z5q"])))
    ⟨⟨⟨⟨⟨M,⟨U,a4⟩⟩,⟨⟨a0,j⟩,⟨N,d4⟩⟩⟩,⟨⟨⟨Q,w⟩,⟨e2,b9⟩⟩,⟨⟨b0,b1⟩,⟨a1,n⟩⟩⟩⟩,⟨⟨⟨x,⟨aC,p⟩⟩,⟨⟨s3,L⟩,⟨d6,a3⟩⟩⟩,⟨⟨⟨b8,I⟩,⟨c,b7⟩⟩,⟨⟨b2,B⟩,⟨J,c8⟩⟩⟩⟩⟩,⟨⟨⟨⟨r,⟨n3,C⟩⟩,⟨⟨q,K⟩,⟨c0,F⟩⟩⟩,⟨⟨⟨d2,e0⟩,⟨e1,j8⟩⟩,⟨⟨e9,q2⟩,⟨r9,l9⟩⟩⟩⟩,⟨⟨⟨⟨r7,m4⟩,⟨aB,ubc⟩⟩,⟨⟨ubT,ubU⟩,⟨aH,ubk⟩⟩⟩,⟨⟨⟨ucA,ubZ⟩,⟨ucR,aI⟩⟩,⟨⟨ubb,aw⟩,⟨av,aD⟩⟩⟩⟩⟩⟩
    (by decide +kernel)
private def bKE:=tree85 jP (fun _=>(wA 0)) (fun i=>[(wA),((fun t=>jD (t%268435456) (t >>> 28))),(wXh),(wIg),(wBk),(wHA),(wAB),(wHi),(wTa),(wac),(wDY),(wAf),(wA1),(wAL),(wEQ),(wAG),(wAz),(wAC),(wRc),(wV),(wHV),(wCC),(wLd),(wAS),(wQa),(wT),(wW),(wAK),(wAd),(wA3),(wIa),(wDM),(wBL),(wAU)].getD i (wA)) (wA) 7 1 6
set_option maxHeartbeats 14000000 in
theorem _q {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (M:0<=i)
 (j4:0<=b)
 (U:0<= -i+e)
 (d0:0<=1-e)
 (a4:0<=H)
 (a0:0<=a)
 (j:0<=a-z)
 (d1:0<=z)
 (N:0<=1-z)
 (d4:0<=m)
 (a9:x6B o g m)
 (Q:0<=k+2*i-m)
 (w:0<= -2*d+o)
 (e2:0<=1+2*d-o)
 (b9:0<=1-y)
 (b0:0<=g₁)
 (b1:x7w a o i y)
 (a1:0<=zd)
 (n:0<=yy)
 (x:0<= -d+P)
 (aH:0<=d+P)
 (p:0<=k+3*i+T)
 (s3:x7U R e π₀)
 (L:x6X T π₀)
 (d6:bZN a i m π₀ e)
 (a3:bZm l i m)
 (b8:x7r a i R m)
 (I:bZd b m k i)
 (c:bZG s R zd T g₁)
 (b4:xeu a d o i R e m g₁)
 (A:xem a d i e m g₁)
 (b7:bZj k a R H xr)
 (b2:bZl l a o R g yr)
 (B:bZh l a o R g yr)
 (J:x74 a o R T g uu)
 (c8:0<=a-o-yy+R-g+zz)
 (r:x7y a o yy R g zz)
 (n3:bZ9 xr yr)
 (C:bZ2 yr uu zz)
 (q:0<=1+yy+v-g)
 (K:x8Y yy v g zz)
 (c0:x8T yy v g xr yr zz)
 (F:bZL k l s a d o z i b P)
 (d7:0<=1-rA)
 (d2:0<=yy+v-g+rA)
 (e0:0<=1-rB)
 (e1:x8v d)
 (j8:0<= -1+g)
 (n9:bZH H)
 (e9:0<=yy+g-rA)
 (q2:xf4 g g₁)
 (r9:bZk d g₁ P)
 (l9:x_D k a z i)
 (q4:bZr k o yy R g rA)
 (r7:bZY k o T g₁)
 (m4:J4i a o T g₁ rB)
 (aF:xbI k l s a d o z i b P R v yy)
 (aC:bZt k l s a d o z i b P R v yy)
 (aD:bZX k l s a d o z i b yy P R T v)
 (ubc:bZC a e i m k z)
 (aJ:xvs o d)
 (ubT:0<=1-i)
 (ubU:0<=1-b)
 (aI:xbs k i m)
 (ubk:bZR e g₁ o d)
 (ubg:bZb e g₁ o d)
 (ucA:0<=(s)-(1))
 (ubZ:bZi P d g g₁)
 (ucR:xgw R g₁)
 (aK:bZO b a k R)
 (ubb:bZQ a z)
 (aA:bZM o g m i a R)
 (aw:xvo R T)
 (av:xvz R T)
 (aB:J4I R T)
 (aG:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0):False:=by
 obtain r9|r9:=r9
 ·exact _p M j4 U d0 a4 a0 j d1 N d4 a9 Q w e2 b9 b0 b1 a1 n x aH p s3 L d6 a3 b8 I c b4 A b7 b2 B J c8 r n3 C q K c0 F d7 d2 e0 e1 j8 e9 q2 r9 l9 q4 r7 m4 aF aC aD ubc aJ ubT ubU aI ubk ucA ubZ ucR aK ubb aA aw av aG
 ·exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
    (ebc k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB)
   jFH
    (bKE (n75 ["dC3Bz(cq7F_cPo|eHlR7","XEt>@dIgklYp=Q3Pl%`p","6&hU$(xITL:@#5K$%QRV","Z&]wmffFLzK\\Q\\+fr8\\K",":EedT#N^YP#}i{,K3ziM","kid<]<G{{9^D'aOEF5K0","nfr_K2ohg3jlD[.N(kob","m~Ig*wx#m]}zu.o@2tR6","y1(oCD5E'E=WDcXT*(M'","zFV_P^l&LIuy/p@z+.:b","81T7PjjqZ66,]wn%vB8N","x;CQ4_9:}f)MbdLI_1^H","TQNo6oy\\+L]q,:)l%'Yo","/v<zhtr^0>EdG>63h`il","'G6Xm^B3`HES9uA<]08}","CLXLKvHKw=/SdjxobRo<","|*R3KbgI7bTzHOq_vMp4","b%L\\$oSRf'N{uQoBRIbD","]Too11(l`%sq7*Fa4vSZ",">@;#J(~ccT6?UMsB$5Ml","?|'G,1w~<QU.AuqbsdZU","V>uU`[C8iytzubM6NUqg","%7rWv}]c\\A&WPfg_VwJB","@S|W6c4Fp*n}BrD}slG?","vDFt0C`+NKkh,<XJ,55s","e{zkG]EV.&cKL(dAV2MB","^?EKp8($v]Es5i.HD$8=","gL&Sf2JUZ9|98DgAP$#u","tL8V_^J5:>D>,Ze|KF>C","5w%p%ud^(|3{Be6m\\jn+","bwz=b{~bQ.R*J()F7/c#","1Iyq^q,3C}#kK{#AVkE:","D\\)Y4h{0RtG7wtZA[f]e","M?3*[ZaY$;.K`>r05\\F|","lFT)qhaT^uXk<E'q;QQ5","T].aS#[91g)}qbe'F'4r","i>?UEue`Wz]\\WgNHyhMY","#n2)t0yFm/O;*{:2O{[F","9RZj14`A@@=m[e&lmX6J","2Pub1&kVUf49nwpE$z$J","S}MA84pPI.u>M:L(DsF,","]$SD|F+;q^[5zH=U\\r=k","h[pHr5<d0L'd.;n$Ki1=","pLrSEOIPQzF:FV3P4s{E","2$<B/)Vq%To*IGw~mobI","=@,@B5NoT?M;218V^2}[","&{MpmK%0Kaf5b#cv7L+?","c>}>SlFcCVvGB3nj&_I[","rDi{tLNkK%ym(s(01Ln\\","oWQ1TUpymT?*ad\\os#z\\","Iw&z}<u7PdB^up$|fwm_","0LgQ97S^'xv)a0Gj2)sS","FCliksenZiWh?A^LvAzk","Kyu#/h>|b70S]/u_.e3s",".ByY^Q,),LtZZ~/Yl3LI","ow|*c4%eb\\cZF_Dja%#*","(FNq<U^.No=<)Y$p(9dG","F6<sY:[L9>lC6ZR#`%^U","I|S?mnhgsYkH[/N7[J:E",";B6m\\'6A01F<|\\&y$YA<","2Yf>SFdTL0X(ETp8g}9g","/<HLaQ1*+L0S%b#C)[FP",">z^~mw_l?RgmZA=NFP1N","0Z\\0R0/7CH%O\\Cx+KHsX","Vf~HYL#:w,Vw./{KBt*'","eR]GFk<vM5/VKtc7b35G","j;OBA=^0GnILmG9m*X.3","N\\1{wU96|VAw?eQsL4A4","Tv$l[R}lgIR}\\?cUS4jH","s8bI3\\Xl(VXe>)a{_L'}","xKl4Vw:Zd:7wf_,8LU01","bzOEy&rf(yGt]v^:\\DFx","/taL@w(O5FsE}w1(KZ1(","*g/f*V4}sGq\\Z.?naa~N","^(X$<3,%=MiRX#H)H#o3","~9{%5X/TH(G'87$.9v(2","h`w\\$JxGhfaU2N~A``&(","#0kwQze8rLFUxfJm*.55","Z{'AVx=i?fQnO}2*}U76","`SX<cXc^xtWN`~/\\/=t'",",cN:S\\cleL(ysG>,zc6&","C[Bx*mHjF%|>yfCMn96:","KfphuozK>)8q$B]DL&+9","+Qv{VlM1vwoCN/I%l%P|","EUS{Qe]nm_vg`x2Ecc29",":WRA8;E$APOe2Tit_p5_",",tH)vt\\9)ax@5dk6Lg~f","r6C10P=fQ=T5eB|].Lxb","Oix=e${&E+M|jZJ}xY(F","KHA8drPx#\\\\t_2J#HoZo","=MU%B_]Yh'@m:A>.'wf5","+R^Wc=Lqz<,^HN{c}Wp~","]tId%Eo7XVkgqEiEz\\I_","uscS:f95nKy#IZHsitJS","$OL0UnC[VQDFvULC?(J[","UpKlIu;`qYes^:`AzP9H","QS*>n8;Y}0.LGL7*%5]\\","dn5$=C)XJJs&g~(=z%g.","h%xVk2eO]YUkYCm'[d}^","x/3THN$KylD>yl1~AX@9","y(Yr@_dYbO?N#4w"]))
    ⟨⟨⟨⟨⟨⟨M,j4⟩,⟨U,d0⟩⟩,⟨⟨a4,a0⟩,⟨j,d1⟩⟩⟩,⟨⟨⟨N,d4⟩,⟨Q,w⟩⟩,⟨⟨e2,b9⟩,⟨b0,⟨b1,a1⟩⟩⟩⟩⟩,⟨⟨⟨⟨n,x⟩,⟨p,s3⟩⟩,⟨⟨L,d6⟩,⟨a3,b8⟩⟩⟩,⟨⟨⟨I,c⟩,⟨b4,A⟩⟩,⟨⟨b7,b2⟩,⟨B,⟨J,c8⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r,n3⟩,⟨C,q⟩⟩,⟨⟨K,c0⟩,⟨F,d2⟩⟩⟩,⟨⟨⟨e0,e1⟩,⟨j8,n9⟩⟩,⟨⟨e9,q2⟩,⟨r9,⟨l9,r7⟩⟩⟩⟩⟩,⟨⟨⟨⟨m4,aF⟩,⟨aC,aD⟩⟩,⟨⟨ubc,ubT⟩,⟨ubU,aI⟩⟩⟩,⟨⟨⟨ubg,ucA⟩,⟨ubZ,ucR⟩⟩,⟨⟨aA,aw⟩,⟨av,⟨aB,aG⟩⟩⟩⟩⟩⟩⟩
    (by decide +kernel)
set_option maxHeartbeats 14000000 in
theorem _r {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (M:0<=i)
 (j4:0<=b)
 (U:0<= -i+e)
 (d0:0<=1-e)
 (a4:0<=H)
 (a0:0<=a)
 (j:0<=a-z)
 (d1:0<=z)
 (N:0<=1-z)
 (d4:0<=m)
 (a9:x6B o g m)
 (Q:0<=k+2*i-m)
 (w:0<= -2*d+o)
 (e2:0<=1+2*d-o)
 (b9:0<=1-y)
 (b0:0<=g₁)
 (b1:x7w a o i y)
 (a1:0<=zd)
 (n:0<=yy)
 (x:0<= -d+P)
 (aH:0<=d+P)
 (p:0<=k+3*i+T)
 (s3:x7U R e π₀)
 (L:x6X T π₀)
 (d6:bZN a i m π₀ e)
 (a3:bZm l i m)
 (b8:x7r a i R m)
 (I:bZd b m k i)
 (c:bZG s R zd T g₁)
 (b4:xeu a d o i R e m g₁)
 (A:xem a d i e m g₁)
 (b7:bZj k a R H xr)
 (b2:bZl l a o R g yr)
 (B:bZh l a o R g yr)
 (J:x74 a o R T g uu)
 (c8:0<=a-o-yy+R-g+zz)
 (r:x7y a o yy R g zz)
 (n3:bZ9 xr yr)
 (C:bZ2 yr uu zz)
 (q:0<=1+yy+v-g)
 (K:x8Y yy v g zz)
 (c0:x8T yy v g xr yr zz)
 (F:bZL k l s a d o z i b P)
 (d7:0<=1-rA)
 (d2:0<=yy+v-g+rA)
 (e0:0<=1-rB)
 (e1:x8v d)
 (j8:0<= -1+g)
 (n9:bZH H)
 (e9:0<=yy+g-rA)
 (q2:xf4 g g₁)
 (r9:bZk d g₁ P)
 (l9:x_D k a z i)
 (q4:bZr k o yy R g rA)
 (r7:bZY k o T g₁)
 (m4:J4i a o T g₁ rB)
 (aD:xbI k l s a d o z i b P R v yy)
 (aC:bZt k l s a d o z i b P R v yy)
 (aG:bZX k l s a d o z i b yy P R T v)
 (ubc:bZC a e i m k z)
 (aI:xvs o d)
 (ubT:0<=1-i)
 (ubU:0<=1-b)
 (aJ:xbs k i m)
 (ubk:bZR e g₁ o d)
 (ubg:bZb e g₁ o d)
 (ucA:bZn s)
 (ubZ:bZi P d g g₁)
 (ucR:xgw R g₁)
 (aK:bZO b a k R)
 (ubb:bZQ a z)
 (aB:bZM o g m i a R)
 (aw:xvo R T)
 (av:xvz R T)
 (aA:J4I R T)
 (aF:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0):False:=by
 obtain ucA|ucA:=ucA
 ·linarith only[F,M,Q,a0,a3,a4,b1,b2,b7,b8,b9,aF,c0,d4,j,j8,aD,ucA,r]
 ·exact _q M j4 U d0 a4 a0 j d1 N d4 a9 Q w e2 b9 b0 b1 a1 n x aH p s3 L d6 a3 b8 I c b4 A b7 b2 B J c8 r n3 C q K c0 F d7 d2 e0 e1 j8 n9 e9 q2 r9 l9 q4 r7 m4 aD aC aG ubc aI ubT ubU aJ ubk ubg ucA ubZ ucR aK ubb aB aw av aA aF
set_option maxHeartbeats 14000000 in
theorem _t {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (M:0<=i)
 (j4:0<=b)
 (U:0<= -i+e)
 (d0:0<=1-e)
 (a4:0<=H)
 (a0:0<=a)
 (j:0<=a-z)
 (d1:0<=z)
 (N:0<=1-z)
 (d4:0<=m)
 (a9:x6B o g m)
 (Q:0<=k+2*i-m)
 (w:0<= -2*d+o)
 (e2:0<=1+2*d-o)
 (b9:0<=1-y)
 (b0:0<=g₁)
 (b1:x7w a o i y)
 (b3:0<=g)
 (a1:0<=zd)
 (n:0<=yy)
 (x:0<= -d+P)
 (aF:0<=d+P)
 (p:0<=k+3*i+T)
 (s3:x7U R e π₀)
 (L:x6X T π₀)
 (d6:bZN a i m π₀ e)
 (a3:bZm l i m)
 (b8:x7r a i R m)
 (I:bZd b m k i)
 (c:bZG s R zd T g₁)
 (b4:xeu a d o i R e m g₁)
 (A:xem a d i e m g₁)
 (b7:bZj k a R H xr)
 (b2:bZl l a o R g yr)
 (B:bZh l a o R g yr)
 (J:x74 a o R T g uu)
 (c8:0<=a-o-yy+R-g+zz)
 (r:x7y a o yy R g zz)
 (n3:bZ9 xr yr)
 (C:bZ2 yr uu zz)
 (q:0<=1+yy+v-g)
 (K:x8Y yy v g zz)
 (c0:x8T yy v g xr yr zz)
 (F:bZL k l s a d o z i b P)
 (d7:0<=1-rA)
 (d2:0<=yy+v-g+rA)
 (e0:0<=1-rB)
 (e1:x8v d)
 (j8:bZH g)
 (n9:bZH H)
 (e9:0<=yy+g-rA)
 (q2:xf4 g g₁)
 (r9:bZk d g₁ P)
 (l9:x_D k a z i)
 (q4:bZr k o yy R g rA)
 (r7:bZY k o T g₁)
 (m4:J4i a o T g₁ rB)
 (aG:xbI k l s a d o z i b P R v yy)
 (aC:bZt k l s a d o z i b P R v yy)
 (aD:bZX k l s a d o z i b yy P R T v)
 (ubc:bZC a e i m k z)
 (aI:xvs o d)
 (ubT:0<=1-i)
 (ubU:0<=1-b)
 (aJ:xbs k i m)
 (ubk:bZR e g₁ o d)
 (ubg:bZb e g₁ o d)
 (ucA:bZn s)
 (ubZ:bZi P d g g₁)
 (ucR:xgw R g₁)
 (aK:bZO b a k R)
 (ubb:bZQ a z)
 (aA:bZM o g m i a R)
 (aw:xvo R T)
 (av:xvz R T)
 (aB:J4I R T)
 (aH:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0):False:=by
 obtain j8|j8:=j8
 ·exact _j M j4 U a4 a0 j d1 N d4 a9 Q w e2 b9 b0 b1 b3 a1 n x aF p s3 L d6 a3 b8 I c b4 A b7 b2 B J c8 r n3 C q K c0 F d7 d2 e0 e1 j8 n9 e9 q2 r9 l9 q4 r7 m4 aG aC aD ubc aI ubT ubU aJ ubk ubg ucA ucR aK ubb aA aw av aH
 ·exact _r M j4 U d0 a4 a0 j d1 N d4 a9 Q w e2 b9 b0 b1 a1 n x aF p s3 L d6 a3 b8 I c b4 A b7 b2 B J c8 r n3 C q K c0 F d7 d2 e0 e1 j8 n9 e9 q2 r9 l9 q4 r7 m4 aG aC aD ubc aI ubT ubU aJ ubk ubg ucA ubZ ucR aK ubb aA aw av aB aH
set_option maxHeartbeats 14000000 in
theorem _u {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (M:0<=i)
 (j4:0<=b)
 (U:0<= -i+e)
 (d0:0<=1-e)
 (a4:0<=H)
 (a0:0<=a)
 (j:0<=a-z)
 (d1:0<=z)
 (N:0<=1-z)
 (d4:0<=m)
 (a9:x6B o g m)
 (Q:0<=k+2*i-m)
 (w:0<= -2*d+o)
 (e2:0<=1+2*d-o)
 (b9:0<=1-y)
 (b0:0<=g₁)
 (b1:x7w a o i y)
 (b3:0<=g)
 (a1:0<=zd)
 (n:0<=yy)
 (x:0<= -d+P)
 (aH:0<=d+P)
 (p:0<=k+3*i+T)
 (s3:x7U R e π₀)
 (L:x6X T π₀)
 (d6:bZN a i m π₀ e)
 (a3:bZm l i m)
 (b8:x7r a i R m)
 (c1:xKE b a k i m)
 (I:bZd b m k i)
 (c:bZG s R zd T g₁)
 (b4:xeu a d o i R e m g₁)
 (A:xem a d i e m g₁)
 (b7:bZj k a R H xr)
 (b2:bZl l a o R g yr)
 (B:bZh l a o R g yr)
 (J:x74 a o R T g uu)
 (c8:0<=a-o-yy+R-g+zz)
 (r:x7y a o yy R g zz)
 (n3:bZ9 xr yr)
 (C:bZ2 yr uu zz)
 (q:0<=1+yy+v-g)
 (K:x8Y yy v g zz)
 (c0:x8T yy v g xr yr zz)
 (F:bZL k l s a d o z i b P)
 (d7:0<=1-rA)
 (d2:0<=yy+v-g+rA)
 (e0:0<=1-rB)
 (c9:0<=yy+v-g+zz+rB)
 (e1:x8v d)
 (j8:bZH g)
 (n9:bZH H)
 (e9:0<=yy+g-rA)
 (q2:xf4 g g₁)
 (r9:bZk d g₁ P)
 (l9:x_D k a z i)
 (q4:bZr k o yy R g rA)
 (r7:bZY k o T g₁)
 (m4:bZ1 a o T g₁ rB)
 (aI:xbI k l s a d o z i b P R v yy)
 (aF:bZt k l s a d o z i b P R v yy)
 (aG:bZX k l s a d o z i b yy P R T v)
 (ubc:bZC a e i m k z)
 (aK:xvs o d)
 (ubT:0<=1-i)
 (ubU:0<=1-b)
 (aL:xbs k i m)
 (ucX:xdl e g y)
 (ubk:bZR e g₁ o d)
 (ubg:bZb e g₁ o d)
 (ucI:0<=1+o)
 (ucA:bZn s)
 (ubZ:bZi P d g g₁)
 (ucR:xgw R g₁)
 (aD:bZg e i a m y o d)
 (aM:bZO b a k R)
 (ubb:bZQ a z)
 (aB:bZM o g m i a R)
 (aw:xvo R T)
 (av:xvz R T)
 (aC:x_E R T)
 (aA:J4I R T)
 (aJ:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0):False:=by
 obtain m4|m4:=m4
 ·exact K8O M j4 U d0 a4 a0 j d1 N d4 a9 Q w e2 b9 b0 b1 b3 a1 n x aH p s3 L d6 a3 b8 c1 I c b4 A b7 b2 B J c8 r n3 C q K c0 F d7 d2 c9 e1 j8 n9 e9 q2 r9 l9 q4 r7 m4 aI aF aG ubc aK ubT ubU aL ucX ubk ubg ucI ucA ubZ ucR aD aM ubb aB aw av aC aA aJ
 ·exact _t M j4 U d0 a4 a0 j d1 N d4 a9 Q w e2 b9 b0 b1 b3 a1 n x aH p s3 L d6 a3 b8 I c b4 A b7 b2 B J c8 r n3 C q K c0 F d7 d2 e0 e1 j8 n9 e9 q2 r9 l9 q4 r7 m4 aI aF aG ubc aK ubT ubU aL ubk ubg ucA ubZ ucR aM ubb aB aw av aA aJ
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end UnitCompanionNrFlat67Part6
section UnitCompanionNrFlat67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
set_option maxHeartbeats 14000000 in
private theorem ak {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (M:0<=i)
 (j4:0<=b)
 (U:0<= -i+e)
 (d0:0<=1-e)
 (a4:0<=H)
 (a0:0<=a)
 (j:0<=a-z)
 (d1:0<=z)
 (N:0<=1-z)
 (d4:0<=m)
 (a9:x6B o g m)
 (Q:0<=k+2*i-m)
 (w:0<= -2*d+o)
 (e2:0<=1+2*d-o)
 (b9:0<=1-y)
 (b0:0<=g₁)
 (b1:x7w a o i y)
 (b3:0<=g)
 (a1:0<=zd)
 (n:0<=yy)
 (x:0<= -d+P)
 (aH:0<=d+P)
 (p:0<=k+3*i+T)
 (s3:x7U R e π₀)
 (L:x6X T π₀)
 (d6:bZN a i m π₀ e)
 (a3:bZm l i m)
 (b8:x7r a i R m)
 (c1:xKE b a k i m)
 (I:bZd b m k i)
 (c:bZG s R zd T g₁)
 (b4:xeu a d o i R e m g₁)
 (A:x8G g a d i e m g₁)
 (b7:bZj k a R H xr)
 (b2:bZl l a o R g yr)
 (B:bZh l a o R g yr)
 (J:x74 a o R T g uu)
 (c8:0<=a-o-yy+R-g+zz)
 (r:x7y a o yy R g zz)
 (n3:bZ9 xr yr)
 (C:bZ2 yr uu zz)
 (q:0<=1+yy+v-g)
 (K:x8Y yy v g zz)
 (c0:x8T yy v g xr yr zz)
 (F:bZL k l s a d o z i b P)
 (d7:0<=1-rA)
 (d2:0<=yy+v-g+rA)
 (e0:0<=1-rB)
 (c9:0<=yy+v-g+zz+rB)
 (e1:x8v d)
 (j8:bZH g)
 (n9:bZH H)
 (e9:0<=yy+g-rA)
 (q2:xf4 g g₁)
 (r9:bZk d g₁ P)
 (l9:x_D k a z i)
 (q4:bZr k o yy R g rA)
 (r7:bZY k o T g₁)
 (m4:bZ1 a o T g₁ rB)
 (aI:xbI k l s a d o z i b P R v yy)
 (aF:bZt k l s a d o z i b P R v yy)
 (aG:bZX k l s a d o z i b yy P R T v)
 (ubc:bZC a e i m k z)
 (aK:xvs o d)
 (ubT:0<=1-i)
 (ubU:0<=1-b)
 (aL:xbs k i m)
 (ucX:xdl e g y)
 (ubk:bZR e g₁ o d)
 (ubg:bZb e g₁ o d)
 (ucI:0<=1+o)
 (ucA:bZn s)
 (ubZ:bZi P d g g₁)
 (ucR:xgw R g₁)
 (aD:bZg e i a m y o d)
 (aM:bZO b a k R)
 (ubb:bZQ a z)
 (aA:bZM o g m i a R)
 (aw:xvo R T)
 (av:xvz R T)
 (aC:x_E R T)
 (aB:J4I R T)
 (aJ:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0):False:=by
 rcases A with A|A
 ·exact K8N M j4 U a4 a0 j d1 N d4 a9 Q w e2 b9 b0 b1 b3 a1 n x aH p s3 L d6 a3 b8 c1 I c b4 A b7 b2 B J c8 r n3 C q K c0 F d7 d2 e0 c9 e1 n9 e9 q2 r9 l9 q4 r7 m4 aI aF aG ubc aK ubT ubU aL ubk ubg ucA ucR aM ubb aA aw av aJ
 ·exact _u M j4 U d0 a4 a0 j d1 N d4 a9 Q w e2 b9 b0 b1 b3 a1 n x aH p s3 L d6 a3 b8 c1 I c b4 A b7 b2 B J c8 r n3 C q K c0 F d7 d2 e0 c9 e1 j8 n9 e9 q2 r9 l9 q4 r7 m4 aI aF aG ubc aK ubT ubU aL ucX ubk ubg ucI ucA ubZ ucR aD aM ubb aA aw av aC aB aJ
set_option maxHeartbeats 14000000 in
private theorem al {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (M:0<=i)
 (j4:0<=b)
 (U:0<= -i+e)
 (d0:0<=1-e)
 (a4:0<=H)
 (a0:0<=a)
 (j:0<=a-z)
 (d1:0<=z)
 (N:0<=1-z)
 (d4:0<=m)
 (a9:x6B o g m)
 (Q:0<=k+2*i-m)
 (w:0<= -2*d+o)
 (e2:0<=1+2*d-o)
 (b9:0<=1-y)
 (b0:0<=g₁)
 (b1:x7w a o i y)
 (b3:0<=g)
 (a1:0<=zd)
 (n:0<=yy)
 (x:0<= -d+P)
 (aH:0<=d+P)
 (p:0<=k+3*i+T)
 (s3:x7U R e π₀)
 (L:x6X T π₀)
 (d6:bZN a i m π₀ e)
 (a3:bZm l i m)
 (b8:x7r a i R m)
 (c1:xKE b a k i m)
 (I:bZd b m k i)
 (c:bZG s R zd T g₁)
 (b4:bZP a d o R g g₁ i e m)
 (A:x8G g a d i e m g₁)
 (b7:bZj k a R H xr)
 (b2:bZl l a o R g yr)
 (B:bZh l a o R g yr)
 (J:x74 a o R T g uu)
 (c8:0<=a-o-yy+R-g+zz)
 (r:x7y a o yy R g zz)
 (n3:bZ9 xr yr)
 (C:bZ2 yr uu zz)
 (q:0<=1+yy+v-g)
 (K:x8Y yy v g zz)
 (c0:x8T yy v g xr yr zz)
 (F:bZL k l s a d o z i b P)
 (d7:0<=1-rA)
 (d2:0<=yy+v-g+rA)
 (e0:0<=1-rB)
 (c9:0<=yy+v-g+zz+rB)
 (e1:x8v d)
 (j8:bZH g)
 (n9:bZH H)
 (e9:0<=yy+g-rA)
 (q2:xf4 g g₁)
 (r9:bZk d g₁ P)
 (l9:x_D k a z i)
 (q4:bZr k o yy R g rA)
 (r7:bZY k o T g₁)
 (m4:bZ1 a o T g₁ rB)
 (aI:xbI k l s a d o z i b P R v yy)
 (aF:bZt k l s a d o z i b P R v yy)
 (aG:bZX k l s a d o z i b yy P R T v)
 (ubc:bZC a e i m k z)
 (aK:xvs o d)
 (ubT:0<=1-i)
 (ubU:0<=1-b)
 (aL:xbs k i m)
 (ucX:xdl e g y)
 (ubk:bZR e g₁ o d)
 (ubg:bZb e g₁ o d)
 (ucI:0<=1+o)
 (ucA:bZn s)
 (ubZ:bZi P d g g₁)
 (ucR:xgw R g₁)
 (aD:bZg e i a m y o d)
 (aM:bZO b a k R)
 (ubb:bZQ a z)
 (aC:bZM o g m i a R)
 (aw:xvo R T)
 (av:xvz R T)
 (aB:x_E R T)
 (aA:J4I R T)
 (aJ:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0):False:=by
 obtain b4|b4:=b4
 ·exact K8K M j4 U d0 a4 a0 j d1 N d4 a9 Q w e2 b9 b0 b1 b3 a1 n x aH p s3 L d6 a3 b8 c1 I c b4 A b7 b2 B J c8 r n3 C q K c0 F d7 d2 e0 c9 e1 j8 n9 e9 q2 r9 l9 q4 r7 m4 aI aF aG ubc aK ubT ubU aL ucX ubk ubg ucI ucA ubZ ucR aD aM ubb aC aw av aB aA aJ
 ·exact ak M j4 U d0 a4 a0 j d1 N d4 a9 Q w e2 b9 b0 b1 b3 a1 n x aH p s3 L d6 a3 b8 c1 I c b4 A b7 b2 B J c8 r n3 C q K c0 F d7 d2 e0 c9 e1 j8 n9 e9 q2 r9 l9 q4 r7 m4 aI aF aG ubc aK ubT ubU aL ucX ubk ubg ucI ucA ubZ ucR aD aM ubb aC aw av aB aA aJ
set_option maxHeartbeats 140000000 in
private theorem am {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (M:0<=i)
 (j4:0<=b)
 (U:0<= -i+e)
 (d0:0<=1-e)
 (a4:0<=H)
 (a0:0<=a)
 (j:0<=a-z)
 (d1:0<=z)
 (N:0<=1-z)
 (d4:0<=m)
 (a9:x6B o g m)
 (Q:0<=k+2*i-m)
 (w:0<= -2*d+o)
 (e2:0<=1+2*d-o)
 (b9:0<=1-y)
 (b0:0<=g₁)
 (b1:x7w a o i y)
 (b3:0<=g)
 (a1:0<=zd)
 (n:0<=yy)
 (x:0<= -d+P)
 (aH:0<=d+P)
 (p:0<=k+3*i+T)
 (s3:x7U R e π₀)
 (L:x6X T π₀)
 (d6:bZN a i m π₀ e)
 (a3:bZm l i m)
 (b8:x7r a i R m)
 (c1:xKE b a k i m)
 (I:bZd b m k i)
 (c:bZG s R zd T g₁)
 (b4:bZP a d o R g g₁ i e m)
 (A:x8G g a d i e m g₁)
 (b7:bZj k a R H xr)
 (b2:bZl l a o R g yr)
 (B:bZh l a o R g yr)
 (J:x74 a o R T g uu)
 (c8:0<=a-o-yy+R-g+zz)
 (r:x7y a o yy R g zz)
 (n3:bZ9 xr yr)
 (C:bZ2 yr uu zz)
 (q:0<=1+yy+v-g)
 (K:x8Y yy v g zz)
 (c0:x8T yy v g xr yr zz)
 (F:bZL k l s a d o z i b P)
 (d7:0<=1-rA)
 (d2:0<=yy+v-g+rA)
 (e0:0<=1-rB)
 (c9:0<=yy+v-g+zz+rB)
 (e1:x8v d)
 (j8:bZH g)
 (n9:bZH H)
 (e9:J6r yy g rA)
 (q2:xf4 g g₁)
 (r9:bZk d g₁ P)
 (l9:x_D k a z i)
 (q4:bZr k o yy R g rA)
 (r7:bZY k o T g₁)
 (m4:bZ1 a o T g₁ rB)
 (aI:xbI k l s a d o z i b P R v yy)
 (aF:bZt k l s a d o z i b P R v yy)
 (aG:bZX k l s a d o z i b yy P R T v)
 (ubc:bZC a e i m k z)
 (aJ:xvs o d)
 (ubT:0<=1-i)
 (ubU:0<=1-b)
 (aK:xbs k i m)
 (ucX:xdl e g y)
 (ubk:bZR e g₁ o d)
 (ubg:bZb e g₁ o d)
 (ucI:0<=1+o)
 (ucA:bZn s)
 (ubZ:bZi P d g g₁)
 (ucR:xgw R g₁)
 (aD:bZg e i a m y o d)
 (aL:bZO b a k R)
 (ubb:bZQ a z)
 (aC:bZM o g m i a R)
 (aw:xvo R T)
 (av:xvz R T)
 (aB:x_E R T)
 (aA:0<=12-(R-T)\/0<=(R-T)-(16)):
 0<=25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v:=by
 by_contra! bad62
 obtain e9|e9:=e9
 ·exact al M j4 U d0 a4 a0 j d1 N d4 a9 Q w e2 b9 b0 b1 b3 a1 n x aH p s3 L d6 a3 b8 c1 I c b4 A b7 b2 B J c8 r n3 C q K c0 F d7 d2 e0 c9 e1 j8 n9 e9 q2 r9 l9 q4 r7 m4 aI aF aG ubc aJ ubT ubU aK ucX ubk ubg ucI ucA ubZ ucR aD aL ubb aC aw av aB aA bad62
 ·linarith only[b3,d7,e9,n]
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem _v (r:Cell .nr o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:klv .nr k l s a d o i b yy P R H T v)
 (rootLoc:(R-T)%4=0)
 (aB:J5s d g g₁ P)
 (av:e=1->i=0->a=1->∀ j:ℤ,h=4*j->2*j<m->m<=1):
 0<=25*k-5*l-28*s+6*a+12*d-6*(a%2)+87*i-9*b+8*yy+4*P-2*R+21*H+4*v:=by
 have aC:=row_r r pr
 simp only[grade] at aC
 have aw:=u2t r pr
 have aD:=kEr r pr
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
 have aF:=r.data.second_source
 have aK:=r.data.denominator
 have r18:=r.data.second_factor
 have aH:=r.data.second_wronskian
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
 have aI:=r.par
 have r31:=r.s0
 have aA:=r.ke
 have r33:=r.boost
 have aN:=r.h0
 have r35:=r.hc
 have aL:=r.tp
 have aJ:=r.ro
 have r40:=r.one
 have r41:=r.sharp
 have aM:=r.sharper
 have tr:=r.tr
 have red:=r.red
 have aO:=r.yr
 have hh:=r.hh
 have la:=r.large
 obtain ⟨r43,r44,aG,r46⟩:=r.nz rfl
 have nonzero:=pr.1 rfl
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have ext₀:=spec.quo rfl
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨na,nb,⟨nc,nd⟩⟩:=he
 refine am (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (y:=y) (g₁:=g₁) (zd:=zd) (P:=P) (rA:=((-yy+g)%2)) (rB:=((xr)%2)) (rC:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear*-r0;omega
 ·clear*-r3;omega
 ·clear*-r0;omega
 ·clear*-r0;omega
 ·clear*-aN;omega
 ·clear*-r5;omega
 ·clear*-r5;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-r9;omega
 ·clear*-r10 r8;omega
 ·clear*-r11;omega
 ·clear*-aF r18;omega
 ·clear*-aF r18;omega
 ·clear*-r13;omega
 ·clear*-r28;omega
 ·clear*-r6 r7;omega
 ·clear*-r27;omega
 ·clear*-aK;omega
 ·clear*-aO;omega
 ·clear*-r43;omega
 ·clear*-r44;omega
 ·clear*-aL;omega
 ·clear*-aJ;omega
 ·clear*-r24;omega
 ·clear*-r23 r6 r7 r9;omega
 ·clear*-r10 r12 r8 r9;omega
 ·clear*-r10 r21 r8 r9;omega
 ·clear*-r0 r3 r33 r5;omega
 ·clear*-r0 r3 r33;omega
 ·clear*-r18 r25;omega
 ·clear*-r18 aH r41 r8;omega
 ·clear*-r18 aH aM;omega
 ·clear*-ex;omega
 ·clear*-ey;omega
 ·clear*-ey;omega
 ·clear*-eu;omega
 ·clear*-ez;omega
 ·clear*-ez;omega
 ·clear*-tx;omega
 ·clear*-tw;omega
 ·clear*-ext₀;omega
 ·clear*-nc;omega
 ·clear*-nd;omega
 ·clear*-nonzero;omega
 ·clear*-;omega
 ·clear*-ext₀;omega
 ·clear*-;omega
 ·clear*-nc;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-aG;omega
 ·clear*-aA;omega
 ·clear*-eu ex na nb;omega
 ·clear*-eu ex nb;omega
 ·clear*-eu ex nb;omega
 ·clear*-aC;omega
 ·simp only[ue7] at aw;linarith only[aw]
 ·clear*-aD;omega
 ·clear*-r26 aA r0 r11;omega
 ·clear*-;omega
 ·clear*-r0;omega
 ·clear*-r3 r0;omega
 ·clear*-r11;omega
 ·clear*-r29 r0;omega
 ·clear*-r29 r18 r0;omega
 ·clear*-r29 r18 r0;omega
 ·clear*-r0 r7 r6 r5 r13;omega
 ·clear*-rootLoc aA aI r18 aG na nb;omega
 ·clear*-aB;omega
 ·clear*-rootLoc aA aI r18 aG na nb;omega
 ·clear*-av r7 r18 aF r13 r0;by_contra! bad;have b67:=av (by omega) (by omega) (by omega) d (by omega) (by omega);omega
 ·clear*-r40;omega
 ·clear*-;omega
 ·clear*-r20 r8;omega
 ·clear*-rootLoc na aA;omega
 ·clear*-rootLoc na aA;omega
 ·clear*-rootLoc na aA;omega
 ·clear*-rootLoc na aA;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end UnitCompanionNrFlat67
section UnitCompanionFourUFlat67
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
private def bKF:=tree85 jP (fun i=>[v0a,wmo,wmp,wmq,wmr,wp3].getD i v0a) (fun i=>[(wWJ),(wG2),(wE5),(wIW),(wFS),(wNA),(wIY),(wA),((fun t=>jD (t%268435456) (t >>> 28))),(wWZ),(wAZ),(wGB),(wC1),(wFd),(wVC),(wFG),(wBM),(wFj),(wEA)].getD i (wWJ)) (wWJ) 6 3 5
set_option maxHeartbeats 140000000 in
private theorem ao {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA fee restU restZ:ℤ}
 (w:0<=i)
 (D:0<= -i+e)
 (g9:0<=1-e)
 (j:0<=H)
 (c6:0<=1-i-H)
 (b3:0<= -H+e)
 (e0:0<=a)
 (y:0<=a-z)
 (f7:0<=z)
 (t:0<=1-z)
 (p9:0<=m)
 (f3:x6B o g m)
 (C:0<=k+2*i-m)
 (d6:0<= -2*d+o)
 (r:0<=1+2*d-o)
 (b6:x9r a d o i)
 (f:0<=yy)
 (g6:x7Q g yy)
 (J:0<= -l+2*s-o)
 (a8:0<= -d+o-z+i)
 (u:0<=k+3*i+T)
 (h6:bZm l i m)
 (aB:bZ7 a d o R g i e m)
 (I:bZq k a R H xr)
 (a0:bZj k a R H xr)
 (A:bZl l a o R g yr)
 (P:bZh l a o R g yr)
 (c0:x74 a o R T g uu)
 (N:x7X a o R T g uu)
 (k6:0<=a-o-yy+R-g+zz)
 (e4:x7y a o yy R g zz)
 (Q:x7Q xr yr)
 (b2:J6C l o yy R T g)
 (L:0<=4-R-T+v)
 (a5:x_m k l s a d o z i H)
 (b0:0<=4-rA)
 (b4:x_t R T v rA)
 (e6:bZH z)
 (d9:bZH i)
 (g0:J8o R T rA)
 (n4:J63 k z xr)
 (e7:J4G k z xr)
 (aA:J5j k s a d z i v)
 (uCrZ:0<=0-(yr-2*uu)\/0<=(yr-2*uu)-(8))
 (ucr:bZR e g o d)
 (aC:0<=1+o)
 (ull:J8v zz restZ g yy)
 (aD:0<=1-i)
 (av:0<=restU-(uu)+(-8)\/0<=(uu)-restU-(0))
 (plushirestU:0<=4-restU)
 (plushirestZ:0<=4-restZ)
 (plusintrestZ:J6J restZ)
 (pluslorestU:0<=restU)
 (pluslorestZ:0<=restZ)
 (plusplX:J8p xr)
 (aw:0<= -(rA-restZ+restU)+(0)\/0<=(rA-restZ+restU)-(8)):
 0<=4*k-1*l+2*a-1*z+13*i+2*v:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (eba k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA fee restU restZ)
   jFI
  (bKF (n75 ["qG(KOK|P(u.^4/A4x{>|","x#R;F0?6z*~dBmVP/g_^","'tt()FO#,:.hQYp51*h;","S]MT<A5}~&v]ab&>.UDy","'1u==d#P,{3w\\J<1T8Nv","y,qm7]@'Tu@E4g~.fHYw","LUw/k\\Cr*j`_|EFU3thd","48d+5119Y|R%CXWO2mYM",".2+>N}=MYe@l8@Sx[w5L","S+*4Tt@eMIY8s&*bW|o&","gv%zhhy;9>Z9+g9:Jo4q","NPbw*.i7'pE'2)I7~}r}","'FL*CD@2&Wx4,M>y^ea=","W'jc3be|n3HVu=,^ur$Y","B#c{M52P:(%**,#`7oGX","WA7EU~W,[|9+S|;@\\nOr","OKD}vGOGClNS8.%{,uc}","LNiB6HL3VIimJ[sU[2UK","+pFfaNazr*W'_+y*QhS=","6bcYzWfYGkayxr@837nf","Y)g(_zex'^o`5Ri[=o.r","M~,0J/3+~d6zo'CEj&k6","H(qKYH(5/W5.|3|a</h]","lfBK~<S8eJJpMgk~XPc'","#^&WJ./[e5$RoTtiAFT7","NyCBtC]BK`@,pcdL8.7d","56V2PSh/m^+rhuKASs\\&","f3P1~,*UWHIX%yRP)M?^","{0nf0oP3WYNZO^b?#py6","'l8&A\\cOT+\\Ss#HvRsI#","]SZ_hwTan`MtYz@.?a|l","gYONAS*57BeHI)U=KA>V","Et$'C//Il2s4veb{P(fG","a>nwK{NB?beH{Ee_MfPo","\\1EIw;A>.pMZ'4~oL+rY","2`H'0"]))
  ⟨⟨⟨⟨⟨w,⟨D,g9⟩⟩,⟨⟨j,c6⟩,⟨b3,e0⟩⟩⟩,⟨⟨y,⟨f7,t⟩⟩,⟨⟨p9,f3⟩,⟨C,d6⟩⟩⟩⟩,⟨⟨⟨r,⟨b6,f⟩⟩,⟨⟨g6,J⟩,⟨a8,u⟩⟩⟩,⟨⟨h6,⟨aB,I⟩⟩,⟨⟨a0,A⟩,⟨P,c0⟩⟩⟩⟩⟩,⟨⟨⟨⟨N,⟨k6,e4⟩⟩,⟨⟨Q,b2⟩,⟨L,a5⟩⟩⟩,⟨⟨b0,⟨b4,e6⟩⟩,⟨⟨d9,g0⟩,⟨n4,e7⟩⟩⟩⟩,⟨⟨⟨aA,⟨uCrZ,ucr⟩⟩,⟨⟨aC,ull⟩,⟨aD,av⟩⟩⟩,⟨⟨⟨plushirestU,plushirestZ⟩,⟨plusintrestZ,pluslorestU⟩⟩,⟨⟨pluslorestZ,plusplX⟩,⟨aw,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem _w (r:Cell .four o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:klv .four k l s a d o i b yy P R H T v)
 (aC:umA .four false (k+4*H) o l a g yy R T v fee):
 0<=4*k-1*l+2*a-1*(a%2)+13*i+2*v:=by
 have aA:=kEq r pr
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
 have aB:=r.data.second_source
 have aD:=r.data.denominator
 have r18:=r.data.second_factor
 have aF:=r.data.second_wronskian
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
 have av:=r.par
 have r31:=r.s0
 have aw:=r.ke
 have r33:=r.boost
 have aH:=r.h0
 have r35:=r.hc
 have aI:=r.tp
 have r39:=r.ro
 have r40:=r.one
 have r41:=r.sharp
 have r42:=r.sharper
 have tr:=r.tr
 have red:=r.red
 have yr0:=r.yr
 have hh:=r.hh
 have la:=r.large
 obtain ⟨r43,r44,aG,r46,r47,dy⟩:=r.ze rfl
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
 obtain ⟨x₀,y₀,u₀,z₀,hx,hy,hu,hz,det⟩:=aC
 rw[show x₀=xr by omega,show y₀=yr by omega,show u₀=uu by omega,show z₀=zz by omega] at det
 simp only[ujk,Bool.false_eq_true,if_false,if_true] at det
 obtain ⟨a₀,a₁,a₂,a₃,a₄,⟨a₅,a₆,a₇⟩⟩:=det
 refine ao (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%8)) (fee:=fee) (restU:=((uu)%8)) (restZ:=((zz)%8)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear*-r0;omega
 ·clear*-r0;omega
 ·clear*-r0;omega
 ·clear*-aH;omega
 ·clear*-r35;omega
 ·clear*-hh;omega
 ·clear*-r5;omega
 ·clear*-r5;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-r9;omega
 ·clear*-r10 r8;omega
 ·clear*-r11;omega
 ·clear*-aB r18;omega
 ·clear*-aB r18;omega
 ·clear*-r18 r44 r6 r7;omega
 ·clear*-aD;omega
 ·clear*-red;omega
 ·clear*-aG;omega
 ·clear*-r0 r13 aB r18 r44 r5 r6 r7;omega
 ·clear*-aI;omega
 ·clear*-r10 r12 r8 r9;omega
 ·clear*-r18 aF r41 r43 r8;omega
 ·clear*-ex;omega
 ·clear*-ex;omega
 ·clear*-ey;omega
 ·clear*-ey;omega
 ·clear*-eu;omega
 ·clear*-eu;omega
 ·clear*-ez;omega
 ·clear*-ez;omega
 ·clear*-tz;omega
 ·clear*-la;omega
 ·clear*-ex ey je op we;omega
 ·clear*-pa;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je op we;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je op we;omega
 ·clear*-aA;omega
 ·clear*-aw av na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear*-r29 r44 r18 r0;omega
 ·clear*-r0 r7 r6 r5 r13;omega
 ·clear*-aw av na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear*-r0;omega
 ·clear*-aw av na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear*-aw av na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear*-aw av na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear*-aw av na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear*-aw av na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear*-aw av na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear*-aw av na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear*-aw av na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ eu ez;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end UnitCompanionFourUFlat67
section UnitCompanionQaRoot67
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
private def bKG:=tree85 jP (fun i=>[v0b,wp4,wp5,JSP].getD i v0b) (fun i=>[(wD7),(wIi),(wAl),(wDO),((fun t=>jD (t%268435456) (t >>> 28))),(wRG),(wNW),(wCg),(wV2),(wAs),(wHt),(wM3),(wCs),(wEu),(wBj),(wXB),(wSU),(wE4),(wNL),(wE5),(wC),(wE),(wAV),(wCy),(wG1),(wBk),(wB1),(wHy),(wQT),(wIR),(wGp),(wMM),(wJC),(wEO),(wOi),(wHu),(wWB),(wDA),(wBE)].getD i (wD7)) (wD7) 6 2 6
set_option maxHeartbeats 140000000 in
private theorem ap {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rC rD Pay rem67:ℤ}
 (aG:0<=i)
 (I:0<= -i+e)
 (f:0<=H)
 (c5:0<=1-i-H)
 (d6:0<=a)
 (c6:0<=z)
 (h0:0<=m)
 (f0:x6B o g m)
 (r:0<=k+2*i-m)
 (d3:0<= -2*d+o)
 (a0:0<=1+2*d-o)
 (h:x9r a d o i)
 (M:0<=g)
 (q:0<=yy)
 (u:0<= -l+2*s-o)
 (F:0<=k+3*i+T)
 (a9:bZm l i m)
 (c0:x7r a i R m)
 (U:xKv o g m a i R)
 (b6:bZq k a R H xr)
 (a4:bZj k a R H xr)
 (b9:bZl l a o R g yr)
 (j:bZh l a o R g yr)
 (b0:x74 a o R T g uu)
 (D:0<=a-o-yy+R-g+zz)
 (f1:x7y a o yy R g zz)
 (a6:xvt uu zz yr)
 (y:bZ2 yr uu zz)
 (d1:xfl k s a d o z i b)
 (c2:0<=1-rA)
 (g8:0<=rC)
 (a2:0<=1-rC)
 (P:J4m yy g rA)
 (A:x8v d)
 (f5:J4X yy g rA)
 (e5:J8U k z rC)
 (a3:bZH yr)
 (aF:bZH d)
 (e7:J4X k xr rC)
 (aC:0<=2*k+d+z+7*i-2*b+2*T)
 (ucr:bZR e g o d)
 (aH:0<=1-i)
 (ubn:0<=1-b)
 (ubd:bZs b i)
 (ubg:xcX rA)
 (av:bZo b m k i)
 (plusqrr:0<=g+a+R+d-o\/0<=4*(g+a+R+d-o)+2*(o+2*g-a-e+i+1)-m)
 (plusrcap:0<=Pay-R+T+rem67)
 (plusrhi:0<=2-rem67)
 (aA:0<=Pay-(0)\/0<=(-2)-R+T)
 (aB:J8I Pay R T)
 (aw:0<=Pay-(8)\/0<=(6)-R+T)
 (aD:0<=v-g+yy+rA):
 0<=4*k-2*l+1*a+2*d-1*o+1*z+17*i-5*b+4*yy+2*T+2*v+1*Pay:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (ebd k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rC rD Pay rem67)
   jFJ
  (jP 32 (bKG (n75 ["ck*[3{{I^?q{|ir_e;9X","Q[|/px;^.ALhZNTK/OCO","7yj297(g_Bz:ZQ*9nnuX","Fp06>Va:oZo>xx/t;Y01","L9vv?.2+mFRw4h|^6QhW","C2mr.SKD.iDVNS~&B5*8",">IK~j_a?WXBU/X,]9x}Y","uEGhImaI7RLE*Hj7rO8[","ZwstB&Clt&J(mP,[L.ML","wa*;RJ)Rx^A3dM3^AoT(","/faIP=Jxr.)==F)*2,,n","qm)qxi~.y]}n{,DY$p`=","zDcM:&R}:fS.X=7]LIW)",";'>LWo>m9>R`A;Q,'L@G","/1L\\|JE2=cJig37IqHFG","6;%oi)HuO;na`BUD&gPV","RcpX[l/2^01m*GB<a{kA","pMj=W7m{h?0.qWw}iFz8","XoCvBUjPLzfxT%p%mXp<","IOe6~zs0[=*Pxikh],I<","4Dy&Yv8Oh3U$ekU=>PZ?",",~3f0^O@>}U<:c]m(]4P","80<LzYsI;LpGS.%}hr%Y","dZ0&~wtVoUMtEn,)8Prw","f]}VH`y~)@#N3T#3*B8'","WJ?W,;fEeMhq.d?#yDJ?","6qcu<P0D^8>&TG)TV.^n","coZF6y?=sVZ*M#%JV_oE",">BYm$6dbm3n8'xF^R|{D","wB37Cf<DSr6LM8HXzV)g","?~#|/raO^\\BM#eBxXN@6","#IfjJ3]HanJ;inDXjjDp","VZGnho*>q,t2_TpB2|]>","SCI5pct(1$9/v2)MT8uI","fy(}[%ddq[4$P2zXZTrs","=wc<|2S2\\z{6K7I5)B=c","$3I9+E10?RLSaoU_Ts{<","HSe+^lADq@Rl4]G%z#cV","$=@Q/R%W30RfCveKVO)8","'DcgoQ`WW&1q%jkYJ>rc","X[]I')mGEaE?_tnIfMS1","7K}fM&1CCT|pZB@}|38'","&~m5WbRuG_kzBDcli9Rh","0y1wH:Wn3ApCBPa)@d$C","{EVi`k0Sj@$P6]xIX,c*","66f?>`(,d:(H^%{q~T,&","<rs3%Zg)E|}j$piD<8Sq","r#B1k>HXG|j'u(Dq*\\r.","3QXM&b^,uBq0xHJ'{o&n","9Gh(=m?YY~C'S]xV/\\0Q","C*'<P=Tl)si8'&gL8%et","yjhpe3J>+YjJ9P&I@[f7","18jKi7dy_.{r^pyBoE/x","k#uMN5wJ.za*,C@,Wl=5",":JHUGk3+;EOfKcR*&mPW","pT`@H(<zy4V10itGvz)|","f@yWNb,jjJ^LcJJu6(L9","aU9fG'S\\"])) (bKG (n75 ["5jVlsQ>3Lwx`w.p]|e|#","G?K<*L)bh:NHhy465cY4","1VwIcM_.kZpGhI/yL@b4","Hba&wmnHSncqI&7vjAu$",",|I(I3(Rw;~?Xx(c+qbC","N?Bh]('c\\AFiryVV=LHr","'MZ+9E:J2d'<]cyUc_hI","#B?vp7flU;JyfpF8%'ul","PZkkRfO8;Q_[S2p\\b=4\\","u(b^Q1%RL'Q+fL+';=3`","__:uYP.@8gh>(Zi$PY)a","?j5:Q)*}wN8/JG(tb^,r","@F^T~6`+SW&M+g&cNxr,","0a9hO<@`3_lA2;sZu}sm","/FwS8</J+|^m^(+Y,.E5","xv*0W?bT^a,$pY7n:jg\\","t3h<pBN3azWG(]^D[j0h","4mnLPw@`Nqa@'QI[~QfA","Sq2$%9ZCs9FEKJ(%mVtA","tn~a/~vMJwwcV8rff78j","pz|MZcgFHTd,kl5q4cN/",">MhCzvG}bezcXM=lUTJS","GQ>bUe{,?]kVP':?`eT]","mz3OuD8h%j2VN0n__42V","m${pl1Q@]l4|qGwSR3/(","*mARv<sS/>o=O1y%Eh3'","]f#ya)qOx:.2NH3b3K3t","{.[^W=NE.]GUf0)p>Pb9","BJQ{'/|'?fGVj3hp+j0J","5G`3<7c?~j4o<4_ZSd`s","dA,GsyYjYVMUSx|$@7qL","zj1(FJC{^x.??rub<GUF","<'~g{+:'Sk:[P>iUVJ"])))
  ⟨⟨⟨⟨⟨aG,⟨I,f⟩⟩,⟨c5,⟨d6,c6⟩⟩⟩,⟨⟨h0,⟨f0,r⟩⟩,⟨⟨d3,a0⟩,⟨h,M⟩⟩⟩⟩,⟨⟨⟨q,⟨u,F⟩⟩,⟨⟨a9,c0⟩,⟨U,b6⟩⟩⟩,⟨⟨a4,⟨b9,j⟩⟩,⟨⟨b0,D⟩,⟨f1,a6⟩⟩⟩⟩⟩,⟨⟨⟨⟨y,⟨d1,c2⟩⟩,⟨g8,⟨a2,P⟩⟩⟩,⟨⟨A,⟨f5,e5⟩⟩,⟨⟨a3,aF⟩,⟨e7,aC⟩⟩⟩⟩,⟨⟨⟨ucr,⟨aH,ubn⟩⟩,⟨⟨ubd,ubg⟩,⟨av,plusqrr⟩⟩⟩,⟨⟨plusrcap,⟨plusrhi,aA⟩⟩,⟨⟨aB,aw⟩,⟨aD,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem _y (r:Cell .qa o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:klv .qa k l s a d o i b yy P R H T v)
 (Pay:ℤ) (rootLoc:R-T-(R-T)%4<=Pay):
 0<=4*k-2*l+1*a+2*d-1*o+1*(a%2)+17*i-5*b+4*yy+2*T+2*v+1*Pay:=by
 have av:=kEt r pr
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
 have aw:=r.data.second_source
 have aC:=r.data.denominator
 have r18:=r.data.second_factor
 have aD:=r.data.second_wronskian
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
 have aB:=r.par
 have r31:=r.s0
 have aA:=r.ke
 have r33:=r.boost
 have aG:=r.h0
 have r35:=r.hc
 have aH:=r.tp
 have r39:=r.ro
 have r40:=r.one
 have r41:=r.sharp
 have r42:=r.sharper
 have tr:=r.tr
 have red:=r.red
 have yr0:=r.yr
 have hh:=r.hh
 have la:=r.large
 obtain ⟨r43,r44,aF,r46,r47,dy⟩:=r.ze rfl
 obtain ⟨J,W,je,we,op⟩:=loc_old r.raw rfl
 simp only[Tag.route,Route.point] at op
 obtain ⟨previous,Ext,old₁,old₂⟩:=pr.2 rfl
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨na,nb,⟨nc,nd,ne,nf,ng⟩⟩:=he
 subst zd
 refine ap (Pay:=Pay) (rem67:=((R-T)%4)) (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%2)) (rB:=((xr+uu)%2)) (rC:=((xr)%2)) (rD:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear*-r0;omega
 ·clear*-r0;omega
 ·clear*-aG;omega
 ·clear*-r35;omega
 ·clear*-r5;omega
 ·clear*-;omega
 ·clear*-r9;omega
 ·clear*-r10 r8;omega
 ·clear*-r11;omega
 ·clear*-aw r18;omega
 ·clear*-aw r18;omega
 ·clear*-r18 r44 r6 r7;omega
 ·clear*-r27;omega
 ·clear*-aC;omega
 ·clear*-aF;omega
 ·clear*-aH;omega
 ·clear*-r10 r12 r8 r9;omega
 ·clear*-r10 r21 r8 r9;omega
 ·clear*-r20 r8;omega
 ·clear*-ex;omega
 ·clear*-ex;omega
 ·clear*-ey;omega
 ·clear*-ey;omega
 ·clear*-eu;omega
 ·clear*-ez;omega
 ·clear*-ez;omega
 ·clear*-tv;omega
 ·clear*-tw;omega
 ·clear*-previous;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-ex;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-aA;omega
 ·clear*-av;omega
 ·clear*-r29 r44 r18 r0;omega
 ·clear*-r0;omega
 ·clear*-r3 r0;omega
 ·clear*-r3 r0;omega
 ·clear*-rootLoc aA aB na;omega
 ·clear*-r33 r0 r3 r5 r11;omega
 ·clear*-r41 aD r43 r8;omega
 ·clear*-rootLoc;omega
 ·clear*-rootLoc na;omega
 ·clear*-rootLoc na;omega
 ·clear*-rootLoc na;omega
 ·clear*-rootLoc na;omega
 ·clear*-op;omega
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
local notation "∂" => xmE
local notation "deg" => xdc
attribute [local irreducible] Ndom
private theorem aq (p:K[X]) (pn:p≠0):planeMap p≠0:=
 fun z=> pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
private theorem a7 (x:L) (a b:K[X]):
    ext (planeMap a)*ext (planeMap b)=0\/
      ord x (ext (planeMap a))<=ord x (ext (planeMap a)*ext (planeMap b)):=by
 by_cases za:ext (planeMap a)=0
 ·left;rw[za,zero_mul]
 by_cases zb:ext (planeMap b)=0
 ·left;rw[zb,mul_zero]
 right
 rw[ord_mul x za zb]
 have nn:0<=ord x (ext (planeMap b)):=by rw[ucj];positivity
 omega
theorem kMf {D:ubN} {s:ubh D}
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
 have gn:=(_root_.map_ne_zero ext).mpr (aq _ (C_ne_zero.mpr A.gamma_ne))
 have nz:=mul_ne_zero gn Wn
 rw[lc] at nz
 have bound:=uhn x nz (a7 x A.G B.den)
   (a7 x (A.secondG B) A.layer.den)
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
theorem kMh {c:Tag} {flag active flat:Bool} {Pay:ℤ} (r:Cell c o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)
    (p:klv c k l s a d o i b yy P R H T v)
    (aw:ulN c flag active (k+4*H) o l a g yy R T v w fee)
    (av:e=1->i=0->a=1->∀ j:ℤ,h=4*j->2*j<m->m<=1)
    (common:c.zero=false->d+2*min g g₁<=P) (root:u2s c flat R T Pay)
    (aC:0<=exc) (aB:e=1->i=0->H=0->0<a->1<=exc):
    0<=ufH c flag flat k l s a d o (a%2) i b yy P R H T v w fee Pay:=by
  have aA:e=1->i=0->a=1->h=0->m<=1:=by
   intro en iz an hn
   by_contra! hm
   exact (not_le.mpr hm) (av en iz an 0 (by clear*-hn;omega) (by omega))
  cases c with
  | nq => exact Kcm r p exc aC aB (common rfl) aA
  | ns => exact le_refl (0:ℤ)
  | eb => exact Kck r p
  | eight => exact K0f r p aw
  | four =>
    cases flag
    ·exact _w r p aw
    ·exact le_refl (0:ℤ)
  | ha => exact le_refl (0:ℤ)
  | qa => exact le_refl (0:ℤ)
  | nr =>
    cases flat
    ·exact le_refl (0:ℤ)
    ·exact _v r p (root rfl) (common rfl) av
  | _ => exact le_refl (0:ℤ)
theorem kMi {F:Type} (c:Tag) (flag flat:Bool) (set:Finset F) (k l s a d o z i b yy P R H T v w fee Pay:F->ℤ):
  (∑ x∈set,ufH c flag flat (k x) (l x) (s x) (a x) (d x) (o x) (z x) (i x) (b x) (yy x) (P x) (R x) (H x) (T x) (v x) (w x) (fee x) (Pay x))=
  ufH c flag flat (∑ x∈set,k x) (∑ x∈set,l x) (∑ x∈set,s x) (∑ x∈set,a x) (∑ x∈set,d x) (∑ x∈set,o x) (∑ x∈set,z x)
   (∑ x∈set,i x) (∑ x∈set,b x) (∑ x∈set,yy x) (∑ x∈set,P x) (∑ x∈set,R x) (∑ x∈set,H x) (∑ x∈set,T x)
   (∑ x∈set,v x) (∑ x∈set,w x) (∑ x∈set,fee x) (∑ x∈set,Pay x):=by
 cases c<;>cases flag<;>cases flat<;>simp only[ufH,Bool.false_eq_true,ite_false,ite_true,Finset.sum_const_zero,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]
theorem kMj (c:Tag) (flag flat:Bool) (k l s a d o z i b yy P R H T v w fee Pay j V₀ W₀ F₀ E₀:ℤ)
  (r:0<=ufH c flag flat k l s a d o z i b yy P R H T v w fee Pay) (ij:i<=j) (vv:v<=V₀) (ww:w<=W₀) (ff:fee<=F₀) (ef:Pay<=E₀):
  0<=ufH c flag flat k l s a d o z j b yy P R H T V₀ W₀ F₀ E₀:=by
 cases c<;>cases flag<;>cases flat<;>simp only[ufH,Bool.false_eq_true,ite_false,ite_true] at *<;>omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end UnitCompanionCharge67
