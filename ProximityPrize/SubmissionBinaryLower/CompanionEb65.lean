import ProximityPrize.SubmissionBinaryLower.TreePack85
import ProximityPrize.SubmissionBinaryLower.Arrays85
import ProximityPrize.SubmissionBinaryLower.Props85
import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option Elab.async false
set_option linter.all false
private abbrev _zz5 {a b c d e:Prop} (x:a) (y:b) (z:c) (w:d) (u:e):=And.intro (And.intro x y) (And.intro z (And.intro w u))
private abbrev _zz6 {a b c d e f:Prop} (x:a) (y:b) (z:c) (w:d) (u:e) (v:f):=And.intro (And.intro x (And.intro y z)) (And.intro w (And.intro u v))
private abbrev _zz7 {a b c d e f g:Prop} (x:a) (y:b) (z:c) (w:d) (u:e) (v:f) (q:g):=And.intro (And.intro x (And.intro y z)) (And.intro (And.intro w u) (And.intro v q))
private abbrev _zz8 {a b c d e f g h:Prop} (x:a) (y:b) (z:c) (w:d) (u:e) (v:f) (q:g) (r:h):=And.intro (And.intro (And.intro x y) (And.intro z w)) (And.intro (And.intro u v) (And.intro q r))
open ProximityPrize.SubmissionBinaryLower.Ar85
open ProximityPrize.SubmissionBinaryLower.ue5
open ProximityPrize.SubmissionBinaryLower.IntSum67.Hdr74
open ProximityPrize.SubmissionBinaryLower.IntSum67.ubO
section ProofsCompanionEb65
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
private def bKA:=tree85 jP (fun i=>[jGUn,jGUo,jGrx,jGMQ,jGry,jGMR,jGUp,jGMS,jGUq,jGrz,jGr0,jGUr,jGUs,jGUt,jGr1,jGUu,jGr2,jGr3,jGr4,jGr5,jGr6].getD i jGUn) (fun i=>[(wI2),((fun t=>jD (t%268435456) (t >>> 28))),(wBI),(wHL),(wCM),(wP5),(wSs),(wMP),(wA),(wIT),(wGQ),(wIP),(wDS),(wBn),(wP2),(wQm),(wFN),(wC1),(wM0),(wG6),(wBx),(wF7)].getD i (wI2)) (wI2) 6 5 5
private theorem _c1_ea0b (c1 c2 x : ℤ) (h : c1 + 1 = c2) : 0 <= c1 - x \/ 0 <= x - c2 := by omega
set_option maxHeartbeats 140000000 in
private theorem uDkI {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (P:0<= b)
 (a7:0<= -i+e)
 (J:0<= H)
 (E:0<= 1-i-H)
 (d8:0<= a)
 (d3:0<= m)
 (w:0<= k+2*i-m)
 (e0:0<= -2*d+o)
 (j:0<= 1+2*d-o)
 (y:bZDN a d o i)
 (a9:0<= g)
 (p:0<= yy)
 (a5:bZAC g yy)
 (K:bZIk s l o)
 (r:0<= k+3*i+T)
 (d4:bZBl R e π₀)
 (q:bZEO a i π₀ e m d o)
 (c1:bZBx l i o g m)
 (d5:bZm l i m)
 (W:bZAI o g m a i R)
 (f:bZG s yy R T g)
 (rowX63:bZ7 a d o R g i e m)
 (L:bZq k a R H xr)
 (B:bZj k a R H xr)
 (b1:bZBE k s a d o z i b)
 (ucr:bZR e g o d)
 (ud9:0<= 1+o)
 (ucp:bZDV e o d g)
 (ub3:0<= 1-i)
 (ugo:bZAA a z)
 (uCru:0<= (2)-(-1*a+2*o+z)\/0<= (-1*a+2*o+z)-(4))
 (uCrv:0<= (-2)-(d+R)\/0<= (d+R)-(-1))
 (uCrw:bZEJ R xr)
 (ueV:bZDB g yy)
 (uCrx:bZFl R xr)
 (uCry:0<= (4)-(4*R-2*xr)\/0<= (4*R-2*xr)-(8))
 (uCrz:0<= (4)-(-1*a+2*o+z)\/0<= (-1*a+2*o+z)-(6))
 (uCr3:0<= (-8)-(4*R+2*xr)\/0<= (4*R+2*xr)-(-4))
 (uhI:0<= (-4)-(4*R+2*xr)\/0<= (4*R+2*xr)-(0))
 (ufM:0<= (-12)-(4*R+2*xr)\/0<= (4*R+2*xr)-(-8))
 (uCr4:0<= (0)-(-1*a+2*o+z)\/0<= (-1*a+2*o+z)-(2))
 (uCr5:0<= (-1)-(d+R)\/0<= (d+R)-(0))
 (uCr6:0<= (-2)-(-1*a+2*o+z)\/0<= (-1*a+2*o+z)-(0))
 (uCr7:0<= (0)-(4*R-2*xr)\/0<= (4*R-2*xr)-(4))
 (uce:bZAd a z)
 (udd:bZDb k)
 (plusyz:0<= z):
 0<=1*k-1*s+1*d+2*z+1*i:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (ebX k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA)
   jFe
  (jP 20 (bKA 0x9ce9707f611a28110a4048299dbf8893d0bd0030162c280f9562d09b06484881409d8ff768088b8d996848503d26e58304050508108a39dcfc0fe43a80188b1613878e0f8d94182050c0204676be127a0380e11) (jP 27 (jP 45 (jD 132485 0x73a7f47b) (jP 13 jGry (wHL 0x307d8490a253a7f11ad2d))) (jP 13 (bKA 0xb446605b16079594182050c02046757fe50c3b41c079435d4e32383e3650608143008119daf865da0e0395020f) (jP 44 (bKA 0x996914262d96a654614a530270cf05bf2251330e05b3abfb9a44afbd84a6482bf00188a1c1907a7067da4250998380b6757fb8d243609464815ec006230685e1e84e850213) (jP 44 (jP 20 (jP 34 (jP 41 (bKA 0x2b3a9905880139d6f07c14f82aee82d2284c5b2da899051208118763e08706404c166f42f4eca1aea71940faa407224b2407c38478b071d3fac4b02501707a01133aac0d62b3abf804014aef82abfac0b0143103a7f9aee200a2ba76483c839d3f9e1065a80050ac40381e55f50d2bd202e34616000f8ebfff075f844d07cfea366501c9884898da3ac85621020b9d5fa92380f2be4174f6abd800009060507c0c41b00c8e6e00b8d1858003fceb7f81fbef47089a101fb012fbe40ba1800f8eb7f07fb1d711683e6f1b0b02900439d7f806aa2a280c17cc0a0230787fb8801e4e35) (bKA 0x5494282ec0b5220102675be2251841680e03ba6518e0d8c9414e230c0204675fe26073d01e879c2836c0b52201026767ea1048a1680e03a04141306630204e81cc400c4470a0ec7da40ba6344026976536d45acd9ac982707c6d82372390cebfdc2030738c600f43c83068d601b110b03183b9f0f631006e3db32a101e1c1b192829c46180408cf0fc02297a03d0f58e0d8c9414e230c0204675be0219bd01e872836c0b5220102675fe01d5090c8b407a1ca0db02d48804099d9fe904606322d01e879ad6b497860d1ac03646063078be044cc6200dc7da8b4201c1b192829c9008119d9f89c08667a03d0e2b0f704082e757ea3f401bc0ba7c162080018ebfe3c214045fcac6c2c0a4010e763ed044c34a0305e33)) (wFN 0x383e3650538440a180408ceffc1af4)) (bKA 0x10841c708b44883cdf58d013a7b489b2da89a90f0fc11fe7b59ceee7f0629f73560881cd0040a868521ea8c294b41051e20d3b9f00302830634166f7461f5c3f84df9059d8ff930d61be3497128f416c0051a868561f29b83fed7429c57eec7f612e1cc3f03517e09c2687d02660031183c350fa2f970fe137e416763fe4c45f1a4b8947a0b60028d430290f95b83fed7429c57eec7f612e3f81a8bf04e1343e813300188c1c1907d13170be137e416763fe2a4673c3df17128f419f00146a1a16078b85f09bf20b3b1ff15330f7c5c4a3d067c0051a860541e85e9d9435d4e32db80fc67281f8840a080004c76be0be3750219fa9c06e31940fc3e180004c75fe4205b1ba810cfbd2a2d)) (wF7 0x39748490b003b1ffe2d))))))
  (_zz8 (_zz6 P a7 J E d8 d3) (_zz6 w e0 j y a9 p) (_zz6 a5 K r d4 q c1) (_zz6 d5 W f rowX63 L B) (_zz6 b1 ucr ud9 ucp ub3 ugo) (_zz6 uCru uCrv uCrw ueV uCrx uCry) (_zz6 uCrz uCr3 uhI ufM uCr4 uCr5) (_zz6 uCr6 uCr7 uce udd plusyz bad62))
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r65eb (r:Cell .eb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .eb k l s a d o i b yy P R H T v):
 0<=1*k-1*s+1*d+2*(a%2)+1*i:=by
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
 have _m0 : (2*xr) % 4 = 0 := by clear * - r32 r30 na nb nc nd ne nf ng nh ni op we je ex ey; omega
 refine uDkI (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 .clear * - r3;omega
 .clear * - r0;omega
 .clear * - r34;omega
 .clear * - r35;omega
 .clear * - r5;omega
 .clear * - r9;omega
 .clear * - r11;omega
 .clear * - r15 r18;omega
 .clear * - r15 r18;omega
 .clear * - r18 r44 r6 r7;omega
 .clear * - r27;omega
 .clear * - r17;omega
 .clear * - red;omega
 .clear * - r47;omega
 .clear * - r38;omega
 .clear * - r39;omega
 .clear * - r18 r23 r44 r7;omega
 .clear * - r12 r8;omega
 .clear * - r10 r12 r8 r9;omega
 .clear * - r20 r8;omega
 .clear * - r18 r25 r43;omega
 .clear * - r18 r19 r41 r43 r8;omega
 .clear * - ex;omega
 .clear * - ex;omega
 .clear * - previous;omega
 .clear * - r29 r44 r18 r0;omega
 .clear * - r0 r7 r6 r5 r13;omega
 .clear * - r29 r44 r18 r0;omega
 .clear * - r0;omega
 .clear * - ;omega
 .clear * -;omega
 .exact _c1_ea0b _ _ _ rfl
 .clear * - r32 r30 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 .clear * - r32 r30 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 .clear * - r32 r30 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 .clear * - _m0;omega
 .clear * -;omega
 .clear * - _m0;omega
 .clear * - _m0;omega
 .clear * - _m0;omega
 .clear * -;omega
 .exact _c1_ea0b _ _ _ rfl
 .clear * -;omega
 .clear * - _m0;omega
 .clear * - ;omega
 .clear * - r32;omega
 .clear * - ;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end ProofsCompanionEb65
section ProofsCompanionPb66
section UnitCompanionEb66
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
private def bKB:=tree85 jP (fun i=>[jGBA,jGr7,jGUv,jGB1,jGBR,jGBS,jGH3,jGMT,jGBB,jGH4,jGH5,jGMU,jGr8,jGsA,jGsB,jGFR,jGMV,jGUy,jGMW,jGH6,jGsC,jGUz,jGsD,jGU0,jGsE,jGsF,jGU1,jGMX,jGMY,jGsG,jGsH,jGsI,jGUw,jGUx,jGr9,jGsJ,jGH7,jGsK,jGsL,jGsM,jGsO,jGsP,jGsN].getD i jGBA) (fun i=>[(wRC),(wZc),(wAB),(wHd),(wAx),(wbb),(wKn),(wEb),(wAg),(wCN),(wC),(wMQ),(wNc),(wAq),(wE3),(wAN),(wBZ),(wBS),(wAF),(wCY),(wA3),(wAa),(wFP),(wG0),(wBX),(wIR),(wMG),(wNw),(wBs),(wJD),(wA),(wP3),(wJW),(wAt),(wRS),(wCS),(wMx),(wEN),(wDm),(wDS),(wCG),(wKe),(wRE),(wIP),(wHl),(wMO),(wFR),(wPM),(wEc),(wU9),(wRM),(wCg),(wCl),(wC0),(wKL),(wD2),(wAh),(wD1),(wCf),(wIQ),(wFA),(wVz),(wCR),(wEl),(wBA),(wOe),(wEE),(wLK),(wBg),(wGP),(wIW),((fun t=>jD (t%268435456) (t >>> 28))),(wLP),(wCT),(wUA),(wLQ),(wDo),(wAu),(wLJ),(wCF),(wBy),(wCq),(wA7),(wI9),(wJ5),(wG1),(wGT),(wFj),(wHo),(wUS),(wQP),(wP7),(wAk)].getD i (wRC)) (wRC) 6 6 7
set_option maxHeartbeats 140000000 in
private theorem uDkY {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (N:0<= i)
 (a7:0<= -i+e)
 (d7:0<= 1-e)
 (J:0<= H)
 (E:0<= 1-i-H)
 (d8:0<= a)
 (d3:0<= m)
 (V:bZAT o g m)
 (w:0<= k+2*i-m)
 (j:0<= 1+2*d-o)
 (y:bZDN a d o i)
 (d9:0<= s)
 (p:0<= yy)
 (d0:0<= -l+2*s-o)
 (r:0<= k+3*i+T)
 (d4:bZBl R e π₀)
 (C:bZAh T π₀)
 (d5:bZm l i m)
 (f:bZG s yy R T g)
 (L:bZq k a R H xr)
 (B:bZj k a R H xr)
 (c2:bZl l a o R g yr)
 (e1:bZAs a o R T g uu)
 (d6:bZF3 a o yy R g zz)
 (a2:bZAC xr yr)
 (c3:bZC4 uu zz yr)
 (h:bZMu R T v)
 (d1:bZF2 k l s a d o z i v)
 (Q:0<= 2-rA)
 (t:0<= -R-T+2*v+rA)
 (b3:0<= -4-yy-R+T+g+rA\/0<= yy+R-T-g-rA)
 (umO:bZDc a e i m)
 (u76:bZEy R T)
 (uhG:bZAA R T)
 (uq1:bZEy g yy)
 (ucp:bZDV e o d g)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ubd:bZs b i)
 (ufx:bZBr π₀ i a m e)
 (uAHF:bZZ R)
 (plusboost62:bZGI b a k i m)
 (plusboost63:bZo b m k i)
 (ub0:bZEr xr)
 (ueV:bZJ5 xr)
 (ueu:0<= (-12)-(xr)\/0<= (xr)-(-8))
 (uAj9:bZHj a z xr)
 (uv3:0<= (-4)-(yy-1*g+yr)\/0<= (yy-1*g+yr)-(0))
 (ucR:0<= (-2)-(-1*a+2*o+z)\/0<= (-1*a+2*o+z)-(0))
 (uCr1:0<= (-6)-(l-o)\/0<= (l-o)-(-4))
 (uCr2:0<= (2)-(a-1*z+2*R)\/0<= (a-1*z+2*R)-(4))
 (ubp:0<= (-4)-(R-T-rA)\/0<= (R-T-rA)-(0))
 (plusintD:bZEt d)
 (uce:bZAd a z)
 (udd:bZDb k)
 (uds:bZEu k)
 (plusred:bZAC g yy)
 (plusyz:0<= z):
 0<=1*k+1*d+2*z+3*i-2*b+1*v:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (ebX k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA)
   jFf
  (jP 45 (wRC 0x71e04ff80ae7821b10a10a233abc416f) (jP 38 (bKB 0x5679c3c1fa03673c6009080000399fd1f9f781f13f466206d872767f400ce604447c13a770d039f0d42c0e32011ccf88803c13783e1f829c340e7c350b038ba011ccf88803c1378401fce9cb892073d1aa5221b07c137ca0e67e148cc67017826e1586e0b872073912ad2246178fa8399df04a99ce07026e1385f81c606282503440e00884ecb817dc19e7d1900442c1058002b144404604340b100f0c63e0578e5ff04c5712fbd982c88a0fce9cbf32607398089a99480201292aa83f85172468a391cc0330801e517f00fcc013980ce2281ebf064f9300204c298290c00901285100ee029806058448e47c8f02017f3cc49b22082e5f993039cc044d4ca401009495541fc28a4b468a391cc0330801e517f00fcc013980ce2301e03c781ee7821b10a10a233afc67826e0e80e1d) (jP 56 (jP 35 (wC 0xc0284684c) (jP 35 (jP 47 (jP 43 jGUv (wMQ 0xf87e04fffa3d090148423c5311c4901097397e9c2665a2e4b823f)) (jP 33 (jP 32 (jP 30 (bKB 0x64c2b24487b82e6ad5f4fa3070b07000921a101c73bfb222222c5898981b01598fb274e38367e883281438c1c8fc18a20058a25e084bf391c0d9bd106502941c8fc139440098a25e084b735f813b9fe41e09e27a03e1101d6033c8d04ff39df9992107f1eee23c43c57b955f2108af3115381e9f906098460d00e35042140100bf397f56cf1358944310c04655720e8a709b93a76c7c1fcff41e13c586078882793071c8f9e144d8f81589321e4c0580d49fac5b92c149288d4a9509f05ae73f44e0ce1261861a821231e0d2391f9c84c0283538940130b1127113012604425c7c15e6fd1c1e130909c4209919711f391fe430286945c03e2264e23643923e7f167c0e7ce00c3394311ead04593b134fb48e47ce011d181d39fe9a019233f33a4303a031c4b21c86b3e030e67f43c178470be214c8315fe2299c8fbc8381008ba329821e2988f10ec8803fe4c16074645446952a4e0b9fa20c60d100589ce57ed212450a24530120eef8179fe8e0f09870820d21a4539caff2180991f130932711b2190df5bc4e181cf2e01a12e50626e268a5285ca270107d698e57617011c4c1a52b7d469131c97483019e278ce1a023b) (bKB 0x66adb18609d38e1a04ffded1a60e57c511005944e083c200ffe0de7f9cf3a180a326005c72be588f164204e23c4f9f602e51d4454f07e7f3e48261a36399f48b326258b1d60224fe952a49b71152703b64e630001cdfd8849e298c194dc3703c3604ffefa426548a4b1cffc491222c5810784a978ab0b95b64e9d52a54387813ff886a1080e57c54440492823f0803f1c1e04fdf10d42101caf3951101122823f0892738781cf86a10198395f151e40492823f0803f214891f07f3fd0b84f222c0a160a60452ce57cb12eb808c4bab17483147fe3f027ff011cf27c240b0824a1cb2094ba44e6f8c03f2d90294bc4ea753025c3f45c603e6f420a220032120608000e39bf824744db717482b31dc1e04fdf10d42101caf39560448a08fc2035d142756a18f4c7a2a0040a8870442942d826100c03489639bfc586a21470848f53d80f10f183027fe089610060c26737d0942e09023f08d07a54a91c1c09ffc4331605842e72bdd24924a2811f8487fc2943500c7bd782e7cf0040f11c75108601c80fa737ec7110c3e4d7c42f112d5ec06e7786e0a54a94e9dc3409ffc4351120737e219c408a047e0f87fe0dcfe8c1c6030848b051cdfe123442018594b0139ce70d027ff10d443a0737e219c408a047e1007f7274ed9c3409ffc4350d3072be288802ca047e0f87f58b7258291911d9e0dcfe8c1c60306c4c1472be916124006c594b0139ce788c09f7c200ff1d44997791672b92b24568f023e149bf636706813f7c4351a1caf394440132811f83e6bd641c8522233c1409ffc433152324e73fe2064528a047e1119fe0dfb1813152148b1d2fa37c48594b00f89e1a2a5d)) (bKB 0x2b6c9d3861c09ffa2a0cba004ce5fbc2641912a083c2341ea54a9c3c09ffd5240a1c8f712d480528a041e1007f83809ff512b1c400f03e50723db38252806488a3041e162eff0fc0f7f480aecca0723df16bfc80112e2e041e13ade4230e04ffd190a0e9fbe01c911041e0e2cee781590406737f85129c00aabfb387813ffa360433163399e942924a08fc2055f25829b8abc3409ffd1b0c08c8c939d4f012512513043e1229e2217)) (bKB 0x2c4e9c30e04ffd15065d002672fdd9420c88d043e11a0e27c27e04fe7f44f531a052ec271707890723d3f6e4406089e26f043e1c2feb24a07))) (wA 0x846870))) (jP 34 (jP 35 (wC 0xc0284684c) (jP 35 (jP 33 (jP 47 (bKB 0x3058c83a786027ff0d3916711e6f00753de382f78306043e1430e322a07) (jP 30 (bKB 0x3261592243dc17364e9cca72c28a622a303a7c82090983406351601017ce5fdf671371101b191181c55e41ab4ebb7306c9d3997c1b9fd1838c060d89828e57d254800d8b030f15602967d8674eac5aba3c5e04fbe2300ff1cb2509d3b3d267239e5bd86c4bc33d3019e19b2f59057456952a4382e7e88318580b139cafba4248a140b1c530128ee7834fe8c1c2c38aa86a2b9cafbd180b24c485818789b21698f4714781cf901864be2f122acb223c860126a6395ca7013d2947d2fc136f29f019e2131e1a022d) (bKB 0x2c641dcd3a756a54a96c387813ff7b050e9fc54c20392823f075df4db98200e0f9f9e4038ea004e72feec8701c5020b86f04a3bd4a950e1a04ffded2240e6fc42b901144e083c200ff02a04ff9ca19229f2839be44024540994046444c083c2c5dce06b71ce76bf8205f00168c1775c845525a43446b52a54b6383e7e7982028723ee118a100a2810ef040e7a6dca952a1b83bcf79f4800d8001042408c281c8fa74886d44e0405e0287af06ae38e08604fcfbb471907212bf246737d9089604f2260fca811f862df92704dfb24d0618006023e30844138bc281c8f93e970e4f04028196a050c93f07edb90a4b48688d6d830e04ffb9c0a0e9fb2360392047e0e2cf4a9524db88292d21a2260f3e72e66000737ec85e48fc0cb5e4a3f))) (bKB 0x2c4e9d87027fe8a832e8013397eeca10644185043e123de4f84fc09fcfe89ea6340a5d84e2e0f120e47a7edc880c113c13e06f043e1dbceb24a07)) (wCR 0x14022))) (jP 41 jGB1 (jP 41 (bKB 0x1e0e0fa069ce300a30edffcd0ef03303d665278281f44801c29e0a70088a1c03a14400ba8c7011c72ff3cc460c9f106327b2203fe03c781ee7821b10a10a233afc4f829e0e80e07) (jP 41 (jP 52 (wOe 0xc804753fca29) (jP 53 (wA 0x85286a) (jP 53 (jP 30 (jP 33 (jP 44 (bKB 0x2060a0786c09ffeb309c1118963a5e8d1e15a6043e1246fb1b6e2a9c0a7785809e3c783830b2b5f3a5c24c50f60a380501c705d1fd081f027fa82a93d4f39ff19ae591312d0021f09247b9b1b555810c011a209674b51001f828c0100a2c208ff31e1f027ff7d2131a058245258e7fe65781078491bb24890f7138054185020020b3a3f48e7903117e0bc383e7ea850c24480a15139cafba2152b210b9e6014f94448011481009c444e3a7fa0261633734e414c4e305cdd42290a004a241239cbfc990062336b27213c3e783f3fa3070b05041509016088622c72bf898c8b998da41742e021f) (bKB 0x5e6559848e6c1b8707cfd50a1848915ce57dc0a7916c81602173e74ed9011e060e879ccfe04250c1b80179bea54a870d027fef68b3872be2885880b57041e1007e383409fbded1670e579ca2162026a7041e1124f1a430bb2a54a900680ff0cb720e4fc8d30390ce083c1c99cf06e7f3e48182e2e0a395f48b091708036579d602839c706813f7bd834e1caf380310a7202209bc2249e348627628c0bee09d3b654a95386813ff886a1670e57c510b101609bc1f0fce0d027ef886a1670e579ca216202609bc2149c71a073c6015cb0b072bca45f40b04dc1f95c8616a54a9c3409ffc4350b3c72fc1885720204de0f87f86013fc023912ad22947d2672fa24904e13a811826e15cbe38d039e300ae583e8e5f0c8be81026e0fcae43b383409fbe21a859c395e7288802609bc1f35e05f7210366ea040828408e72ff15440a2eb0c840e7bc80a448eae22c0ba7728a238058ce03a0a455f39df181f13a15c593214eea419c9e45)) (bKB 0x365e64c246609e7381130281811524158e57d312161b47801602989c052243079f013b09203300050101033b3f2d226b72096771c1f3f0498819c002c102039d9fcd9cf2085cfb17017e6bea588e0162ac0701d0522af9cef8c0572742b8b273ea41a49edb2a0f)) (bKB 0xd93a754a951c1f3f3cc0a014e97e5c200e387781ca3c707cfcf3028053a5f75c201e387781da3e7486a54a9c1f3f3cc1c1ccfba5c4001c3bc0d50e301f379d30381cafe0e4e10044686bc0f89f3a43330a56c6429ac6af2783f3f9f24130d016048522c75be938185bc124fe1b)) (jP 25 (wA7 0xd3502001d3b1fc0c4419) (wI9 0x57a57821000e17058dc0410880c402211139bfe15c82b5d9))))) (bKB 0xd96274e78e0f9f9e60500a74bf3208071c3bc0e51f5af32612300bc17e77d56158421d0d61a00e397f5e8b0cc1561a00857e6b6433b9f30f1f027fe01feb986aeb8a391de52b3d7142f5fb0406385b6f9e0fcfe8c1c2c30345c5c14723ef0a45878b828176602c05d0b8089e27c09f9f015e68d04118087b18024b08239d4fb388f84808609b86f6bc2b8bc09fbc057aa4e2a04590e3afd92660546c10f0a2cf6578707cfd50a1848915ce57dc2a68712d9642173d2243d711c0f9bd5103808300e74be7348992752082c7017cf9f3ca5a1dcc2f489f0fc09fff47a4604638920c9871c9f25c755460541378050a488691fd48bc0c727f1a24f81d5fe6ad00c1c04ff9ca18e14010d107ca0e6f93f1c02eaf84e07fc2d5df03c09fbdd684010c1a395f895808ae0c07fc244bcf07c09fbf598105405ae1072bd1a460256c07fc27adce0f027ef886a10029871caf39560458e07fc24abde52d0bc99bccb31e0fcfe7c5c64005c3030723ef0bc5878f01f66c85073b83c09fbe21a8400ae1caf39560441378406b80a448eae2781f9bea1c81010082280d3a5f3cd1c0473a412d4eda9a43))))))))
  (_zz8 (_zz7 N a7 d7 J E d8 d3) (_zz7 V w j y d9 p d0) (_zz7 r d4 C d5 f L B) (_zz8 c2 e1 d6 a2 c3 h d1 Q) (_zz7 t b3 umO u76 uhG uq1 ucp) (_zz8 ub3 ubn ubd ufx uAHF plusboost62 plusboost63 ub0) (_zz7 ueV ueu uAj9 uv3 ucR uCr1 uCr2) (_zz8 ubp plusintD uce udd uds plusred plusyz bad62))
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r66eb (r:Cell .eb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .eb k l s a d o i b yy P R H T v):
 0<=1*k+1*d+2*(a%2)+3*i-2*b+1*v:=by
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
 have _pol : (o - l) % 2 = 0 := by clear * - r32 r30 na nb nc nd ne nf ng nh ni op we je ex ey; omega
 refine uDkY (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 .clear * - r0;omega
 .clear * - r0;omega
 .clear * - r0;omega
 .clear * - r34;omega
 .clear * - r35;omega
 .clear * - r5;omega
 .clear * - r9;omega
 .clear * - r10 r8;omega
 .clear * - r11;omega
 .clear * - r15 r18;omega
 .clear * - r18 r44 r6 r7;omega
 .clear * - r31;omega
 .clear * - r17;omega
 .clear * - r45;omega
 .clear * - r38;omega
 .clear * - r39;omega
 .clear * - r24;omega
 .clear * - r10 r12 r8 r9;omega
 .clear * - r18 r25 r43;omega
 .clear * - ex;omega
 .clear * - ex;omega
 .clear * - ey;omega
 .clear * - eu;omega
 .clear * - ez;omega
 .clear * - tz;omega
 .clear * - tv;omega
 .clear * - ex ey je op we;omega
 .clear * - pe;omega
 .clear * - na nb nc nd ne nf;omega
 .clear * - ex ey je op we;omega
 .clear * - ex ey je na nb nc nd ne nf ng nh op we;omega
 .clear * - r26;omega
 .clear * - r32 r30 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 .clear * - r32 r30 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 .clear * - r32 r30 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 .clear * - r29 r44 r18 r0;omega
 .clear * - r0;omega
 .clear * - r3 r0;omega
 .clear * - r3 r0;omega
 .clear * - r23 r6;omega
 .clear * - r32 r30 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 .clear * - r33 r0 r3 r5 r11;omega
 .clear * - r33 r0 r3 r5 r11;omega
 .clear * - r32 r30 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 .clear * - r32 r30 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 .clear * - r32 r30 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 .clear * - r32 r30 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 .clear * - r32 r30 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 .clear * -;omega
 .clear * - _pol;omega
 .clear * -;omega
 .clear * -;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - r32;omega
 .clear * - r32;omega
 .clear * - red;omega
 .clear * - ;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end UnitCompanionEb66
section UnitCompanionPb66
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
private def bKC:=tree85 jP (fun i=>[jGsQ,jGFS,jGsR,jGsT,jGU2,jGsU,jGsS,jGsV,jGsW].getD i jGsQ) (fun i=>[(wI2),((fun t=>jD (t%268435456) (t >>> 28))),(wC0),(wUU),(wYn),(wE2),(wMK),(wE1),(wPz),(wBI),(wGm),(wYe),(wHM),(wGO),(wQZ),(wWX)].getD i (wI2)) (wI2) 6 4 4
set_option maxHeartbeats 140000000 in
private theorem uDke {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (a6:0<= i)
 (u:0<= b)
 (w:0<= H)
 (b5:0<= -H+e)
 (h4:0<= a-z)
 (h8:0<= 1-z)
 (b0:0<= m)
 (x:0<= k+2*i-m)
 (V:0<= -2*d+o)
 (c7:0<= 1+2*d-o)
 (h:bZDN a d o i)
 (Q:0<= g)
 (M:0<= -l+2*s-o)
 (h6:0<= -d+o-z+i)
 (b1:bZAK a i R m)
 (q:bZD4 k a R H l o g)
 (N:bZq k a R H xr)
 (B:bZl l a o R g yr)
 (p:bZAC xr yr)
 (j:0<= 1-R-T+v)
 (e4:bZBE k s a d o z i b)
 (L:0<= 1-rA)
 (a9:bZQZ R T v rA)
 (t:bZAi k)
 (a2:bZGp a o R rA)
 (a3:bZH rA)
 (G:bZH i)
 (a0:bZH H)
 (ucp:bZDV e o d g)
 (ucf:bZZ d)
 (uiT:bZBm k)
 (ugo:bZAA a z)
 (plusintD:bZEt d)
 (plusintD2:bZBZ d)
 (plusintz:bZBZ z)
 (ubb:bZQ a z)
 (pluspbc11:0<= o-2*d-1\/0<= a+R-rA\/0<= -a-R+rA-2)
 (pluspbc25:0<= (R+a-rA+o)-4\/0<= 2-(R+a-rA+o))
 (pluspbc78:0<= (R)+1\/0<= -2-(R)):
 0<=3*k+3*a-4*d+6*o-9*z+18*i-6*T+6*v:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (ebX k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA)
   jFg
  (jP 24 (bKC 0x4469224468691019504811dffb4909c0305c535c885605010119e0ff2630f60028d628221ec5c3644328001a033bff34e85f00d8794ba1489047d36216a48effa8821e00c07120d8f8d18548f1f11f4d89b48984ed7ad9c07f80301c583c3e0a853a92cedfd44212017802016241d1f3e0913c2709eab31dbe6250c133b78e5b6a7812e01c671c178f641b9dcfa154802320467c16859e12e76feb040a4cb82d5c535c90d03192f3b7f5c4fa65c0289624201ef26468c288a85484620c114ee7c82685c00402c50403e74881c642820ef7e8920e8165f3595e3448399d9fac6873c0b5749380113090995620813bdd118a39e267a9812e018071c160f32033210b3bff20e860043205d7c29121983024efff0a7c45c119f1a30acc183c3f42a30a02e08cf64792024f809cce609e8a686863b7f048e01fe396d1d44f5300fe01ca71e1a8f480b6e00238029deea7612d409705a39813e1c21c7816fc82cf00b2c143bdf8347b8260186e3c3044ef761923e68017e00c07140e0f1e119089e1e47ccb000bf006038a0707be743359045580a01022489e2fbfa0140b12100f8d0d22320d253c1f4164b80597cc21f2525421fc59d9f31ab40ff0653d0a15298140a0464bcecfe818c0c0387e4488d0d22032a12193b7f612938060b8a6b910ac0a021633b7fe0c69ec0051ac50443d8b86c88650004c7a76fe61d4be01b0e45) (bKC 0x403cba168ec4951a30ae1c2457bc046e9ba3c80471476fbbcb64042c37d8e7d589d93a01fc0418e3c371e7939c4818e000070c088f39304e14d3c48eefa000d1cf1de4c5c980ff093fa269311742d1d48f9c3813a4281df0f62760be40d02e80e81ed1960754f07daa277a5df20d3bc2ae090103131e0f9121dc02cbc913c2709e382167c98ef7a2829f3ca98e27a2701fc0390e3c311f099951a30ae1c2a79be072413405ef11384c2715a7923bbd001a73cef4c62744c07f00c338f0b47a3059d00805c4b9dafd61e063e0c67951a30ad8b854d1023c1ecca7962403f5025c1cbeca4f6f2d800f007c0100620151e8899d0a2cee7b99a7d98be2812e0140716110f44d2614b5c1785008144f1ff73d60028d6241f1e3b))
  (_zz8 (_zz5 a6 u w b5 h4) (_zz5 h8 b0 x V c7) (_zz5 h Q M h6 b1) (_zz5 q N B p j) (_zz5 e4 L a9 t a2) (_zz5 a3 G a0 ucp ucf) (_zz5 uiT ugo plusintD plusintD2 plusintz) (_zz5 ubb pluspbc11 pluspbc25 pluspbc78 bad62))
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r66pb (r:Cell .pb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .pb k l s a d o i b yy P R H T v):
 0<=3*k+3*a-4*d+6*o-9*(a%2)+18*i-6*T+6*v:=by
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
 refine uDke (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R+T)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 .clear * - r0;omega
 .clear * - r3;omega
 .clear * - r34;omega
 .clear * - hh;omega
 .clear * - r5;omega
 .clear * - ;omega
 .clear * - r9;omega
 .clear * - r11;omega
 .clear * - r15 r18;omega
 .clear * - r15 r18;omega
 .clear * - r18 r44 r6 r7;omega
 .clear * - r27;omega
 .clear * - r45;omega
 .clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
 .clear * - r10 r21 r8 r9;omega
 .clear * - r8 tr;omega
 .clear * - ex;omega
 .clear * - ey;omega
 .clear * - tz;omega
 .clear * - ex ey je op we;omega
 .clear * - previous;omega
 .clear * - ;omega
 .clear * - ex ey je op we;omega
 .clear * - r32;omega
 .clear * - eu na;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - r29 r44 r18 r0;omega
 .clear * - r32 r30 na;omega
 .clear * - r32;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - r18 r15 eu na;omega
 .clear * - eu na;omega
 .clear * - ;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end UnitCompanionPb66
end ProofsCompanionPb66
section ProofsCompanionEb68
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
private def bKD:=tree85 jP (fun i=>[jGU3,jGMZ,jGsX,jGFT,jGFU,jGsY,jGU4,jGU5].getD i jGU3) (fun i=>[(wA),(wQE),(wUd),(wMK),(wMP),(wbu),(wCu),(wMO),(wI3),(wRV),(wP1),(wJ),(wWX),(wKq),(wKp),(wUK),(wQJ),((fun t=>jD (t%268435456) (t >>> 28))),(wBl),(wIO),(wGP),(wNp),(wYf),(wKe),(wEO),(wIN),(wSs),(wUJ),(wA7),(wBz)].getD i (wA)) (wA) 6 3 5
set_option maxHeartbeats 14000000 in
private def bKE:=tree85 jP (fun i=>[jGH8,jGU6,jGU7,jGU8,jGsZ,jGsa,jGsb,jGMa,jGU9,jGsc,jGsd,jGse].getD i jGH8) (fun i=>[(wA),(wC),(wQE),(wKp),(wMO),(wKq),(wQJ),(wUK),(wP1),((fun t=>jD (t%268435456) (t >>> 28))),(wRf),(wIc),(wOf),(wKe),(wHK),(wA8),(wNp),(wD7),(wDB),(wSk),(wOG),(wWZ),(wFN),(wRY),(wFc),(wN),(wGT),(wD8),(wI6),(wOr),(wKF),(wI3),(wNW),(wE2),(wV6),(wQH)].getD i (wA)) (wA) 6 4 6
set_option maxHeartbeats 14000000 in
private def bKF:=tree85 jP (fun i=>[jGFV,jGVA,jGsf,jGVB].getD i jGFV) (fun i=>[(wUQ),((fun t=>jD (t%268435456) (t >>> 28))),(wbu),(wJ),(wUd),(wUR),(wD8),(wS5),(wA),(wHS),(wRV),(wYf),(wLe),(wE),(wA5),(wV5),(wSn),(wGa),(wUK),(wJY),(wPz),(wQJ)].getD i (wUQ)) (wUQ) 5 2 5
set_option maxHeartbeats 14000000 in
set_option maxHeartbeats 14000000 in
private def bKG:=tree85 jP (fun i=>[jGsg,jGsh].getD i jGsg) (fun i=>[(wUQ),((fun t=>jD (t%268435456) (t >>> 28))),(wOf),(wRV),(wKe),(wF7),(wSs),(wJ3),(wRj),(wNZ),(wRf),(wBu),(wDB),(wGQ),(wIT),(wLk),(wQJ)].getD i (wUQ)) (wUQ) 6 1 5
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end ProofsCompanionEb68
