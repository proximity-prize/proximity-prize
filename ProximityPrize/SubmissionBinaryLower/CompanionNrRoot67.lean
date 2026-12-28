import ProximityPrize.SubmissionBinaryLower.TreePack85
import ProximityPrize.SubmissionBinaryLower.Arrays85
import ProximityPrize.SubmissionBinaryLower.Props85
import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option Elab.async false
set_option linter.all false
open ProximityPrize.SubmissionBinaryLower.Ar85
open ProximityPrize.SubmissionBinaryLower.ue5
open ProximityPrize.SubmissionBinaryLower.IntSum67.Hdr74
open ProximityPrize.SubmissionBinaryLower.IntSum67.ubO
section ProofsCompanionNrRoot67
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
private def bKA:=tree85 jP (fun i=>[jGASc,jGASd,jGQy,jGfk,jGASe,jGASf,jGfl].getD i jGASc) (fun i=>[(wM1),(wHo),(wEo),(wCF),(wDf),(wAw),(wD1),((fun t=>jD (t%268435456) (t >>> 28))),(wBD),(wAc),(wAU),(wAq),(wJE),(wOg),(wC4),(wAd),(wBa),(wZL),(wW),(wBg),(wCG),(wCZ),(wbz),(wDF),(wJn),(wGs),(wAt),(wJI),(wE),(wIW),(wCs),(wMx),(wEp),(wFP),(wD7),(wDq),(wIR),(wB9),(wEh),(wEO),(wGA),(wBB),(wLM),(wFR),(wEc),(wG1),(wB5),(wDg),(wCO),(wZI),(wBY),(wOi),(wC),(wDB),(wAs),(wG2),(wAQ),(wP3),(wV),(wM),(wX),(wBP),(wEb)].getD i (wM1)) (wM1) 6 3 6
set_option maxHeartbeats 140000000 in
private theorem uDlw {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB rC Pay rem67:ℤ}
 (M:0<= i)
 (U:0<= -i+e)
 (d0:0<= 1-e)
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
 (p:0<= k+3*i+T)
 (L:bZAh T π₀)
 (d6:bZN a i m π₀ e)
 (b8:bZAK a i R m)
 (c1:bZBj b a k i m)
 (c:bZG s R zd T g₁)
 (A:bZAF g a d i e m g₁)
 (r:bZF3 a o yy R g zz)
 (q:0<= 1+yy+v-g)
 (K:bZFx yy v g zz)
 (d7:0<= 1-rA)
 (d2:0<= yy+v-g+rA)
 (e0:0<= 1-rB)
 (c9:0<= yy+v-g+zz+rB)
 (e1:bZAB d)
 (c2:bZH d)
 (n2:bZCA k o R)
 (e9:bZGZ yy g rA)
 (g5:bZEN k o i T)
 (n4:bZFi k a d rB)
 (ubT:0<= 1-i)
 (ubU:0<= 1-b)
 (ubW:bZs b i)
 (ubk:bZR e g₁ o d)
 (ubg:bZb e g₁ o d)
 (ucI:0<= 1+o)
 (plusintO2:bZBZ o)
 (plusmn6795:bZBX g yy rA)
 (uds:bZEu k)
 (pluspolar62:bZM o g m i a R)
 (plusrcap:0<= Pay-R+T+rem67)
 (plusrhi:0<= 2-rem67)
 (plusrr4:0<= Pay-(0)\/0<= (-2)-R+T):
 0<=4*k-1*s+1*a-1*d+3*o-1*z+19*i-7*b+4*yy-2*R+4*H+5*T+2*v+2*Pay:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (ebf k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB rC Pay rem67)
   jFFc
  (jP 40 (bKA 0x8d83d87108d8440639d72ec830781d2e3b1a00c080901f0ae040005f17a737efa77272dae1897e44084c0a529c8094805c5a75ffa483292e0e85e24ab952c544461011be30294a76017169d3fa840e920892e0e85ca42832c3817169cdfc591e88028d505c201ba861e0fc0fa5f24002cb180b04fe2ab9d1fec3102df1dc0f83720603c20281cb5ef549888e047023c60239188d68b3007f3127cd027939bc65b026ea2e8222395804737c4ca8029c4b67f1909012f22a2aaaae46166e27ea8ce6f53c56f6c12017dc9405386ac7a985838d3223a0bc58e6ff0d25d89000d68570957ea181f1c180879b8e3375010f83e0ce0fe105dce6f9bcef90d8098619f8c03e400a7880b7bd53c5c1c0439fd3fa412f3c01ff83f87f2410a73797a36df5e4613e023f879100a71055e699e53ca00f930d0f01d03e264e6fcf4ee2c0429d384281729cd5e5511844080c0582f89739bfe4ee3441c06535c294fc54308169e0fc0fa5f24004381fc5506a0ac4781101fc0206ece97fe26f8c658c07840503f4bd81f09f80fe47e9008738b8f005c2fe081e73a7f571ef8f00fd5803e2140e51f7a23c7e1f013ff1fb2008e01fad1e1b03f9206c4e87f8fc0cedbec63f009e30792005388687a54860f03a5c761331c060482611f001d8fb70371c0381c1c670035c343ff07c0f4bc7706806b8cee13b84de37087e0289d8fe3c06f19dc1e07926703854a08277538c60007fe75ffc0c5c10705cde78fc3e02bfec605b8f90c4629f8f13f910394e873b37dece1e01f8c1e46014e1f99e2d4e4183c0e971d88c180c0480f857020002f8bd39bf5d3b9396d70c4bf2204a3824028d0098683464e1e5705f8b79cdf9b4ef120088098991d70d0aeb044014241d0e465f0d8be25804e05f13f9cdf95a69c480201a5dae1b93cb02241c0d2ca3c28a59104f14675fed8c030005342b84e4733c7012f803f13359a697644d1f3b5b7007e1c73bc046c05f00c32930e07e584605294a750010205c5e75ffa483292e0f8df2183c0e971d0d0180900f84c8000813e282737e5d2dc9cb6b8602f910255c20e0696ba09e2cce8fc92b6380c149570804f530b0719ec4178a6737f870bb12001ad0ae1187d38b1a4e100381c4e737f27440d525c1e0b8600c0a5292749009c4f3aff68c0428a0b83e0f1814a51233c278152803c039daf9a3010ad4170980e53) (jP 35 (jP 23 (bKA 0x84c146cd4aea00820b9daff4866402fe0f49ec0c146cd4b00820b9d6f53f484900bf83d27c8c3c1d0de79d1a060480f899000413e743cbcc14eb602fe1747e44088e1f07a1be543219317b980824170480fced7c9a28114e02fe18c5d62c4bda4f20490c179d0f9ca0de3480e09501360921f284b6d14260b4885c743ec5e1c624040d3415c2483abdbe5cd374a2179d0fcb0de4b503c0b7842ef6aa09612ccd9d1300b03e743e7a6b1c02005606f60a48e159018286cd4974a0273b5ef30228c005fc1e7fa858c3c1d1be7350f122288909130220f8d1d8fe4eb182b1a029e18bdf2910e0c91dd5370885e76bfe6835a0d816f085de1b) (bKA 0x176418783a379e766806081207c57040017ce87bf3ea75b017f0beff2202ca90860a366a740950173b5fa90cc805fc1dfba860b078760da37e761184658215d1e17f160e778d3f29b13fb8c0f03f8c0053c3bf7cab1e13f03f8df8b01fc801befc4fe043abeae7fe4a0101fd183c40029e1bddcbd88a1ac705ce87cb27a4029ac005fc1f93be38346fb9b8e3375010f83e2fe10e7f9bcbb90d8098619f8c03e0ce200a787ab7582e1d8368a7cec330ccbc2dc4b0cc5704c0bf1e0e77cd3614da93e1702fc78029e20f9e55ebc2780f453f0b80bf9580b3a5e4cc57857f15873bc9f29cd5691612fea3f0bc07856014f123be2e1781e8a7c1bc1e1f87e57010e9735c4bf170e77fc533674b617895ee9f0b89c029e22f5ea5ebcb33a0e0b9d0f9c152002d901c0b7841cf785c0e8df72f17197a9025e6c5e17f121cef2f7f0c29585c2ff0be1e05f12014f1078eb2bdde1cb15122428003ce87e9cba840f18053c25dfcaa8261080288bc14c02125892d5e598fe29893e743c96ff0cfca80d002b989e029e206dd2b8b888a61995600a2e24893ce87cce90cf920041e50912c053c34d7b5eee7a9ea01f4c68f0be743cf964b0229e703a200a78593fc028508540274e28380c960603064a4a121281005e743f099238062e814ec178bcb6dc35829104102039d0fa52653ac005fc22cfa8614965258387c1e42336fcf3507c42111989c27e303afea081355881c09634029e1ce5e00f89f81fc6fc9fc8087bc02e2fe10ec7b78739e03f2af7c03e400a786f8fc8e1781e837cbd28021cf61d849e6717c1a1d8f8781fcc8e0f511c0e2400a787b87f89f81fa23e9fc80873c3845d07c5fc21d9fdf3c07f5807c37c4014f00e24940fc7eebc0a2034bda9c830f0746f3cec8c3030240f8ae08002f9d0f5e7d4eb602fe17dfe44089c3e0f437cc8542a62f172980020170280fced7cda48194e02fe19ddec57b93d3c6512179d0f3aa4e6601c0a80bf8456f58b057b9d89416142f3a1f961ccd2180520c05bc24b3ca6bde132e1e3046602627ce87f2be7f940266fc3017f0aebeaf6f0c733c652a42f3a1e750e640015c0702de1355ed5d06419192c362a8960480be743e5e98b1d01a00156053d831a7959b942854212e25c1d8c18280d80f3a1fb44822f7080bf85f4750b29305871f0f42f6de033fa08d0f83898989899389f9a1d8f0ae4033b8299a014e1dabe052309e07c6f27b828c73024085f3b3f1876700f2fe3017f0b67e3c3f07d06fcfce30c809b8bc247891e2579bc43f80f2763e7f03fccb70fa89f078a4029e244df2d75e05101a5e30781d2e380a30b0783c12000d81407ced7eb1a0396c0dec1817d253)) (wE 0xc1ec38846c22)))
  ⟨⟨⟨⟨⟨M,⟨U,d0⟩⟩,⟨a4,⟨a0,j⟩⟩⟩,⟨⟨N,⟨d4,a9⟩⟩,⟨⟨Q,w⟩,⟨e2,b9⟩⟩⟩⟩,⟨⟨⟨b0,⟨b1,b3⟩⟩,⟨a1,⟨n,p⟩⟩⟩,⟨⟨L,⟨d6,b8⟩⟩,⟨⟨c1,c⟩,⟨A,r⟩⟩⟩⟩⟩,⟨⟨⟨⟨q,⟨K,d7⟩⟩,⟨d2,⟨e0,c9⟩⟩⟩,⟨⟨e1,⟨c2,n2⟩⟩,⟨⟨e9,g5⟩,⟨n4,ubT⟩⟩⟩⟩,⟨⟨⟨ubU,⟨ubW,ubk⟩⟩,⟨ubg,⟨ucI,plusintO2⟩⟩⟩,⟨⟨plusmn6795,⟨uds,pluspolar62⟩⟩,⟨⟨plusrcap,plusrhi⟩,⟨plusrr4,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem uD2j (r:Cell .nr o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .nr k l s a d o i b yy P R H T v)
 (Pay:ℤ) (rootLoc:R-T-(R-T)%4<=Pay)
 (common67:bZOs d g g₁ P)
 (strong67:e=1->i=0->a=1->∀ j:ℤ,h=4*j->2*j<m->m≤1):
 0<=4*k-1*s+1*a-1*d+3*o-1*(a%2)+19*i-7*b+4*yy-2*R+4*H+5*T+2*v+2*Pay:=by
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
 refine uDlw (Pay:=Pay) (rem67:=((R-T)%4)) (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (y:=y) (g₁:=g₁) (zd:=zd) (P:=P) (rA:=((-yy+g)%2)) (rB:=((xr)%2)) (rC:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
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
 ·clear * - r13;omega
 ·clear * - r28;omega
 ·clear * - r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r17;omega
 ·clear * - yr0;omega
 ·clear * - r38;omega
 ·clear * - r24;omega
 ·clear * - r23 r6 r7 r9;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r0 r3 r33 r5;omega
 ·clear * - r18 r25;omega
 ·clear * - r18 r19 r42;omega
 ·clear * - ez;omega
 ·clear * - ext₀;omega
 ·clear * - nc;omega
 ·clear * - ;omega
 ·clear * - ext₀;omega
 ·clear * - ;omega
 ·clear * - nc;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - eu ex na nb;omega
 ·clear * - ;omega
 ·clear * - eu ex nb;omega
 ·clear * - ex;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r29 r18 r0;omega
 ·clear * - r29 r18 r0;omega
 ·clear * - r0 r7 r6 r5 r13;omega
 ·clear * - ;omega
 ·clear * - na nb;omega
 ·clear * - r32;omega
 ·clear * - r20 r8;omega
 ·clear * - rootLoc;omega
 ·clear * - rootLoc na;omega
 ·clear * - rootLoc na;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end ProofsCompanionNrRoot67
section ProofsCompanionHaX64
section UnitCompanionPb64
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem uDkF {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (u:0<= b)
 (P:0<= a)
 (r:0<= z)
 (F:0<= k+2*i)
 (V:0<= -2*d+o)
 (h:bZDN a d o i)
 (Q:0<= g)
 (f0:0<= yy)
 (q:bZD4 k a R H l o g)
 (N:bZq k a R H xr)
 (e2:bZh l a o R g yr)
 (a8:bZAs a o R T g uu)
 (h7:0<= a-o-yy+R-g+zz)
 (p:bZAC xr yr)
 (c0:bZ2 yr uu zz)
 (d3:0<= 6*k+3*a-z+20*i-2*b+4*v)
 (L:0<= 1-rA)
 (C:bZH d)
 (a2:bZGp a o R rA)
 (a0:bZH H)
 (ub3:0<= 1-i)
 (pluspbc1:0<= -k-2*i\/0<= k+a+3*i-2*T+2*v+2*o-4*d)
 (pluspbc3:0<= -o+2*d\/0<= k+a+3*i-2*T+2*v+2*o-4*d)
 (pluspbc4:0<= rA-1\/0<= k+a+3*i-2*T+2*v+2*o-4*d)
 (pluspbc6:0<= 1-i-a-2*R\/0<= k+a+3*i-2*T+2*v+2*o-4*d)
 (pluspbc8:0<= a+2*R+i-1\/0<= k+a+3*i-2*T+2*v+2*o-4*d):
 0<=k+a+3*i-2*T+2*v+2*o-4*d:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (ebX k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA)
   jFFd
  (jP 24 (jP 22 (jP 23 (jP 18 (jP 25 (jP 21 (jP 17 (wCM 0x6b83cff048d071) (jP 13 (jP 19 (jP 8 (jD 263300 0x4c1e88) (jP 14 (jD 398225 0x555c06e27e6c863cdc767c41d3d8047) (jD 132234 0x13880309f3f9c288))) (jD 263301 0x287abd4d5d)) (jP 14 (wbC 0x353203739a41279fa4d10d30c06f) (jD 1159 0x1a01f3f30d)))) (wA 0xc3482a)) (wA 0xc34832)) (jD 132485 0x3d9f0200f2)) (wA 0xc3482e)) (wA 0xc3482c)) (wA 0xc34830))
  ⟨⟨⟨⟨u,⟨P,r⟩⟩,⟨F,⟨V,h⟩⟩⟩,⟨⟨Q,⟨f0,q⟩⟩,⟨⟨N,e2⟩,⟨a8,h7⟩⟩⟩⟩,⟨⟨⟨p,⟨c0,d3⟩⟩,⟨⟨L,C⟩,⟨a2,a0⟩⟩⟩,⟨⟨ub3,⟨pluspbc1,pluspbc3⟩⟩,⟨⟨pluspbc4,pluspbc6⟩,⟨pluspbc8,bad62⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r64pb (r:Cell .pb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .pb k l s a d o i b yy P R H T v):
 0<=k+a+3*i-2*T+2*v+2*o-4*d:=by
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
 refine uDkF (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R+T)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r3;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - r11 r9;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r17;omega
 ·clear * - r8 tr;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - tz;omega
 ·clear * - tw;omega
 ·clear * - pa;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - eu na;omega
 ·clear * - ;omega
 ·clear * - r0;omega
 ·clear * - r5 r8 r9 r10 r11 r13 r18 r21 r32 r44 op;omega
 ·clear * - r5 r8 r9 r10 r11 r13 r18 r21 r32 r44 op;omega
 ·clear * - r5 r8 r9 r10 r11 r13 r18 r21 r32 r44 op;omega
 ·clear * - r5 r8 r9 r10 r11 r13 r18 r21 r32 r44 op;omega
 ·by_cases hi:1<=a+2*R+i
  ·exact Or.inl (by omega)
  right
  by_contra! bad
  have jm:2*((m+1)/2)+(a+2*R+i)+2*f<=1:=by
   clear * - r11 r18 op bad
   omega
  have bound:m<=2/\f=0:=by
   clear * - r9 r10 r21 r13 r44 jm
   omega
  have mz:m=0:=by
   clear * - bound r8 r9 r10 r18 r21 jm
   omega
  have lev:a+2*R+i=0:=by
   clear * - mz r10 r21 jm bound hi
   omega
  have odd:(R+T)%2=1:=by
   clear * - r11 r18 lev op bad bound mz
   omega
  clear * - r0 r5 r6 r18 r23 r39 eu na lev odd bound mz
  omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end UnitCompanionPb64
section UnitCompanionHaX64
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
private def bKB:=tree85 jP (fun i=>[jGASg,jGASh].getD i jGASg) (fun i=>[(wFd),(wDp),(wDO),(wD7),(wSd),(wJ0),(wGj),(wCq),(wEu),((fun t=>jD (t%268435456) (t >>> 28))),(wF2),(wIZ),(wRS),(wDi),(wDG),(wCy),(wBP),(wCA),(wGS),(wAV),(wEb),(wFc),(wA),(wJ3),(wEc),(wYU),(wMD),(wIQ),(wOm),(wEN),(wT5),(wG2),(wDg),(wDo),(wGo)].getD i (wFd)) (wFd) 6 1 6
set_option maxHeartbeats 140000000 in
private theorem uDkB {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rD rE rF fee:ℤ}
 (d3:0<= i)
 (x:0<= -i+e)
 (B:0<= H)
 (d8:0<= -H+e)
 (b5:0<= a)
 (d0:0<= z)
 (C:0<= k+2*i-m)
 (g5:0<= -2*d+o)
 (a2:bZDN a d o i)
 (E:0<= g)
 (t:0<= yy)
 (q:0<= -l+2*s-o)
 (L:0<= k+3*i+T)
 (a1:bZBx l i o g m)
 (e5:bZm l i m)
 (W:bZ7 a d o R g i e m)
 (c0:bZq k a R H xr)
 (M:bZj k a R H xr)
 (h:bZh l a o R g yr)
 (F:0<= a-o-yy+R-g+zz)
 (c4:bZF3 a o yy R g zz)
 (d4:bZAR xr yr)
 (J:0<= 2+yy+v-g)
 (g0:bZC1 k l s a d o z i b yy H v)
 (a6:bZC5 k s a d z i b yy v)
 (S:0<= 2-rA)
 (V:0<= yy+v-g+rA)
 (a3:0<= 2-rE)
 (r5:bZD3 xr rE)
 (h7:bZH yy)
 (n:bZHV yy g rA)
 (k7:bZDT d)
 (k1:bZAi rE)
 (l0:bZEG yy g xr rA rE)
 (v0:bZPq R T zz)
 (p0:bZOY yy R T g zz rA)
 (ucr:bZR e g o d)
 (ubn:0<= 1-b)
 (ubd:bZs b i)
 (u8A:bZZ g)
 (plusboost63:bZo b m k i)
 (udP:0<= (-2)-(a-1*z+2*R)\/0<= (a-1*z+2*R)-(0))
 (plush1:0<= v-g+yy+zz-xr+rE)
 (uce:0<= -a\/0<= a-2\/0<= z-1):
 0<=2*k-1*l+1*z+8*i-1*b+4*yy+1*T+2*v:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (ebd k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rD rE rF fee)
   jFFe
  (bKB 0x26507869550a079c469d31e44e7818f8e058db1bd130217cecfa60f87136a6f1a16c1ecd93b629c78416878b853022e3b1ed8be4da4ac28e85517336940f702040e1fa62c767d239de29938d08dfe84a2920d4881068790144cecfb14ee0a913a123dc9aa7b061f3823b9e0cee07bc18879e711a74c7bb818f8e058db1bcd304c085f3b3e983e1c4da9bc685b07a3e04bcb1043b15c4054c0905c9905c21104513b1ed8d645e82a48a1a1c17c6021e81ee04081c3f34862c767f0e778a64e34267fa13c41a91020d0f200c1133b3e853b82a44e848f7cda9ee04081c3f34862c76ff3be138d07dde234a5d818373810ef7c75810f1a0db9cd2aa140f0d9df2e60c0b2e245993b1ec6bf82a046842d72128a48b2624408345c40a26767d8a7705489d0999e4d5b93b83179411dcf067703de0d37cf604bf973060597120c1993b1ec6bf82a046846d7213c4593122041a2e2018226767d0a7705489d0999e336b793cc081038be490c58edfe77c271a1131c8d2d64b7030ae5021def8eb021e341d5fe2542800cb734aa93c2023eee2c3e703a39d6f8a7789cd0715e404bdc9cc58bca07473adf14ef139a0f29cf3c70fa34ead588635754090803b0842c0a86ae09043914151ab8d4753d2cd5c3224b7275343d4f945f9c0dc84ce47cd404bceb78898b8291eab9684e2f82b9066584106d1f94145861d4f0205042c6b95815f0ad2ff07a00ff88218e439261380b723ad4b706c75bc9d195c1e11430c0b87a65a159a20a3e1449121d13c1e0087fe804300c8e8e132846ae0d1d6f492705bc14078383c7da854d0ed0f7837003fd80428dd1f781d8107257c8089170523adfd84b83c789005c1693d14289a221fe03a2c04bf3970b152121f140005e4475bc0987818080b8172bfbc2da1a1ddd14701fce2135888626a62609ea60938f1f1d7e969a37158a39380472a8c4c01bc4237d6ac4243021cf001dca643ac8242e9b0e2542a553a9e58cb1c0602f8f4a2980de1e99c7443021e796e29888aa8ae4b84a0e9ae179d4f151d31c03b254b1634382fb4b246021e3c0945f79b3106557617b8d725be63d98b08b18b1d4f5a8ea68e046017c355144880378a057f808710ef055c80a000f9848bf8e1044390c08d8ecfb4b3100bc200b80c003700e52961189e2598e03baf1e2471c88d9cb0ec3f7416d5f023afccb5a78f1b63501500de1e11e84074810307c6a373b1f851dc3701c1f8cb1670291024409d6fa24fb878343778517e703571013351723093f3b1ea4ae702ae29a138bca2fce26462e20266a4e26127e763d495ce055c5342913bc25023e8e40440a0c941011e06020e809c8947c767c85d1e24ecd0d03e2733eb47800147994128738090cfc050ca0ac5585b1e1f47c2a749a1b85de0915ac0606e380848767f0eb8068360f492c4b380c15c501090ecfe1d700d0740e5b)
  ⟨⟨⟨⟨⟨d3,x⟩,⟨B,⟨d8,b5⟩⟩⟩,⟨⟨d0,⟨C,g5⟩⟩,⟨a2,⟨E,t⟩⟩⟩⟩,⟨⟨⟨q,L⟩,⟨a1,⟨e5,W⟩⟩⟩,⟨⟨c0,⟨M,h⟩⟩,⟨F,⟨c4,d4⟩⟩⟩⟩⟩,⟨⟨⟨⟨J,g0⟩,⟨a6,⟨S,V⟩⟩⟩,⟨⟨a3,⟨r5,h7⟩⟩,⟨n,⟨k7,k1⟩⟩⟩⟩,⟨⟨⟨l0,⟨v0,p0⟩⟩,⟨ucr,⟨ubn,ubd⟩⟩⟩,⟨⟨u8A,⟨plusboost63,udP⟩⟩,⟨plush1,⟨uce,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r64haX (r:Cell .ha o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .ha k l s a d o i b yy P R H T v)
 (det0:umA .ha false (k+4*H) o l a g yy R T v fee):
 0<=2*k-1*l+1*(a%2)+8*i-1*b+4*yy+1*T+2*v:=by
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
 obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,⟨ng,nh,ni,nj,nk⟩,nl⟩:=he
 subst zd
 obtain ⟨x₀,y₀,u₀,z₀,hx,hy,hu,hz,det⟩:=det0
 rw[show x₀=xr by omega,show y₀=yr by omega,show u₀=uu by omega,show z₀=zz by omega] at det
 simp only[ujk,Bool.false_eq_true,if_false,if_true] at det
 obtain ⟨a₀,a₁,a₂,a₃⟩:=det
 refine uDkB (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%4)) (rB:=((xr+uu)%4)) (rD:=((R-T+xr+uu)%4)) (rE:=((xr)%4)) (rF:=((yr)%4)) (fee:=fee) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - hh;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r17;omega
 ·clear * - r45;omega
 ·clear * - r38;omega
 ·clear * - r12 r8;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r18 r19 r41 r43 r8;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ez;omega
 ·clear * - ez;omega
 ·clear * - ty;omega
 ·clear * - ex ey je op we;omega
 ·clear * - pa;omega
 ·clear * - pe;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r32 r30 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear * - r33 r0 r3 r5 r11;omega
 ·clear * - r32 r30 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear * - r32 r30 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear * - ;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end UnitCompanionHaX64
end ProofsCompanionHaX64
section ProofsCompanionNr64
section UnitCompanionFourM66
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
private def bKC:=tree85 jP (fun i=>[jGASi,jGASj,jGASk,jGASl,jGQz,jGASm,jGASn,jGASo,jGASp,jGfm].getD i jGASi) (fun i=>[(wA),(wDp),(wFd),(wCN),(wBA),(wDl),(wJ),(wCd),(wFr),((fun t=>jD (t%268435456) (t >>> 28))),(wCq),(wCF),(wN0),(wAU),(wHN),(wBi),(wDF),(wKA),(wVh),(wVi),(wBz),(wDq),(wB4),(wBD),(wDU),(wEl),(wBW),(wBs),(wDw),(wBl),(wPR),(wC),(wE4),(wDC),(wK5)].getD i (wA)) (wA) 6 4 6
set_option maxHeartbeats 140000000 in
private theorem uDkZ {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA fee:ℤ}
 (w:0<= i)
 (K:0<= i-b)
 (D:0<= -i+e)
 (j:0<= H)
 (c6:0<= 1-i-H)
 (y:0<= a-z)
 (t:0<= 1-z)
 (p9:0<= m)
 (f3:bZAT o g m)
 (C:0<= k+2*i-m)
 (d6:0<= -2*d+o)
 (r:0<= 1+2*d-o)
 (b6:bZDN a d o i)
 (x:0<= g)
 (f:0<= yy)
 (J:0<= -l+2*s-o)
 (p:bZIk s l o)
 (u:0<= k+3*i+T)
 (b7:bZBl R e π₀)
 (b1:bZAh T π₀)
 (S:bZN a i m π₀ e)
 (c1:bZAK a i R m)
 (rowX63:bZ7 a d o R g i e m)
 (E:bZD4 k a R H l o g)
 (I:bZq k a R H xr)
 (a0:bZj k a R H xr)
 (A:bZl l a o R g yr)
 (P:bZh l a o R g yr)
 (c0:bZAs a o R T g uu)
 (N:bZBJ a o R T g uu)
 (k6:0<= a-o-yy+R-g+zz)
 (e4:bZF3 a o yy R g zz)
 (m3:bZAR xr yr)
 (Q:bZAC xr yr)
 (b2:bZGC l o yy R T g)
 (a5:bZC7 k l s a d o z i H)
 (M:bZFu xr)
 (k9:0<= -2*k+R-T\/0<= -4+2*k-R+T)
 (U:bZD3 R T)
 (n4:bZFR k z xr)
 (e7:bZDY k z xr)
 (ucr:bZR e g o d)
 (unX:bZN7 g yy)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ubd:bZs b i)
 (ukV:bZJ6 m k i b)
 (uj6:bZZ d)
 (ul4:bZFl d uu)
 (ufy:bZEJ g zz)
 (ub1:bZO b a k R)
 (uce:bZAd a z)
 (plusred:0<= -g\/0<= -yy):
 0<=1*k-1*s+1*a-2*z+5*i-4*b+1*R+1*H:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (ebY k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA fee)
   jFFf
  (jP 40 (bKC 0x917210f023c011e06acd69221ed10cd41674b99d6bc0e08780709c78644f8488420180e67239a747c50c049e0891f264c9932647a0a060206747fc983240507ec1260751590c8068dd09085043250300d1be58786747f9414781e2f51710608c2987051cffa4a471e280d03ca218442b0b8439ff12a31e501813a088db0343c3c342b811d2ffd30602a2a00f07c6d81c36234381f3a7ffa70d0545401d0b8db034b78560f811d2ffd291c9e80380fc588640180e19) (jP 20 (bKC 0x41126489c05870940060a9dafc31a0c8036573495c28209) (jP 16 (jP 23 jGASi jGASj) (jP 34 jGASk (bKC 0x265c590313322a429d4a93d04cc1130f060ae0c09ce97cd220a26580a1e804ebf9447e269068288801118640c158256c096c11fcebfd2486310101b2830400c1403f8bdabd4a90bb4c408e29e328700b020f0d61d2fb1e0be0620d370a3e47a06328d827831680810f951cd9b40ab0c14c3960cc2f399f80b08178621cf3c804907c1c854868025fff942c407c7bc001b9cdfe19e0c0043ca839607a01431e9523d04cc113570ae0c09ce6fcf21a44045cb0143d00a17f2a31f8e91a08464020471a06015c2ad82008d4e9fe49208e5100375182018a01e3de1221080603e818fb9853c18c63fc663831037051f063e733f9ba7370b0199a1c4bfc13c3c500fdde63ee614f06318ff198e0c40dc147c18f9ccfe6eb6033343897f827878a01db9ea3224c10131f0105e00089d2fe1e08180a681a804cdf9d2ad026880a5993020b600094e97f210306340e40265fbba30422d734e34029b1e98a50c1dc126e737fcdc7a415e1f3714401378410214b7e09b0c2a022b5f0422d734e34029b1e98a50c1dc126e737fcdc7a415e34401378410214b7e09b0c2a020b3e74a85681344052cc98105b0004a74bf908501819607201431ed026880a5993020b600094e97f210a03300e40265fbb8211a7b8b942b2b722e73c080f8b1d1fa13ec85083032d8c8087862b734f717285656e45ce78101f163a3f427d90a1066319010f0bd5f2a133bd40007482080200c30284f677ba003410f004038504c9f504d0acc88844cf40a0c60404274beb8d30b08850d41c402d53e81dae3df8d422a1c7bf8a2ff8049708b9e737f1038fde0bbc3881c54300b75002020e972f050e187501453e76b8f7e3508a871efe28bfe0125c22e79cdfc40e3f782ef1a86016ea004041d2e5e0a1c30ea02625ed4e7e15c0a88231990c2c4004b3a5f985a2bc20e010f0a51f03133a29525591208e1186f1600044e97f12e2c5c97840d402543a2c8904708c378b00022733f72e3e2e4bc206a012a1f108e10ed121324253ab02630c20229cff424ea43c7435706440878687fd14a92ad18059e6872c85cff15c61cdf3cb12e938ae0bae9bc61a021e191dd1174270197d058b882e3de0e03070e6fe395b99381b94ba578707500d8de3f10a86c6c3320c16219274fed482ca978b201299d915c00e1e36060e00024e97f1f0d340d40222f9a5f)))))
  ⟨⟨⟨⟨⟨w,⟨K,D⟩⟩,⟨j,⟨c6,y⟩⟩⟩,⟨⟨t,⟨p9,f3⟩⟩,⟨⟨C,d6⟩,⟨r,b6⟩⟩⟩⟩,⟨⟨⟨x,⟨f,J⟩⟩,⟨⟨p,u⟩,⟨b7,b1⟩⟩⟩,⟨⟨S,⟨c1,rowX63⟩⟩,⟨⟨E,I⟩,⟨a0,A⟩⟩⟩⟩⟩,⟨⟨⟨⟨P,⟨c0,N⟩⟩,⟨k6,⟨e4,m3⟩⟩⟩,⟨⟨Q,⟨b2,a5⟩⟩,⟨⟨M,k9⟩,⟨U,n4⟩⟩⟩⟩,⟨⟨⟨e7,⟨ucr,unX⟩⟩,⟨⟨ub3,ubn⟩,⟨ubd,ukV⟩⟩⟩,⟨⟨uj6,⟨ul4,ufy⟩⟩,⟨⟨ub1,uce⟩,⟨plusred,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem uDBX (r:Cell .four o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .four k l s a d o i b yy P R H T v)
 (det0:umA .four true (k+4*H) o l a g yy R T v fee):
 0<=1*k-1*s+1*a-2*(a%2)+5*i-4*b+1*R+1*H:=by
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
 obtain ⟨a₀,a₁,⟨a₂,a₃,a₄,a₅,a₆⟩⟩:=det
 refine uDkZ (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%8)) (fee:=fee) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r3;omega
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
 ·clear * - r47;omega
 ·clear * - r38;omega
 ·clear * - r39;omega
 ·clear * - r24;omega
 ·clear * - r18 r23 r44 r6 r7 r9;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r18 r19 r41 r43 r8;omega
 ·clear * - r8 tr;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - ez;omega
 ·clear * - ty;omega
 ·clear * - tz;omega
 ·clear * - la;omega
 ·clear * - pa;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ex ey je op r32 we;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ex ey je op we;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r33 r3 r0 r11;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 ·clear * - r40;omega
 ·clear * - ;omega
 ·clear * - red;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end UnitCompanionFourM66
section UnitCompanionNr64
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
private def bKD:=tree85 jP (fun i=>[jGfn,jGfo,jGEd,jGASq,jGGk,jGASr,jGfp,jGfq,jGfr,jGfs,jGASs,jGASt,jGASu,jGASv,jGASw,jGASx,jGGl,jGASy,jGAS0,jGft,jGASz,jGAS1,jGDO,jGfu,jGAS2,jGAS3,jGAS4,jGAS5,jGAS6,jGAS7,jGAS8,jGAS9,jGQ0,jGATA,jGATB,jGKQ,jGfv,jGBk,jGfT,jGQ1,jGQ2,jGATC,jGATD,jGATE,jGATF,jGATG,jGEe,jGQ3,jGATH,jGATI,jGATJ,jGKR,jGATK,jGATL,jGfw,jGATM,jGQ4,jGfx,jGGm,jGATN,jGATO,jGATP,jGATQ,jGATR,jGATS,jGATT,jGATU,jGATV,jGATW,jGATX,jGATY,jGQ5,jGfy,jGATZ,jGfz,jGATa,jGATb,jGATc].getD i jGfn) (fun i=>[(wA6),(wHJ),(wAG),(wAf),(wA4),(wHD),(wDh),(wAC),(wC8),(wAN),(wK),(wU),(wAe),(wAA),(wEL),(wBv),(wBU),(wA3),(wAi),(wEG),(wDM),(wT),(wD5),(wTO),(wV),(wCc),(wAR),(wBV),(wBr),(wFU),(wS),(wQz),(wAQ),(wCf),(wMG),(way),(wAM),(wM),(wLj),(wFk),(wBp),(wDJ),(wFa),(wDW),(wBt),(wDP),(wAO),(wHc),(wJD),(wET),(wDs),(wDK),(wGf),(wC7),(wAr),(wPD),(wAL),(wBR),(wAt),(wLR),(wCW),(wX),(wBI),(wNb),(wBJ),(wTU),(wDL),(wAl),(wBN),(wAV),(wBD),(wTT),(wAq),(wAj),(wAE),(wVb),(wBH),(wXG),(wW4),(wNR),((fun t=>jD (t%268435456) (t >>> 28))),(wVW),(wEl),(wC),(wDw),(wQ7),(wAy),(wAW),(wBB),(wN6),(wY0),(wAJ),(wAk),(wBY),(wBl),(wT4),(wKB),(wZK),(wGd),(wBf),(wBe),(wN),(wDC),(wDe),(wBg),(wFZ),(wHH),(wB1),(wCj),(wAS),(wFT),(wA2),(wAP),(wDZ),(wOw),(wBi),(wEc),(wCr),(wAa),(wCA),(wGr),(wAI),(wG7),(wJr),(wEX),(wBm),(wPx),(wSM),(wKD),(wAX),(wEK),(wGH),(wKX),(wJN),(wEv),(wZ),(wAY),(wKP),(wG6),(wAD),(wA0),(wCC),(wAp),(wAn),(wCK),(wB3),(wIo),(wAB),(wA8),(wAc),(wAm),(wA),(wE),(wAd),(wCO),(wCT),(wAw),(wCo),(wQ5),(wAF),(wHs),(wCH),(wAT),(wD4),(wJG),(wC2),(wGM),(wHu),(wFW),(wIH),(wFn),(wBE),(wCa),(wCt),(wDT),(wA1),(wIn),(wZM),(wFv),(wNO),(wDr),(wBL),(wEz),(wF4),(wGJ),(wQw),(wGz),(wZL),(wEY),(wAU),(wIM),(wFF),(wJd),(wGt),(wJA),(wMe),(wB7)].getD i (wA6)) (wA6) 7 7 8
set_option maxHeartbeats 200000000 in
private theorem uDkE {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (M:0<= i)
 (U:0<= -i+e)
 (d0:0<= 1-e)
 (W:0<= 1-i-H)
 (d9:0<= -H+e)
 (a0:0<= a)
 (j:0<= a-z)
 (N:0<= 1-z)
 (d4:0<= m)
 (a9:bZAT o g m)
 (Q:0<= k+2*i-m)
 (w:0<= -2*d+o)
 (e2:0<= 1+2*d-o)
 (f3:0<= y)
 (b9:0<= 1-y)
 (b0:0<= g₁)
 (b1:bZBk a o i y)
 (b3:0<= g)
 (a1:0<= zd)
 (n:0<= yy)
 (x:0<= -d+P)
 (rowX63:0<= d+P)
 (c5:bZAa i R g P a o m y)
 (p:0<= k+3*i+T)
 (s3:bZBl R e π₀)
 (L:bZAh T π₀)
 (d6:bZN a i m π₀ e)
 (a3:bZm l i m)
 (b8:bZAK a i R m)
 (I:bZd b m k i)
 (a5:bZu b a k R)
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
 (h1:0<= rB)
 (e0:0<= 1-rB)
 (h3:bZFB k o R)
 (c2:bZH d)
 (e9:bZGZ yy g rA)
 (r9:bZk d g₁ P)
 (q4:bZr k o yy R g rA)
 (r7:bZY k o T g₁)
 (j6:bZDX k a g₁ rB)
 (old62:bZAS k l s a d o z i b P R v yy)
 (score61:bZt k l s a d o z i b P R v yy)
 (score62:bZX k l s a d o z i b yy P R T v)
 (ubc:bZC a e i m k z)
 (ud6:bZBY o d)
 (ubT:0<= 1-i)
 (ubU:0<= 1-b)
 (ubW:bZs b i)
 (ub5:bZA1 k i m)
 (ubk:bZR e g₁ o d)
 (ubg:bZb e g₁ o d)
 (ucO:bZS yr)
 (ucI:0<= 1+o)
 (ucd:bZZ d)
 (ucA:bZn s)
 (uei:bZBm k)
 (udU:bZAO R g₁)
 (plusintD:bZEt d)
 (ubb:bZQ a z)
 (pluspolar62:0<= 2*o+4*g-3*m\/0<= o+2*g-m-i-a-2*R/\0<= -o-2*g+m+i+a+2*R):
 0<=17*k-3*l-19*s+4*a+7*d+1*o-4*z+60*i-8*b+8*yy+1*P-1*R+4*v:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (ebd k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB rC)
   jFFg
  (jP 52 (jP 56 (jP 26 (bKD 0x42943e3e8079b30c2526c0f0428901d939b1041368e2010c4f1c1fb5ce4d1bd2782e326da0fc27c729346023e1dab8901de109ccc784c738e42a8cac78e3bf42dd4d3f2f6636bfb789bb31de7710677a98f4ab2e95180d78ba11c4e023e1158409c210ec4061584e2430f50b980912c2e21b5fb227a66276034ea62956a98406bc4d07e7a225f8228a073a7a11083c1919494dafcfc4826275fa94207fe1a037801e8e6006a313e3eba20ca12f981002824c30620fc847e42856348087008dc5806dff2d7196b60069884da118178b452a5007c7cb444a434d82a39852188361ed8b412901046078e27d4ce42eb1ec15324b41e02712885aa38f8f9301cfc1027a1dc27671814795dc7f5c8ec3e4045127979c6e3f0cd3e760109813d4ee745e31fd23c06bc5403e1d0886638f8f84e039fee09f08c189c226af72938ec4c84c26560b22862c78dc7919b549dec44409f5139cb3c5efd3dc06bc5702e1508834f8fa5208803811f286a96e035e111e7b3e059e710c262a165eeb67c3573c9af95d380498dd791ff8d6484b6335eab3e985de8c5406bc6401fc7011f23ab0a02f843e79f813e70e8886734f72af8500604f0b3cde31b5f5fa2d48610cbea9fa5dbe8433035e2c807048140235) (jP 33 (bKD 0x1414a00f8f9005808f8aad361509a082dc8416312988c061f0a5381f65d5d6073781c14d0806bc4116e5512885aa38f8f9005e023e3a9f4de15d43061e778dee4b88b11e4981d0dc786e3c43aef3de03c15741806bc4715e6039f503d170ac204102de771cfacc4f08c400349bfff9d42181eab80266f0b825d08035e248a70e844331c7c7d2859302808f8534d0a510c2746c3cc4846d3d87b28e2276e9f873423602de1b89f380e7cc1f417c6eaa85f62bd12faccdf2540f1b3fc855e47b63fba44fd0fa8beecf1d5a5469016f13c4b975c8b054a00618681b24c27100041b5fab4f94940e558ea0cb20072b07223c121508834f8fa52089b30493a3a2290701dff49785841161672324b9797c0203138346cffd5ccf51780993c65c4fcac06bc4310e09028054a00f8f902c047c2a9a761284e820662083638956218061f868381f3ae976c0f37c07029a1006bc450fe551288638f8fa52094c047c2d46bf02f447851ce4c21c998b863c7be78470188cc7266dbfbc4aa7574e82f9c6be65ea8f4b99d072606bc5d0ef30802ff13e57f24bf86f94d8168e12e00700bfb1f888f40bf4d9ff395ec87e717f399f073029f91b342706f288d4077f5d066634212a2ac0aac254646a033338032d72588094356323b367e40b486206bf7aea33305533b58c01a5580d78c419c121d08864f8fa52089b30493a3a22905b87e88e5fe4a3e023d53038b89712cf11fe527c93008e9b3fe6a3617e523e7fc1ebc27f8a6684a0bf901df9a332332126e1355642adc8c92619672e70191d91b4feeaf493829aa26eea1c5ed899f2b2035e29057048140259) (jP 74 (jP 31 jGASs (jP 31 jGASt (wTO 0x137884919cace20e15845484a90ab6201500cf10666dff91c433b08210dc99a))) (jP 31 (jP 64 jGASu jGASv) (jP 31 (jP 64 jGASw jGASx) (jP 50 (jP 41 (jP 65 (jP 40 (bKD 0x6e408098f69fe03fcf25e42fc2f530181c8f05e61cbf80f19426d3c8fb5861311e11d05fc36097d1801af1347b9d1d1e50275983ec643431b4d2f0f0f0653088e023e2171d26424807ccc424450d0ac8612c590ff1081baf47e8de408f9d7378ea3207e884a84440d78a815f808f828cc1d24610a80a791088c774cc72679373e9e46a5e3473c1ba88e5d52006bc4420e3fa23cbfe4a3f011f520066389785bc47be527e4400781367f562bbf29ff41d717f291fa7af910342806f809817e88f949c7a17833c20f842e290bc87e00dfc73c369f30bae03a72718004413458be029f9279a1387f9d1d1e4b2759838c84643431b4d2f0f0f06530be023e1adf4a6224c887e21629c2ebc4e19c4b034d36fec989febf8e6377d4981343ae9f00d78983dc6039e7b058c63186e05ab041931eef36ecd9f946491f88e25f1a8cfc35aae94ba6006bc4718ffa21d07e211f047293026bc45c07e32672cf11301554d9fd98764159e5fe475348fa5d7913342606f3808f82dd28c219bc8848c5297964b836ff87f4489d48e7a81ff0d077cc33201d1d32a6f3c31c96e724ade0ad9468b21cc4a18f5b149966d3f5b5188139c1461056f3f2c03a8121f0cbcc468bd0ae39cb245d8c48c435c1a94f835f8910230ce3411e45c6d3e47d0e0a305e20d73ce01e0556147c4fb4258df2e8bd11d522c0b82510a828d8871d4729e0060d602636bfb4ad0d8dc1a90458151a9054f22ad09437ce8e8b5e93f334a28610483488cc08cd2c145c01a37eae42d5c0da7c9013fa00d02821208466e93c7b28efb258206bc5a1ae59868694b023e56a8052c8e43bfc3bf54761b7ec93f048e395fdd93041e42846d3e7141877401146441dfeecc872371247ca3b01af19067906023e0e05b4a8965c85be16ea810cc59cb9ac485e0d31b9f81444fd14009881682df7810d17892f94080d78b005db011f1a8e478de12f85d540d9c8e467bdcab7369eb43b6860e91282fb97c67e3f15006bc4818e45) (bKD 0x4020464c1d1d21502b022fbc88f08d4b073e4582f3ba4bc010d066d3fb2d2556e86847b8c0601c715f92c035e240af3a3a6d3f01fee472178584106286071a7bb020461f1b4f72e9516dd45e02680cb8c291881af11cb3a07c08bfe85f8bc4b008f10c0e8f0fcd7f00fc30ecaf1986d3cea47d3d40b72fc2ec580e12f93fd44035c522be7474546d37c635ac6f4e5e065c25ca36c210e2cbc89c7451c77384b01baf79fadf8b1bc2e8a32f02e66aec35df1af796d8035e3115740cc2e039eec17d28f8470854300e4e45db7c45c0386d7e396f957f73a3be13e847c059b3809838f15fc9800d78ac53ec073dd05e9478461510e06de45b6f129c021b5f44b7969ee70ef09e8478526cc04838e2bf27006bc5028f311f12ca7574441ec42c21c532645c029e3ec6d3e92d400181ce754a3a329c07dc9db42213f47011f16a36751c08c34913482d12c85c09c2a5c668da7e752905d37d850a88e0296eabc0fba4d01af1482bb3374c201f4e2380eff93c85f01788a302ef27078d3e43751f8b880091367feb3fc68bd45f0331865e98035e2593798402203bf192321ae1aa9f0d7e4882319c7047a2e369e47da3f070a30bc835de701e0aad1f01af12c97975e1e1e0ab011f03afde9317862c21a4284359724193a635598d636fec5508007bf3ff90662f78296931780d4c46b19dba28406bc6124e78117bf25f02f0e541c941e07e3a1e7ac727c2f8997846d36be9d7fc737d101a1878be032ec55c52fa1c9035e2c8d74d288a25bee9a6e091a6433c49efd14d884699bffbde60fbc3aa7c87904fb8090f80124a027211a7a1448fda4137b3814e07c873024a6d00d783845cab8d02e146fbf0df0226a01621e2b)) jGft) jGATB) (jP 65 (jP 55 (jP 32 (bKD 0x130cc5d6a801378849672b388385639a840540251c1b4f9eaecce676203d80dc99a0e0cbb60f70af00ff3b83a058719fe95843f914056a6cfe97acff38ae1f80f053f8bc06fc12f934d09263dee35e1fc3fce5c168161d6f484b0bf169f367f4642c9a4ff39ae17c03d3680a4c12f91a68490be3d21fa51f4706016bafc13087e4801e26cfe6f991c5ea3fc11f24341b987925253f16e56f24a7c229ea680b8b85b8253ebde27a0547cd9fc5825fe04af8371719053e715f02f024bc8d1a154bf987c4dc06f24dfd46fe0df2bb018c77ef89840c479b3fd5821e016fc37c5db20dfce6be0ef0347c9d8d0a65dc47894a5ae8807a214484c6338d62dc060cd9fc5d12be7b105ad8a02ee03ec9d68412de0f) (jP 64 (bKD 0xd930cd20a48d6a8878787884841f822fffe2efca8d83a3b1ffccc4092376d1f9f902ff0cd6c33ff1dd84b3033f065b71cb018f032fe48db41594797c117fbf8b8f9514838358f7f1e61b4f526d1f97c4220391fc3223865ff1efe25bc0cbe0f368f5e05ae05c7e48a5a00c4b0a8caa1de08bffe2ef2a303c5c7fc7abe9b3eda3f3c817e1a2219fe3fe27b067834fe323c18c0cbe48cd04d4fe5822ff78b8caac0e1e3de3e90e8d06c16bd6cdf96411e3afc7439a5837519005a03c725668252774ab81cf9a76fad7015f956f9dd776cefa4873d4db378e8295ef3fe746df428e37c097d10a5f3281a789e9bd4258dc9501ef2215782aca660670c6f2290195280cf10d06d3fd05f9900c0a35861cd255e731068bc8cc1c02c2aa173701cf51356f929e053a9d6163b36fb1be097f3f38da7b31defcf4402a82fee2e2f34f41f4109e8eb1c33816f16533b70f3601e985063880c8807907802d31955cdc7ce7a73e38f341a421e05b3c04cb8898c12c48ed09c97d491ad4f0f0f0be039e72017fc91804510c14f0c00ccbffa6e371e323b2ff98bfcc701fc0bf02f84f9f246727182801c7e89e035e2e0771180efa990ec9ae06b54d05179f1ad0085815f09b3fdd5a3f3486a520230d0a75ce34050055749a01af14d2ba54b01cf6e05e98e046a761763beb5e68bcd9fd355105f1e019b09700b0ed00944739a01f038e8ec06bc5149ef5245227b1380ca40ee36650d02c6cff425d1c826f1e83b913417a47b012f8a6b9aac811c22a25eab594171b9fb8a09c5c559d15c81b112ac23bb6f023e044d09781af1391fbc3c3c1244a94d0ff1e41200723f84a80d28020c71343f81ff8588dc5012f2a969b816a8053ceebe028569367f75dc4b07ca51753738808053a4006bc4145e9d11c073d7208fa75e06baa921ef8a42047fb8f9ab1cd9ffdd5fa023f92cc0a2e65c0a3c0d95ebce010284155e94901af17d13a9234b24a40e939fe21f83cae069c7e59792017f367fb0bc0b1cfdae41f9cbc3be4e683b43e53f137283ca29f05394cc0c1384dc41f047c66f10e06d7ea609cf811bc1ae7838bc6414f9e7c192f233342aa177a22023e101d30cc0e9f81ea1d7214de6375e7135b878a0da219028a470851f3aa301b6039d07581af14107bc3c3c16e023e2eb9f497f85fa92834ae47e00f19afea500c86cfd8d41e027f28f067940c32ea2ff7cf0cefa2500d78b005d3011f12ca4093a072a216f2201a39575b680d9fa85d43c5107ca267506064a4406bc4440e56f17203ffac092d90c863c06a33f31486cdffe32c652e0aab21756480500983212d8c3ac249ff12e047cb59e92fc2f54018bc8f03e39fde40045406cfdf50e07c46d84451d85fc000a3d2001af1347bb53d43432657c047c5a8c96f90d786b54d0d0b3be67a466086373f3427cd31c8bfb8c0160a359af79a1b0e93406bc520aeec1d5fc5c881ae634089f778787844047c2bba4be1752034f73fea0061b3f5acbe4306c8009c1708105f7d866e8801af110f7d0e26502e217f05f2a50306c65c358e7fc3081b3fbd2d78445c0c8924417f3b10060149c92833eb09e79d2a2f14aca2e016ac18e7b67c646cff1c5c02c684965d0014c9b4191df48a923661e1e1e094924d41987334002438bae2048418dd7c6493c7d0d40a5425806045c0ffc3d3af2109091dc55048fc02e111f93bc0772a64175f799381806e7eee0b5d9d55c26be3ec0ca818f33bc79001c40a4f24cb42c9cff01cf33c7f1fe42fc2f570155c8f425e7f90e0d3e6cfef193eb5f89fef985f617ee8f846097d3801af148e39a5961e30f7608da206090e1400aca6f7ebe11f1b797504c080de41bd0726fc77c047c96c2f8cbe425784ad5310aa3c4c6d33d8088aa71b3f95856a1221d7e3268a8bd84af732019a0803a4c406bc5e36e23a886c04892a701669a441257a4dee7be8a851bffbf8c1670e41232980a3096697ec00a01067212bf4299af77c047c96a245897c65f212bc256a988551e463263cef731bbcd9fcad50002fc7a91c8822f612bde460668200e93101af18493bd2cdccc8259f00ec22cf9095e09595450688ef26b804e373f4a82e7742c00437899de46603670ca2412bce54b02bc0ce3928ad0ca69d0b811f52ace17e37e42b7015baee17e727243037127662367f594941fc424e8cc27d856ee2e608012869dc06bc5a33e5f) (bKD 0x120a48d9884843a3a429ba23807bc783f12978af11f1761b8fba67e5504aa980280ef862317cd074a9dd2725c5f10fc1e55038e3f30bc86a6d3e5e970554e671f9dc0b037c27e2a683e04f3693fe50eb3c9dc0ed5f084c13ced3ce79520da7e31bb2fb71e72e50d7aa3b9d2786702f74f8035e28057c028808840254f9ed3ff972fe42fc2f564161c8f07e75c7f9141b5f9c779ddf72ca7a0bf727c0304be9900d78943dfba24caf3743a0e310990d7c89c05f62a6373f48a7dce779a52df060e0ca0347263684452e0f))) (bKD 0x290da7fc20f4178d9d888e4602f6f0b0ac065cf38fe00272f09a0be65c0ff876bbe410260e8e866f8867b89e039484ae6588e4124d9fed4137c85037871890e8335ce41787878922c3c08bdf92f817a87069737e50e01e6be34c0ec367f3c5fd8fc80db7ce9c32f8ff10e183016f12d6f88117dc4b014a10698dc601b0370306cff41698e958e600012c3e10862b07623daa223117fc5c6651f1e49281039e096d9bf034170659e8d14c0650cfe8345aef4cc3045ffc5c9100f2e3f9971286095b66fc4313924e69582e34c1fa5c032e19ff4202cf2e68ae2580a3b10e3338440409c5cb36df3b8300621106dd364a587dd0e50fb022ff9ca1a18fc8c0082f0044b3367f1161d0b652909ab2e13fe86ab1d4259dc5b88a17cdb11f14f603d88e1244781d736dfdfb1e196c08b0c2eb170ec6f2c2004f7af01ff9617e8040bae3fcd4c33b4150d9fdf089f5fe06621e0a6a3e045e1dc209a1055f93c89e967d241c05fed4089e0b48f06d3e997494867160eb6726075bb07261ca44f6270195016c6cb5414574d9fe9ea901bc8406e1e14683048ebd114bbc115138114e91f67d458409766dfe8bd6a3cf7820a1980000aac3d8429f42193f2b01cfb6815e9838106a5810568098d5e434064a66cfd0638d2fba35b018625784aa883a0c203438d7c4b001af168dbded2ffe572df908fc23d4c8135722f05f999cb7e4bc050c9b3f77197807f9582dc8de823f82b038fa3200d78ae05e60e8e99be219ee718382b9220d8b8041367fb50565e0de1c62c682f56e4174b92be51f7707032e31f39785845e4c0769b3fafccbc0d6bf06f84fc59a0f0cb8b034470ca2f7f10478435e244f8089e533102696103f8035e625388cc4058369b3fc41861b67def815fa25289113e417bf815fbc8cc4d0dcabd4a2b)) (wBl 0x17f13ca23e7180b82d02d384f17bf43e234016a6d7edfa1af4462ee953e469a)))))))) (jP 74 (bKD 0x8686221991509402997c71f1f211d1d1a09bc427b38838561607028c402a377f960a3f816e1662cd05ec9dbba02301de704e4043f83e0c78cbc1e290db7dfcdde08ffde1df11fe83963eddcae2301c87508070f9cda0e830e5f1bbfb79b3d46c7784d7a19ac734d233dce30401671b85a0e828e210ac3c1b7fcb828fe82de1f081a0d58f9228824b8a821f04821904b278312054ecc8a05140b1c162b11140828e17f79dd155379c3ef0a24d0a0c5c13b806630a521300427849c24e15108c8e1bbfcb88ce4a89e07fe19b0f089b8814a6146c26c2e426424c3006cdd7f388dc9034f856c1c42e186dbf8087c0e5fe15) (jP 50 (jP 41 (bKD 0xf8fa39419a08b4f81670f60321cb22456f4044c707c8c31f01f009289607fc3273e69013074749b53f024c41c67a7b81dabe10988787989b92797e0da7b3013f8239e05e0528ee9bdc77f2f8035e27b872c89b905c41c67a7b81da86077f22621e1e626e49e518369ecc04fe08e7817814a3ba6f714fc8600d78a0e1ce8e86dfb6e17a6e058468c1064d88e478de1c0da795703ac6f03c0545c0744b8d196006bc4514e593b8cc2f8fd25f0b84e84068e4721bc9e4f8fe140da7ac04fee3f83e05a0be0f44bc4fe4801af1304bcc13720b8838cf4f703b50c0efe44c43c3cc4dc93ca306d3d9ad3f78239e05e0528ee9bdd0600d789ae1ddc6617c7e92f85c274203472390de4f27c7f0a06d3d6b3fbdc7f07c0b417c1e897a2006bc4912e8dbde3005bba6e40b81234609078572193a8c1c9e471e25026fbe898ee0ff01ca2e408e893a982035e2901fba56a5db0ae6eff704bc0b92e301ff079cbb6371a4c1eb4f7f4bbc7dd25de17210140f866fc8f44f614517b93dc40e2171b4f7f013fbb02c0bdc2c082ef0034499a0f80d78bc19ce8e9b6c318100b4350a70813c302154c4dd1352352cc0581b3f20027e6804c49d50d3198c0253006bc4e70e9ed9f184ad3d24c30590eb2085683a240f89c4ca7cac6121580a2cddfb13c07f89d493d44c301adc43ac615e442b035e3007736d9130d3040826c336092f04b28a02eac45424e2611368a50025a6cfe6d38803e0a9944bd307c269c451a159c7dedec62a550de114fd81d53e15ed7b0a365a87f16a63dce3f9409857abb4d568f80d788a4bcd2095ad53074745b6f804325857a63811aa51c38718919158019250da79f013f4a21605e13288e971c617294035e273872c8ae25e12c6e923845430c2d4613194495004831b4f7809fc84505c2c411e5c625f2180d789031ce8eb1d6c5e31740a3a31b09ce40bc851f851ea2f0d42f1b29e454fa63652f0cda7aa6027ec6800c11ce1231051fccaae338b9178606bc696fe59787878bb30b8b1b1b0970aa01b66c68caa889b4f6a04e3a100202a2f32c4f9001af0f5bb8e037ff95f1be1bc0baa80f675792e49fa2b4daf96a0c8ff37c058471168bd32f1fc5400d7894dbd2a301bfb0a8e47212f0b53861dddcac9e451b5f5541346a230284905f32e27e4e035e218879847f8f49174cb592708e102824189e463dd6faaf1070921b4f96a4e84a22be58d049c01a1f7a1201af1442bc3431cec0fd4f01ca2065c4e227a3c421b4f9907edf08c8f263c84d066c7e7f45f808121c13a2f35e427e027ea60c773bcc4bd2f06e4986d3f343bfa5ca5a09fcc7f49806bc4e6ce9a5b210e338370ee7f4c551cc642b96be6f7f5f08082180809ac4f4b7e07fe1f35f868654a2dda29814b8456968c822882028602966603178298ba88a309b1a28a470ff2f9b919048c4a5f3245ed0a6d5d968c636842719c33025550a5d661b1a15c9a5499b6f33b24edc43226975a5406bc423de6904ad3a3a666a2f033d18791ce15780161579c5a0ee106603470198d662ee0db7f5d173055c3454b7387fd8b71a149a796661b9672c5e3f21785a8835e464672f2f9086d3ed56850b8c8e0be65c4fc8806bc3f20e5ce2d46f2c7f18fe437c037aa80e4e138b77a09f2506d3fb051f9fc3d906fa6ef09fe2a342498f868654dfed2e015c89d9a6c2be745045342e8ea2f70a1f8853405070bf9eec2e0af063a59ee414dd0940bdf134b0e31d93b70889e0208444f7290152837a33d9ac8675112ecae0b36df47399c16a6d83130e149752c8a5685a1ce5442b40464040744a0ba1742457cdafc854d01140a7e16347801a780ff449109e1042c43c80ca09a615c510c78e17a768741f3281ff0e19fbbe892213c208588790194134c2b8a218f1266ffcfb43a0f9940ff86ccff8a244b2e0871e7809cc7a2cf126835c86b90b316bb36bf86a97047113c9edc0ffc4266e59) (bKD 0xf8f912682cd47bef0431a70532ec127036e54c1d586106b11660599cbfde0c244e4edc9634213b78034f7e41618bc3002c12970690b20c5c703e9af0720b4ca4da0c5d7bb905862f0c00b04a5c1a42c831701337ff3d783905a6526d062ebcdc8294614043f341e8f462ece5fa151a7607fc2674e09)) (jP 53 (jP 41 (jP 31 jGATF (jP 31 (bKD 0x8e348264c03166182603bfe92f0b3e0d005e46197190c87c3c2f2c810cd9faa8e40fefd45f32e88035e2110780825017e2eab8060954d2132c4e153c0e32945e1d5c2cb36df6fa25a0f9b4668701568a79197a121efc41789568141e4b30304854ce944c37e1666dbedcaac50419db88a01f453233d07cf5db441801d4220f90308d1031a277022f0310588c3c3c3cdc7e78b04267417bd8880c3a3b80ffc4c79ead4701ff7084eb01501088192ed898261bc808352e46dbe68e017eeea5a76d38035e22207829696180838e099b63882821804fec31118b6a3900c43340d3cab1b5ed8524abbb06e02df1009fb59d80d7145e3c4281c087fe3f86e0b86895385c2714bc42108d325f129cdc797c0beb712d40ffad45c053897a29c0d789e25ce041ff27c3705c344a9c2e138a5e210846992f894e6e3cbe05f54192d40ffad45c0944bd14e06bc4f12e3807fc40f63ec2df830c6fd2590c6c0af12bdb61bbf701889912b6659e8086fe65903fe23bbf5eae56a1d) (jP 26 (bKD 0x4143432f70e89bc40a08065c2c5a73c010e17cdc256087f4e40d05d01c4bdda3f81b704bd97278257a2db831d012e00f2fde24bcb2e0db7d2bf9a8c784e57b24f07874a8c790497e8577fe3b0d12132573c192f04c3d106f05000007601f87ceef9e7a4714cc1cdb7c92fcc64321a3f20b9c24cf024bd4a24f223bb4313f73a3a6936cc4552b9c135044c3132c1c12e14200129e040188dcde7f2c82e75c681cea5c3857cc45c3a139f788c693138183c1721b92c8825dc06088ee2252426a53037ffa4abb2addf0bbf11a9d088a5c7d012fc2a22f18213633613e01ea3858a40b2f0a436fb00e12a7379e38f072f62a6045f47d3bae236e470a06bc5a7ce0b) (jP 65 (jP 54 (bKD 0x587474dd66a03d4c7b8a62e2fc7f90bf0bd4a067791cb780f21526d3ef0c7f897a1617d85fc3e097c4ff2506180b789a71fba8c78be3f90be175283371394deff2e86d3d618fe1fd0e178c682fc1c12f13f92806bc4788f0908d9429696981ba5bd4de03729982cbc5b4332387f6e06f225b82f8643ce6cd7bc7da01c01f791986316122079e97d4f80f2980bdc5744436bf381f20fe09864f393d7f1ee00c08f918d07675c5286021c2fc23111dd41387ee90f222aa0c12225130788ec6dbe45d127c1a83262220aca744002047108b41f2971688922a903222dcc2197c262c8df7e560268dae4009773bf84a6490c160ee1b9dd253026c7cf0c65002001c380731a91aa2a559befa55909ac8ce1131d601d034b0870be621211dc07bf0e3ef91a6034a0fc11f862ee6572c74bdf28fc6d3fda1aefba24ed860e1ada682af8473c4efe43f1a3805bc5d36e2780df97453f1cfc9df03bd55b0897e57318d863f934fcb5b1b4f25de63c701df605c14f807e7befa0f2f02f7c44ff2ad8d6602de34c271138097e0e827bca8f019e2a3c82f802f50901bb5d9e74131eb0e79b4f0bc2a3fbc27b33d854701c7f62fa705f10fc4240cf3016f1a5bfcb4b53c04bc8d705d134c6d321b9c372a92872f6ec03d928da7e1c06130533c36502e09a40e511e106e782ab86f0c74e29280d78c649cf3983e709702709704bf05e5340c8e13c46c067c0d8df8ad0da7e3008705e9a6617e8bc097c27f89a685383ed5983a3a68b3612110066f678004167888fc11e52503e4de4005588944da7ef01cfe7702b6700b8b47e86e03d5858d8928359585469e86f0cf8c87dd9410e0ceb8df92c8121f2871b4f91e85bfce6f6bce05651174142e143f1070c4d6c27c17ee50f85ec5f48e00d04867616357c938da797b1fcfddc0e6c0bd25ae0fa87492f1fc538d73816f139b38fa42c88a1670f39ca4388ec440140b98899cda7e282cfce99d2881660197ac47099f31bfb09503d222f) (bKD 0xb0e8e9bacd987a6e1db18650be8101538fe2a4048400b22100309b3fb53081107aac5c3b08819160fe4fa0443c3c3c5b63d845f57c8087078cbf294660020c9d369f78e3f982008a3f01102ead4071c25f984b09125c7b66787f2af2b0057719fe51c567c8f0dafcf07f14bf34e023e3cc09c07d57c097c27f8b00c3584e91e9d676d0ec267ea26f53a83d86367f2998a67e531f369f67064c54df14286fa0428643a0c0033d5cf03dbc2cfe2750c65617e43a866e93e1393c0184c69f94f0c604812e0369f5a427fb1452ee04e070a3960aec2458b00c758490be47009791106171d8a4ee01da12a1140645e66c720b09b05fb1450369fed714e530a16c032ab3ba650e26c72140cee02de309278686308097c4a3f42e6926f09b5328619c89c1ce33ef7fd2b28da7c3a0a6c5110fc139027889504df324e3ce26501af16e3f8f8023e0007443f8c005e243bb0ee543072fcfc4ddc47f07392186d3ecc3e26b3da3f71ddce9e89dd94300d78b005e4bc04bc7419eb78ef093e13a8e0c6e23a1f26e527cda7a617c1b9481acca3a09f983c4bf23806bc4d1ef2d2d701bf43c771ce39c28f811f5007a715c2f8d6f2bd45f9b4fac05f85e6f944388e19d48fcf1e2bf940035e2ac777bbb863863825f82f2a605e716e01be38fc46793f16600dd367fcc023c3fa4d813965fa65f09fe299a14a378b80dfbfe37c21cf3c09d4803839df3272572b9e6d3d5814f18e563465a3f84b857aa7a76f147c9000d78a893e60e8e9a2cd7a6e7878781675c66619015e95cc778c30280040f30da7cc3e60d900b05c57461a463560f63397b667c68c22ff0880ba7197f31b09182abc9d86d7eccf2ee3ce02f079aba3c253c51036eb09503d3b7b75c12fe14699805f3a87884dc8e8154e6cfe3cfa61ab03b836c02fe12e968f094f1180cfac2606f86864ca03c3c3c2e037e618e611c55909f09d4787cb349f5b1ace6d3ce3e8c0579e00380cb09f8941b78a3e4780d789e3dfe03befe9bf02fa91eaffad77832b3de1b5f6962dbf114146d2b407e05af77e84704bf1ff123d362e05bc544ae9d3f77fc12f4e48165719ffa4a41cf13406d7f560978d6fe52300b7c91603f809ea028117e1df0a49a140bb89ba4f84e4f006131a7e9381204b80da7d690fe624a5dc09c0a147ac15d848b16019eb08d17c6b807abf9b4fb06f37a5e210283da01f58228af0908d9e71eb616b0be9960ca23e07e48a13e24a369f2d69e2e034a3366416a13c056f525e1fc294350f613a2796917a25550f5d8801045e457369f9255c8ce44095ebae83fb0640dd2241)) jGQ4)))) (jP 31 jGfx (jP 31 (bKD 0x1a404863a0a3acd77a4c04140c832cc40822e29302b37df001f5f013ce59234184e715db8214320108db0f41e82b61511546a8df7d8408ebb811f3db03ff0e26fba5b202331d05155cba5420208f0f0f0f2226db902a5b02620a22089074d19c311b6fba0ca13fb5ac684181cce2035e1dcd786c26ef300c82262214b310208581c3609336df3e966be5922580f8c9e83699ef18e827a82c0572e980828e848486b5011f040465262f00252d0c510a5240f1ca01ca718836deccdcbd82ab0a0723426d4dc082e0a4a4401af15c6bcb4b149adc0e340a0a8c07c001019333f0c1b5fb00b9d807412544c3e84648d076f5dfa7878787984907907d11c064c71a5dd1901211d5c6efe4602f3f0094136a615491c077e0b603c1e44b00d2fdf375d320a0210a59840861601c581b5f801e4ab5ba92c1e1c3418ae7c028808840254fbd5e31d04f510a407fc3414e4a725218884a4eae6e20e10734c8949cdcff2394c88a4cac843ec4d2f474334287374527035e2bcb7810fb90c46ee42a224b06f067167671bcf3f5872650f149882a1498b4a581ff0fd77b33b65a58bae9905e1883061705c343478dafdc3372b01e1690e05a7064f683595e2d010e17e1a93e607ca75eae5d24b) (bKD 0xd209c274746e43e8aae16742226c0c1c4c2c27d39489c8f422f7d31c66911035e1bd0f66962143c047c2e9ad87fe838f8f1d4680cddcce3e59f007ce45f4350dbfaf3e27285688a9e1ff51c7dda61b7789ffc8d036780b78c649cb01bf9c37a11e31a870e1cd1e4a83308e340379471b6f83c3684c5782f523dd0e3c715f90e33805bc5128e87011f0b4ae87fd071e3c6a190d4799c79a57ab385741724191b6f78f80a41708a9c3fd471f36ee27fe432333f02de2f47f8086863a3a690ff209100113061a0a29300f2837bf3e20a4758e18e227a0c683dee1d1378814100cb856db004385f376a9d69c25620d05901ceebe4560aa39000009a0afc2a70d63ba04e13e379f6ba6f292e07caac99787f08d68449fe30cb6fe8c642ec7846d18ae84571c31009a86c005265995d41e0d2c8c379e63eda86ae863058f515d4d2654b00035e2f4f7c028808860254fc14947d012fc2a26718263e11e700237553e2d00b2f0d036ed22a7379e38f074a036f42a604cf47d3bae86ea06bc579de19)))) (jP 41 (jP 31 jGATF (jP 31 (bKD 0x4737401a0dda7fcc1affa5f80f9e18128b100b92b383f3483221ea62cdb79ef970704428c1fd4fd359d3100d78a215f0b71e303ad8e9ad815ab87023248bb0ad806c11b0d59452806b961c36df9b4a96c070239031d55b4c5da43806bc5b44e69051d203bfd25c29f0c809a4b02e143434274b958139befe03f00241d45e65a101af0fe97c11e03be6449489428582f0924fd07527860ab8170971fe13f14b1311b6fbe258d7e03fa0384780ca90b9f0d3e80d78b949d726904c98062880efba6c0a782234961609078242a18138e2fc83d041103aad32c0ff87347e020a1a1a21976e33b9645848204112a552182704aa4ab8841b1dc2a9379e59040933694b20cf0515206bc4b88ee4ee71a37332330b8c80928995368a3ea85f381828610182b7b1e71bef4650245292a6020a871997d503fe2b3e7173b444301ff942b00d64a70b81706ca238b61b6fb79bdc2c27808d5a7259a0fa8be01440443012a7e532d2caedd34044303448d852013c090d7a82181a369fb804716c62fa0c0940ba91b210f421c9f10077e2308c21e81cbb017d2f43a08816c2235b2996c36bf007529f080901157537a9601af12853af56a23) (jP 26 (bKD 0x401d1d23cd3bf8c065de433286652d720926d346735d00f38de7cc1e92c3a8f605e4102252770c1f4449bd0a14dc976fc3596f4ee0b80c00ff9ecf389e5c0db7d7f4b0a780f044f951e14bc427e8402df77a681c0933d31b0168b0006efe9d255440e084a584f8b34184e78292cc0b01dfbc219e30228003fa0d06dc0d1bb4050d66ac6cfc50ce8f008fbbd51a76e9f80d788e2bf021f18162186e05aa6198d63a722858279ae367e80ad08a1f50d774cba4c06bc4045e0b) (jP 65 (jP 55 (jP 54 (bKD 0x404c201d1d0b4f4509b21e1a915ce8d06474da7963a5971c7c40dc752440d78695dc5e2407fe81269762a2314d9b6ff22383944228902986e889e83264ef0f0f1b6466f12c052083af1f8ee02106e6d3fa0f9be1c0465d90a04b84ffa1c21f301bf299e4b816ac15e768e54163d8dafcc2f4c69c6988435dd0804b8fc5801af10517a55e045ff90bf0bd5905873fc4782f01e25c7f9621b4f27e8970414caf63d65fc46097c4ff2c806bc4e1ee74749bc427b38838561004040100d170da7f16c81ffb60dc398b3419247b44407fe40c80043b148862d8da7cca9605285470298708a9a0c95b8c08be3ee0b0a0c38c7c503042a1811f2a369f2d0e499ab514c12e13f12d0786fd08e8ea6dfc60ad720e4ec0eabe4a2c812465686d3ce5080f120809036aecf187063552f806bc466de411022fe42e15502ecd8c9991f221b5f6a80e900202a2efc32c4f9401af0e6878b7c053dc9605398a82a7a64a472d0da7fa968724402030b22cf9c65a500d787d5bde90263dc131717e3fc85f85ea5033b80ffbc0790b9369f785ff93fc92f42c2f80f597f11825f45006bc4d1efdd463c5f1fc85f0ba9419bba3dfe5d0da7ac31f93f91fd0e1780e21a0bf0704bd14035e23c479878787837ac3f394397198500c07a010fe369f210f927e221078aa01a8a609703ff0f10fadebc00c2bce2414019799c05c108057e4886d7f202974a3c4910662aeab6c1b7220d08b3fd2a3bcf0fe72c10032734c1988307e2006d7e430fc93f8886008ab00e01d353825e4034225678a03de44e406022720309a3868aa0c3316ee16e45eb06369f5e19c7844022f922db448114448834782370a6348301af17e3fa04c330f704c5c5f8ff217e17a940cef6979de03c85c9b4fbd67fb9617c0785ff92fe2304be8a00d78963dde1e1e0c06fc8dbc9605410ebcfcee0441b9b4fd0fa4fcfc70235da1412e07fc39abef01bf5c5f8ff217e17abc0a6edf87f12e347c09f3686d7ef59fe69f99617c07acbf88c12fa78035e281c74aa6d11740bc4d701aca7605bf8cbc2be032c0be197c6ebf0656980be133702193118365d3ae425016dc8ecd0ad55d08bb011f154c4882c7be43a70e954f8699cf4c6dd6e42ea3a369f52a7001bf95f911020a04d59d3bc086fad27c06bc5c8ff45b0985470e8e71e81e5883d10de67a38a5ff369f2aca97ce028f9c120230051801309708559c099018564e5b42d54f84846ccc33086f08f8c87dd9410e0ceb9855422aa22650a20487ca1c6d3e4ba97e0a1fa73810c07e0113c974c142e40ed0ae5fd688922a9032418c263200262c8da7cbe99d809a33f90021071f26380a649683ea8fef011f2226265a38e8e1389871150a0d6bddae2fd12c286d3ec6185a4a3e54f222449611090713820585df5214035e2f1b76698def0fce50e5cd40d044a1207c571b4ff12e09fa5c03049e4a609703ff0e6578e03dff1fc85f0ba9c18bbb3ccfe7f2bc6d3e69000e03fcbc070c7c0682fc7c12f4700d789031cc06fa9a79bc037880a72fbe3f3a13d6dcdf7b73f257941380c5fc09f9703fc3ea7e43) (bKD 0x20331d1d4c2de428a664e06a4d59e8e95f02367f404fd008d79e840dc7d24c0d786e27c585b29c601c04e50cf4c94c939c09cd57b4a94c6c77bb9d2e4d1b4f39c027e67803347b6c014d139d00bc113b8c86a57b406bc66bae5f717a0137b0825d699c7388f9502cdffe7cd3481660a7f826231c0adf0eb588baf4225cf985f6eb235fc447f047ca5683dc63bf8e8663948055112ecda7fbe9ab0032025f0589d28fe86b81c7e15ff12b5a166e39ab7a209f892e21438284a5905eec72e1ab18cc43d7157c6d3eec9b4046a01f8066e02020a1d004040184d7c4b2d0b921e60e8e8696e9c86947542d34dfc0bf4024288eba710b422d34f4ad366d3f26113808fba80a101a597f4250172e3a12488e06bc5f44f2d35db2aec3af93dd80ee902a02b9830b98cd7f5e82003a212566d3e53dceae016201af00d7053327bb21900200f09afe25cda192df9d1d6db57c63604f44a843c83e427f09f516ea9f8d71c89ed2dca6420f0367ebe027e94107613fc08024bc64548b740d78bb1fe5b2d2c8db2f61c21ad0d6826bc1aca760d271e70d778a394ec6d3f3c023e08e8de04c808c05a09420d7a6ab851f89db42d5b77b7982586d80b84d825f82f29a06471de1b9e2bc4fc5680086cff1813a4c822807965fa65f09fe269a14a0f8bc06fe198dfa51f847a9f436ccd7fb1e92fcafa369f4e056614689b421901002f80bc4ee847f3c7c57f93e80d78b76be60e8e937884f671070ac2008080201a2e019367fc057f6c1b87316683248ebe2c9aad049c0488f119938a5e6d3e4a9d4209a8c0a70e788af41a5a766882c84843c08be3fb82f0c03138c7f138ce08fe5800b1367f2fd23fa8c327e49f825f09fe280cd611ecf8ddf28c83044187320241128fc5100ccd9fc94ee0f9be013c96c12e13f10860b08165de1e1e18117fce50e5c7e100400f00e008fe0179b3f96bfc827925825c27e60583a95ee045f7ce2c19857c20c47c10c1a99ac66cff792c52c4c80873a49f04bc3f853060ac223b74ab77ca320c11061cc80905c1f8c5e6cffc3b822298fe013c92c12e13f10860b07d65e121078117ff39704806271fe4960fe29001626cfe5fa7f2830c9f927e097c27f8880cf584457fba3ea48090a0c39a06089463e54033367f2d3e08fb47c04f25b04b84fc487ac1fd8f78787818117fce50e6c7e3f80c010fe0139b3f97bfc400c9e49e09709f98d60e18fb8117df38b06615f1df04506a66b19b3fde4b14b132021ce927c12f0fe14c18eb08319d2add1f5240485061cd03043a31f3179b3f929f05171c7c04f24b04b84fc487ac1f58f50bd483c3c3c1ee8ff3b824068719fe958e448129367f47ddf007f24c0f80f045f933e097c27f888d08b61e3748f845a2741a40b731a3f49a04d699129b3fa6f710705211c011c2769377052709af152684b81e9546e91f0968ba0fe0b271a3f10c08c0e813409073447367f3fa3fcbfc511e24ef25260a4e135e2fda142279e03bffa4f00e84c2206577bcff944058367e4f89fe2da8af73c1fa8f423e12f89fe4200d78944be1b677e121f9b2820e0ceb8d0fc5340cd0864090f941c6d3e47ae539277830e0218322f2e90285c287e207685742f01da7fd787e92f85d5a0adccfe4f023c1e6f974369e4717a5aae70bc07111e0bf1f04bd34035e25897969646037e4cc5e8e88e884d786b53b0d2733e34bfaec6d3e7808f811f947ef3021c08c0b425106be2382aba3b01af16abfbc06fe72fe3fc25f85ea68323ba7e4b93f2b40086cfe304ea3fdd311eb2fe2f04be8d00d78924bdaa4b)) (bKD 0x242620100f69ffa39bf213e13a030ac181cff39e4fc8569b4f23ed4d70c0784f593f0f825f45806bc4825e669fd07dc161017f18f9c243023a00406d3e4ab4f460ea21825c8341bddf40c06fc8dbc8601420e3cfcc6101795c16367f2b3f780184d668304b81ff0e977bd0f6dc61fdc17848181c63fa6c11fca4024a6cfe47acff178860783ea1fe097c84d08567e30b1f045f1fdc1787030b8c7f2f046f0f047f2e00ed367f2bca4f94ff43591f04be4c1b584517ef6c71bf39704606271fe3de0960fe28c015a6cfe5797f14ff386ba3e097c83067ac21c5f1b6466f3943671f9180103e3239b3f88a7e53f11b9200b04d59703ff0e18fbb4ffbf0fd25f0ba90175914fd27ca80314d9fac6600ff782c1083e11a0bf32f4400d788c31d4a11)) jGQ4)))) (jP 54 (bKD 0x1f1f1a41386010123d7e32c01fe7c84cc6e2878623997322202e2044d34a47cdb7f141807a51e597387e09ea83c06bc5007e7474f2db7fc614c089d4bfd1c9c2e4d01743e81179c1d9c179c848c373cbe806dbdeba5fe24e48749ab93a176f0f6bc7cf32f40035e33df7209bc047c5aeb8e390ef8937a2c1e2e69bcb7817b86f25b096f52c36de9d27169982ba937c2df0fce29fc8b00d78b235d0123023eb31f1be32e622e68f0c4732e65880b88626136a47c3a1b5f1c71403f49e07965ce3f04f543c06bc55bfe25a023e00d715d1a6c2d35408c3461b47b0571047b1659088f0c5f28231b6f549e0030115f934c02320f4aad36846dc29eb4046035e35df782f2bb6ef8699cb166223b3a5a82acc0a16033439e361cfefc5a1636df4c2f41da1a84700c8c03a20f7e4a03dc9efda01eb59419143c06df807fbd170ad520109711c14e071af93ca41b6fba260e28607aae9974b80d78808bc5c077c38438ab8e38519cb0008769638a1836f08637c4ab8de7cf421208fc950b35474ede9b406bc5070f00a06921823c3c3c3c88cd61b0998ca4d243051c7878787984907907d11c064c79acb4b269f7f4d0444b2c2006000e1870c44daff805d2a5440ea4b211d0697bdfb07912c034bf7ccc5eb298e34828ea06045ff370050945970d8360c82d62f17402b37df2301fa4c0301d30025c8ad07c09c7022ff8ce119f40489a5978f43d0cc2e12f9760239bef2081fe5203826a3a0e097a3406bc4988f04a0f50580bd2a041f5cb1c73cc80456ea68622ae0ac02aed5c44fe46c6dbe33e18d4057c8f8d9380a82784a6e04fc23a0d0d0adc0d78c179d99db75d320bc5830b8060386862717c6e7e6e5603c2d1c40703d38327b41ba1f5cba5ca4b) (bKD 0x7c7d1cdd36a7fa1433d1dc2ece908b79070773430a414f37ce71fc103084582784ba3ba6f703fe23627343a3a2cbdabff5058dfa11f8c79cb85c6549e576060e1461a710086fcbc6391f041010dda91fcf1f1ec25c630b016f15ed7ded5ffa82c6fd08fc63ce5c2e32a4f2a303070a30d3883437e5e31c8f8208086ed48fe78f8f612e319780b78af6be3e2b01ffc41781a01733c768b88459b6fa9e24a2b08539416170c42ae83ac3f051f1580ffe20bc0d00b98562c168b88459b6fa9e248ae1b8539416415741d61f986640f01bf2e17e8be15ea0818dcef8ff8f38df95602e0e3f8b10f03f037f37d04c12f8ff10401af12d6fb77c82f0d9420c388c02f13005e060b81407c5100ccd9fc97f011d25e83304b84fc42d08d85de901e037fb87f417e37a980bae6dfdfe5304121367ff85f45e39c8d80f03e03d65fc46097c4ff26006bc5038e301dff4384d06110c39b8982c400f9440666cfc946d9c7307a9d0a612e27e42035e218873f01bf39b1ff417f8df9c3c436189f36ff2ed01a387691fc3fe51b1bff561adba7305fc07e186f92ff997f13ff21b01af18433bc06ff70fe82fc6f3862582e39b7e6ff95e4fcab00cd367efaaf43601c0f80f597f32f89fe4b00d78a071e00e6fe7be45e0ae3821200a9c6df0fe0d3c9184a0050ddfef259293c01cbbc99791068449ff043ea22cb1af9e205e031aa1822d6a9de002ca6efe7ae2d829a280d7d635e11c956a91e34239ffb01dfbc219930928103b1631140db8143788061acdd8dafce8d808f90c33a934edd3601af125b7b8e312ee09d0c8130e213c8a268255886731ba6d7ec3897195c112652281ff87d83e00d05ab80ff2e11121c4325290e0171152c2240144cdb7a33dc8a015a33c21206bc3fc0f198e34828ecc304b80ef97e23989f19cf58fe235e1b7ace160c8af53ec2bb367f0a907047e610b6a27e76f4f806bc4e25f05155cba5ca2f))))))) (wE 0xc22c5c868c26))
  ⟨⟨⟨⟨⟨⟨M,U⟩,⟨d0,W⟩⟩,⟨⟨d9,a0⟩,⟨j,⟨N,d4⟩⟩⟩⟩,⟨⟨⟨a9,Q⟩,⟨w,⟨e2,f3⟩⟩⟩,⟨⟨b9,b0⟩,⟨b1,⟨b3,a1⟩⟩⟩⟩⟩,⟨⟨⟨⟨n,x⟩,⟨rowX63,⟨c5,p⟩⟩⟩,⟨⟨s3,L⟩,⟨d6,⟨a3,b8⟩⟩⟩⟩,⟨⟨⟨I,a5⟩,⟨c,⟨b4,A⟩⟩⟩,⟨⟨b7,b2⟩,⟨B,⟨J,c8⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r,n3⟩,⟨C,q⟩⟩,⟨⟨K,c0⟩,⟨F,⟨d7,d2⟩⟩⟩⟩,⟨⟨⟨h1,e0⟩,⟨h3,⟨c2,e9⟩⟩⟩,⟨⟨r9,q4⟩,⟨r7,⟨j6,old62⟩⟩⟩⟩⟩,⟨⟨⟨⟨score61,score62⟩,⟨ubc,⟨ud6,ubT⟩⟩⟩,⟨⟨ubU,ubW⟩,⟨ub5,⟨ubk,ubg⟩⟩⟩⟩,⟨⟨⟨ucO,ucI⟩,⟨ucd,⟨ucA,uei⟩⟩⟩,⟨⟨udU,plusintD⟩,⟨ubb,⟨pluspolar62,bad62⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r64nr (r:Cell .nr o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .nr k l s a d o i b yy P R H T v):
 0<=17*k-3*l-19*s+4*a+7*d+1*o-4*(a%2)+60*i-8*b+8*yy+1*P-1*R+4*v:=by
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
 refine uDkE (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (y:=y) (g₁:=g₁) (zd:=zd) (P:=P) (rA:=((-yy+g)%2)) (rB:=((xr)%2)) (rC:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r35;omega
 ·clear * - hh;omega
 ·clear * - r5;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r15 r18;omega
 ·clear * - r13;omega
 ·clear * - r13;omega
 ·clear * - r28;omega
 ·clear * - r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r17;omega
 ·clear * - yr0;omega
 ·clear * - r43;omega
 ·clear * - r44;omega
 ·clear * - r46 r7 r8;omega
 ·clear * - r38;omega
 ·clear * - r39;omega
 ·clear * - r24;omega
 ·clear * - r23 r6 r7 r9;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r0 r3 r33;omega
 ·clear * - r0 r11 r3 r40 r9;omega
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
 ·clear * - ;omega
 ·clear * - eu ex na nb;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r45;omega
 ·clear * - eu ex na nb;omega
 ·clear * - eu ex nb;omega
 ·clear * - ex;omega
 ·clear * - old62;omega
 ·simp only[ue7] at score61;clear * - score61;omega
 ·clear * - score62;omega
 ·clear * - r26 r32 r0 r11;omega
 ·clear * - ;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r11;omega
 ·clear * - r0 r29 r18;omega
 ·clear * - r0 r29 r18;omega
 ·clear * - r32 r30 na nb;omega
 ·clear * - r0 r7 r6 r5 r13;omega
 ·clear * - r32 r30 na nb;omega
 ·clear * - r32 r30 na nb;omega
 ·clear * - r32;omega
 ·clear * - r32 r30 na nb;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r20 r8;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end UnitCompanionNr64
end ProofsCompanionNr64
