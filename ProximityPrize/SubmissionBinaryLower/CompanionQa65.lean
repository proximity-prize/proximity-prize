import ProximityPrize.SubmissionBinaryLower.TreePack85
import ProximityPrize.SubmissionBinaryLower.Arrays85
import ProximityPrize.SubmissionBinaryLower.Props85
import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option Elab.async false
set_option linter.all false
private abbrev _zz4 {a b c d:Prop} (x:a) (y:b) (z:c) (w:d):=And.intro (And.intro x y) (And.intro z w)
private abbrev _zz6 {a b c d e f:Prop} (x:a) (y:b) (z:c) (w:d) (u:e) (v:f):=And.intro (And.intro x (And.intro y z)) (And.intro w (And.intro u v))
private abbrev _zz7 {a b c d e f g:Prop} (x:a) (y:b) (z:c) (w:d) (u:e) (v:f) (q:g):=And.intro (And.intro x (And.intro y z)) (And.intro (And.intro w u) (And.intro v q))
private abbrev _zz8 {a b c d e f g h:Prop} (x:a) (y:b) (z:c) (w:d) (u:e) (v:f) (q:g) (r:h):=And.intro (And.intro (And.intro x y) (And.intro z w)) (And.intro (And.intro u v) (And.intro q r))
open ProximityPrize.SubmissionBinaryLower.Ar85
open ProximityPrize.SubmissionBinaryLower.ue5
open ProximityPrize.SubmissionBinaryLower.IntSum67.Hdr74
open ProximityPrize.SubmissionBinaryLower.IntSum67.ubO
section ProofsCompanionQa65
section UnitCompanionTilt65
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem uDkT {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz rA rB rC:ℤ}
 (f:0<= i-b)
 (p:0<= H)
 (M:0<= a)
 (q:0<= a-z)
 (a1:0<= 1-z)
 (f8:0<= m)
 (c4:0<= k+2*i-m)
 (a6:0<= 1+2*d-o)
 (B:bZDN a d o i)
 (b0:0<= g)
 (L:0<= yy)
 (h:0<= -l+2*s-o)
 (y:0<= k+3*i+T)
 (I:bZm l i m)
 (d0:bZAK a i R m)
 (a9:bZd b m k i)
 (r:bZG s yy R T g)
 (n:bZq k a R H xr)
 (j:bZh l a o R g yr)
 (Q:0<= 2+2*w)
 (u:0<= 2+2*w-xr+yr)
 (d9:bZAB w)
 (old62:0<= 2*k-2*l+a-z+10*i-b+2*w)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ujn:bZn s)
 (udM:bZEy a z)
 (plusde:bZPB s l o)
 (plusintO2:bZBZ o)
 (udd:0<= -k-2\/0<= k):
 0<=2*k-2*l+1*a-1*z+10*i-2*b+2*w:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (ebZ k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz rA rB rC)
   jFGR
  (jP 15 (wC 0x81ec3cc2c) (jP 25 (jD 397964 0x700fac007e80224064f36e067) (jP 16 (wA 0x832820) (jP 27 (wA 0x832836) (jP 29 (jP 26 (jP 21 (jP 28 (jD 529417 0xd98cfc7e182204ef02af) (jP 16 (wP0 0x9d21024334004f3c7e893810f) (wPz 0x2a166c27a1e5e8405fc087))) (wCM 0xaa83420f2fc3b5)) (wT4 0x5614d1e8e200d7)) (jP 15 (wF7 0x43b102848153c5f2d4f) (jP 16 (wFc 0x1dd4840a0710020e4f1798e000ff) (wIO 0x194400c0407470cf7fa100ff))))))))
  (_zz4 (_zz7 f p M q a1 f8 c4) (_zz8 a6 B b0 L h y I d0) (_zz8 a9 r n j Q u d9 old62) (_zz8 ub3 ubn ujn udM plusde plusintO2 udd bad62))
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem uDBW (r:Cell .tilt o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .tilt k l s a d o i b yy P R H T v):
 0<=2*k-2*l+1*a-1*(a%2)+10*i-2*b+2*w:=by
 have old62:=row_h r pr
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
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,ng,nh,ni,nj,nk⟩:=he
 subst zd
 refine uDkT (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((yr)%4)) (rB:=((xr)%4)) (rC:=((uu)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 .clear * - r3;omega
 .clear * - r34;omega
 .clear * - r5;omega
 .clear * - r5;omega
 .clear * - ;omega
 .clear * - r9;omega
 .clear * - r11;omega
 .clear * - r15 r18;omega
 .clear * - r18 r44 r6 r7;omega
 .clear * - r27;omega
 .clear * - r17;omega
 .clear * - r45;omega
 .clear * - r38;omega
 .clear * - r10 r12 r8 r9;omega
 .clear * - r10 r21 r8 r9;omega
 .clear * - r0 r3 r33;omega
 .clear * - r18 r25 r43;omega
 .clear * - ex;omega
 .clear * - ey;omega
 .clear * - na nb nc nd ne nf ni;omega
 .clear * - na nb nc nd ne nf nj;omega
 .clear * - ;omega
 .clear * - old62;omega
 .clear * - r0;omega
 .clear * - r3 r0;omega
 .clear * - r32 r30 na nb nc nd ne nf ng nh;omega
 .clear * - ;omega
 .clear * - r47;omega
 .clear * - ;omega
 .clear * - r32;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end UnitCompanionTilt65
section UnitCompanionQa65
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
private def bKA:=tree85 jP (fun _=>jGAhq) (fun i=>[(wA),((fun t=>jD (t%268435456) (t >>> 28))),(wI8),(wBf),(wB1),(wBB),(wAo),(wCk),(wA5),(wCN),(wDh),(wFc),(wA7),(wCF),(wEP),(wCU),(wXk),(wUj),(wE4),(wWf),(wLQ),(wC),(wD3),(wKF),(wKp),(wMH),(wF0),(wFR),(wDF),(wG2),(wMO),(wJY),(wUR),(wH1),(wWe),(wLP),(wFU),(wCq),(wGT),(wEN),(wOV),(wIW),(wbM),(wNV),(wDq)].getD i (wA)) (wA) 6 1 6
set_option maxHeartbeats 140000000 in
private theorem uDkR {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rC rD:ℤ}
 (vb65:0<= i)
 (I:0<= -i+e)
 (f:0<= H)
 (c5:0<= 1-i-H)
 (d6:0<= a)
 (h2:0<= a-z)
 (c6:0<= z)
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
 (d4:bZEc a i R m o g)
 (c0:bZAK a i R m)
 (b6:bZq k a R H xr)
 (a4:bZj k a R H xr)
 (j:bZh l a o R g yr)
 (a7:bZAR xr yr)
 (e1:bZGt l o T g yy R)
 (Q:bZGC l o yy R T g)
 (d1:bZBE k s a d o z i b)
 (c2:0<= 1-rA)
 (g8:0<= rC)
 (a2:0<= 1-rC)
 (P:bZDa yy g rA)
 (g2:bZDa k xr rC)
 (rowX63:bZH d)
 (e7:bZEl k xr rC)
 (score62:0<= 2*k+d+z+7*i-2*b+2*T)
 (ucp:bZDV e o d g)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ubd:bZs b i)
 (ubg:bZBZ rA)
 (uCrq:bZBZ rC)
 (ucd:bZZ d)
 (plusboost62:bZGI b a k i m)
 (ubp:0<= (2)-(d)\/0<= (d)-(3))
 (uc5:0<= (2)-(k-4*g)\/0<= (k-4*g)-(4))
 (plusintD:bZEt d)
 (plusqhero29:0<= (2)-((R-T)-3*(g-yy-rA))\/0<= ((R-T)-3*(g-yy-rA))-(4))
 (plusqhero30:0<= (4)-((R-T)-3*(g-yy-rA))\/0<= ((R-T)-3*(g-yy-rA))-(6))
 (plusqrr:0<= g+a+R+d-o\/0<= 4*(g+a+R+d-o)+2*(o+2*g-a-e+i+1)-m)
 (plusred:bZAC g yy)
 (plusv1:0<= v-g+yy+rA):
 0<=2*k-1*l+1*a+2*d-1*o+9*i-3*b+4*yy+1*T+2*v:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (ebb k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rC rD)
   jFGS
  (jP 41 (wA 0xc48852) (jP 37 (bKA 0x2c3a60b913844f01fe6da89c07b181cf8c7380909f23018b43c73b5cf1c03f5d78e60c202fc4343d65978707c0b7fe2400da7c95e54333a1d195bc03f7e21a02dc2d53f21cc0b7e7007884072245ce4002ef9d0ecef56a403f73c6605b8689f403d9e4020ce2b862c13856753e15673900d60952fb81bedbe0c8014f0b7847c501823e35f3a9fc5973b7946ee1823d67859f01fecdb3dc0bb1b0820f78d639c524519b01535133b5d4fc03f7578da031c4343b0588a65a5d01d286841720b4071ff05e7d72856a9605ecb921570ae82c580f9d0fa26246c812c8a2139de06b6243e421607ce87d0f03116d005914422378d9541501d8f824530c026672810f83e600ea747e770557618023e0e97c4035b1c8425313c523158e87edc0a09f9d45673f00864544302b9035be485c54859cffbc0f0e3ada00bb0404f1dcfa51d0208e2029e1100de10120809874bf40c2ae0c621922130fef59059be6388370a403a05988a2400905302cce87d245982c5dd112886e372c82cde42720e84102803b0599541d12f4e87d5c542d982f5c5760d45e7703bdf31c21b842006304c0ef88ae4880471b1ced7e1e77791c0f447221d89c9c09ef91c0340503902409f1589003824e13b3b5f4b3a79101958350f89c09efe381a04c013063888302c2299d3f95994ce9e413c0601710c03f8d804f0b18192802063afe1d812f00a238e0a41e2b) (bKA 0x88e98585d00bc34833ee0a1466081d8f258d74d20202fe12cdd65e9827c564cd3d11000b92712460a2a3a3e92add3a40d016f0bece61c187e327212ed87c0f1d641824fc587a281ec757caf956664eec3d5500af02de2157e228580ce956bc08cb29009cee73adc5c8c05b8495750b019d2ad7811956f40273b9cea8b9180b7092af81f98b37e41bc5e5071d8fbb677a2031e10d3cb3c167f14fcaccd9ee02e63608207bc358e38a2450cd805477bd44ddd5d1b4063c42a3b05933058b4ba03a50d082e41680e3fde808a93eb9429202f232b48b0571091d1f0b0113f969808f8473fb05f2395d22ae2bde3a3e94b0c4fe412d1011f09a6e44c5a01f1800ecfe3b814ae60c441b97d29cf1416cd1093c2bd202e84682050bf3a9e679eacc3cc404605bc31938b9200f8070c743f700138c0c738234039288489781b2a5f481684d585f3a3fc4cbc31a703ee809816f0a9be223495211d0f8c009672537805a0023e1047ec0bd97242ae15d058b1d1fa1614637d90259144273bdc8c11f1afb10811c63c88d49ceafb421bafa608da5011f0b62eb40b7ce453ac820602c3bf264938eb79679c1c9d7e8e051216023e1b43fe2fbc5175a8c3f34743de10f007e51f041c2383c1b173f48b951d8f783c73af402c0b783eff40acc20e02418d0080ebfb042d0662018f089ef008366209872214b8b20002f3abe96aa69c05bc2577c0cf85c0c54144c1006890605e75bf55e3ac048e71dcfa51d0208f79309f2b26b44005c6722460a2a3a3e913857903405bc2b6fcae12bf25b97f3931c121002b018f095e4ac4c83ac757d07c4af096fc41c0b787ed788505e24ab04328dca480139dcf3948b48602de12b3ca0bc495608651b84d00273b9e7291690c05bc2567d2a4380fe1f26e21229e20188c0076bf8ceb9f46031e1431c4e09f8965270320e418e2802114140edf90d15d3d24063c2f5f8e01f7b3882429e10060784c003b5f3e33a73e46c052b7c0284484a0255e41)))
  (_zz8 (_zz6 vb65 I f c5 d6 h2) (_zz6 c6 f0 r d3 a0 h) (_zz6 M q u F a9 d4) (_zz7 c0 b6 a4 j a7 e1 Q) (_zz6 d1 c2 g8 a2 P g2) (_zz7 rowX63 e7 score62 ucp ub3 ubn ubd) (_zz6 ubg uCrq ucd plusboost62 ubp uc5) (_zz7 plusintD plusqhero29 plusqhero30 plusqrr plusred plusv1 bad62))
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r65qa (r:Cell .qa o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .qa k l s a d o i b yy P R H T v):
 0<=2*k-1*l+1*a+2*d-1*o+9*i-3*b+4*yy+1*T+2*v:=by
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
 refine uDkR (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%2)) (rB:=((xr+uu)%2)) (rC:=((xr)%2)) (rD:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 .clear * - r0;omega
 .clear * - r0;omega
 .clear * - r34;omega
 .clear * - r35;omega
 .clear * - r5;omega
 .clear * - r5;omega
 .clear * - ;omega
 .clear * - r10 r8;omega
 .clear * - r11;omega
 .clear * - r15 r18;omega
 .clear * - r15 r18;omega
 .clear * - r18 r44 r6 r7;omega
 .clear * - r27;omega
 .clear * - r17;omega
 .clear * - r45;omega
 .clear * - r38;omega
 .clear * - r10 r12 r8 r9;omega
 .clear * - r21 r8;omega
 .clear * - r10 r21 r8 r9;omega
 .clear * - ex;omega
 .clear * - ex;omega
 .clear * - ey;omega
 .clear * - ty;omega
 .clear * - la;omega
 .clear * - la;omega
 .clear * - previous;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - r32;omega
 .clear * - ;omega
 .clear * - r32;omega
 .clear * - score62;omega
 .clear * - r29 r44 r18 r0;omega
 .clear * - r0;omega
 .clear * - r3 r0;omega
 .clear * - r3 r0;omega
 .clear * - r32 r30 na;omega
 .clear * - r32 r30 na;omega
 .clear * - r32 r30 na;omega
 .clear * - r33 r0 r3 r5 r11;omega
 .clear * - r32 r30 na;omega
 .clear * - r32 r30 na;omega
 .clear * - ;omega
 .clear * - op;omega
 .clear * - op;omega
 .clear * - r41 r19 r43 r8;omega
 .clear * - red;omega
 .clear * - op;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end UnitCompanionQa65
end ProofsCompanionQa65
section ProofsCompanionHb68
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
private def bKB:=tree85 jP (fun i=>[jGAhr,jGAhs,jGSS,jGAht,jGAhu,jGAhv,jGAhw,jGjd].getD i jGAhr) (fun i=>[(wBa),(wPc),(wEg),(wAo),(wAU),(wEr),(wCF),(wE3),(wJC),(wFk),(wJw),(wDS),(wE4),(wAq),(wA0),((fun t=>jD (t%268435456) (t >>> 28))),(wRm),(wNc),(wKd),(wAl),(wBl),(wCZ),(wG5),(wDT),(wIY),(wMu),(wAJ),(wC7),(wA5),(wHy),(wAV),(wAK),(wQI),(wCO),(wC6),(wKS),(wAh),(wMR),(wMQ),(wBg),(wNU),(wKE),(wAw),(wOl),(wKj),(wDs),(wBC),(wI5),(wHA),(wC),(wAI),(wAP),(wW),(wAA),(wCS),(wBZ),(wBY),(wE9),(wAQ),(wHr),(wAN),(wUD),(wBS),(wMc),(wLR),(wF8),(wCI),(wX),(wAH),(wMJ),(wBE),(wC8),(wSw),(wK6),(wFW),(wDD)].getD i (wBa)) (wBa) 6 3 7
set_option maxHeartbeats 140000000 in
private theorem uDqZ {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA rB rC:ℤ}
 (q:0<= -i+e)
 (y:0<= 1-e)
 (K:0<= H)
 (r:0<= 1-i-H)
 (a0:0<= a)
 (p:0<= a-z)
 (h8:0<= z)
 (J:0<= 1-z)
 (a7:0<= m)
 (c6:bZAT o g m)
 (a9:0<= k+2*i-m)
 (d4:0<= -2*d+o)
 (A:0<= 1+2*d-o)
 (U:bZDN a d o i)
 (V:0<= g)
 (x:0<= yy)
 (t:0<= -l+2*s-o)
 (d0:0<= k+3*i+T)
 (G:bZAh T π₀)
 (a8:bZm l i m)
 (c9:bZAK a i R m)
 (j:bZd b m k i)
 (n:bZG s yy R T g)
 (S:bZq k a R H xr)
 (Q:bZj k a R H xr)
 (W:bZl l a o R g yr)
 (a3:bZh l a o R g yr)
 (c4:bZAs a o R T g uu)
 (c1:0<= a-o-yy+R-g+zz)
 (E:bZF3 a o yy R g zz)
 (b2:bZAR xr yr)
 (d8:bZ2 yr uu zz)
 (D:0<= 2+yy+v-g)
 (b3:0<= 2+yy+v-g+zz)
 (b1:0<= 2+yy+v-g+xr-yr+zz)
 (d9:bZC1 k l s a d o z i b yy H v)
 (F:bZEK k l s a d z i b yy v)
 (h2:bZHU k s a d z i b yy v)
 (c2:bZC5 k s a d z i b yy v)
 (g3:0<= 2-rA)
 (d5:0<= yy+v-g+rA)
 (h3:0<= 2-rB)
 (e6:0<= yy+v-g+zz+rB)
 (e7:bZCh k z)
 (rowX63:bZH d)
 (g2:bZAY k xr)
 (d3:bZMp yy g rA)
 (h7:bZDY xr zz rB)
 (b5:bZAB d)
 (old62:0<= 2*k-l-s+a+2*d-o-z+7*i-3*b+2*yy+v)
 (ubc:bZC a e i m k z)
 (uCrb:0<= -(g-yy)+(-2)\/0<= (g-yy)-(0))
 (uCrd:bZN7 R T)
 (uCre:bZMW R T)
 (ud9:0<= 1+o)
 (ucp:bZDV e o d g)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ubd:bZs b i)
 (ufx:bZBr π₀ i a m e)
 (plusnnI:0<= i):
 0<=2*k-1*l-2*s-1*a+2*d+2*o+12*i-5*b+7*yy-2*R+5*H+3*v:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (ebZ k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA rB rC)
   jFGT
  (jP 46 (bKB 0x1a3a2c59dbb3914e92c00528080d1018f271be0257377b0461faa5559e6ac99320a737fca81073d9f1cddcf2b28322b39cba31dac14a1c3b100ae62b286610b83e08f0e2fdac069fc8ef0bea99a3ce4d7b0a86ff6375dc7a808fd84b8bd89585e97d0a988f94b85ef1661f4389fe8086a6ae5eb813f69ddf80b789a6b8e62a6528705a10126401c5f80924286af8f02a84e67c1b2ed2eb2aa15e8e074e271ff14a6748b09e80b78526391a6047d2e04589124045924428a310713c033689667c180af8645fcd31193c0779e170b704b8922b4af6704b1c4fb2b3a740a76c3e05786e5bb9a7a3f01de7e17c2f7616bc0604e2bd3803ff072e1c4fc0bb5d67c0bf6f0ee05788457bc3418911926e00314c92b44020b221c00cc5a43844e3fd7d2822dc7ea426b50f4a722b852e0411713098a6c0003a283e0689c7fa329171fc72e06350d027e1a788fdd3e42f2178ec0b17803009c15e271c0071c7ff00ba57167eedf60f09f1a449d0d1c8001508024a4e3fd254597d6088370ac595bb767a496002940406840418a064e37c04ae6ef609097c1a9e5a3bc29140af17541fbde4c68040862bfe59c17c82c97cf1fc810e270207df89e99e58e01dcefc0f713c8fc99321d80b72d54e01fcc619261d847cfa1792848171f280e2fcbc4c9010c9360b787c43937016e1e1219f8c01fcd8d0004700c898c18dcc3428e47869d84b471786426de19ca8e89b60b780b49ca0aa3f88de0c02f931c23ae389fac74fe23300af80619c60523f8f553e6bc74c30c01c0080cc18f8570272a41c5f84027c8f853869f04eb3eb07c3bd8100bd30b40415088445e00019101d0369c7fbabc0b358fd60c06fba28ca20414a1051e0c4e3fd2411363d608467268d347200054214938ff4911305b7d60805f789d52c00014c3cc54ca19e129e06ee5c411e6131e71fe55d305c25843193bc1e8ae6d6004dc04c2dc26c26c58c1bc12be08ae6106020e13ee71fe41d365c9119b8f1ac2189f20c6053d3ca81cfa6a052c4681765e196891471bc418ea569d20053bd816e1e88e69d25800a5b8006882b840c9c7fcae4551ec1207e3521a390002a140870149c7fa4a8b2fac1086e383ea2a44c0080112a3240498502207c270163b8727f39452ab7cec1b85fd162c1869e30c941a150d008381e02b87805c307e38ff4e55658775760d027283c0e926c20c190430c200471011a180111521ae9c7facaecbc560d81f0bec10023e053d522004401214a9da1582223e23481a28c38b9c7f96cf2154f6e03fe2002e9166a4488043343d0ed0ac11907244bd8395564243449c9c7f1db307c448f7603fe2181e9824c0a761809b47a4d13589898cc927243053263388451e71fa9e9aeb0c0773581fe2280e45) (jP 52 (bKB 0x2b7458b08344e48cb801013820144223a71ff0968b822a558294fe2d7c90cc09faa204a624d3a1381e0990000012989c7fa6d521ad303fe1aa6e2433027ea8814981344876078264000004a6271fe954d5521ad303fe1c25efaf60e8b1660d09d463068b30c47003809e0c034550da9c7fb92c886052f2b06893a461b672370497c36390270d0385008090d8e3ff75700ae9d8301bca491915b93327088190740938b5093410589ab84a79540540a3092d89219d1fb9704e0103ed603fe27a3fd14e364eee67c105b84286e6446e466226419809c03220a005067c7f1ce3fc9fac105bbb6c07fc4c45d3025c097f405710a262989c89802048780083c138e7e71fd4f5d015f89e07fc3f43fa2c595362e4e12ae4c3893802a1dc10823526774e3fd9546a97b41b02de1b20e9d1a7bca3cbe4f0d8440e750685c162e0706469671fecd6cbeeb41d816f0e8ffc178a9825c097a40ae2144c29e1311118e15074320041409c7de71fe9d53d12057e4f03fe221eee029e27204f81d4e12d846c501a01288848624f38fe475f1dbc44fde03fe1e1de23) (jP 47 (jP 30 (jP 43 (bKB 0x7c366ef01fef07c410009f49c9b21d7f14c8b55398c6ae737fe9783e52005f5781fe213ffd336a58b3b76a1bb791d18d5880444c0c00807c341365c0cb38dfc02d2514a0475760e1f754a91cc0bfacd6410908101c65589c7631c4f824a4b93ac1e057c317bc71cef3ccb9370ae20ca600b00e15c239df0ae130e27cc02841c2b8cf7ae87c19d4030165c491fc7544084051a3468a01405d00203a13852039075271fed9228641e433bc08bd43f79dc73bcf32e4dc2b88329802c0385708e7482b9c6f980508385719ef5d0fd83c77d3558b376eedd8b1bb915e280cd6485632212d06c4c02512b76738df40772d71d2a80cfa50be05bc4275d52a121b1bcc09189c66e2509c4604c010a47d068c2c389f6015446e73024fb1cdc06f510dcfe89315e200e54094101894ac24460d4b99c7f632b31255401cf0213c18c0af87ae3bc34fbc71af13f0d701315c00b0270970271e21c8fb8058147c47883b0dfb07a3bd8edd952a1cc03439404000b108938df012b02f5705508c3f47349601f95007e358c1c376f00595e2024092856122d17785472bf1054758a0d276e057b3f071c0af149bfa0687280800162011e4e37c04ac0bd5c13508c3f54a8b1bb810f2f6b1d88c46460b82c13e5e897161c4f6042a598bc5bf5ce9e06e057c413ffa4a16683820205340810138b22538ff7490c585b6a3a6076a1836e8e1a4b3951c68c60c86ec7800b22f1004804940ac091622ee42a395fe202a32b110684edeacfec2735fdbb2a55c34f78c7b87f08a11c430211d21b018f38df301a0a611c418573563cc0baa1eb4e8634fddd9f7991f4b7ce380795e067a5d861062738def00d4913107026e7bc45c057dd70f202be271af954aa71b1e03fc98039b78d2f24225643c10abb61bbc4f0e279e022a58c47c84c01c3ddb0cf6c1ec057c4f67fb921869f9dd8fbc647c96f8e3803c5780cf25d8308189ce37de00d4889841c04dc7bc22eabaf612d9786e874c000258f4d53e369c4c106b59410029f8d3f15c2b9200ce01c12147ee9c7fcca627e82ff83e61f06658b2c08d2120078098d18f031900680880f8909268d99c7fcd5c0c3023a2b070bfeedc699018dc35ca057c0c96c341bce3fe714e6e010185947ec17aeee9d1cbc68e261614fc0c923095861ce3fd3c44e2e030e845e011671cbec1dade2027db546da00cf88344ae678d1bce2f4d5e885366c814ed816e1a2ce809fc35526c115e20c1155671d9c7f3af986500a79816e172bf40cf2a32323b191051a80744484e1a38ff765a0508f82b14ec192ae9c0cf3010636ce5404411048d1bbe38f24e6dce3fb7b604ebd10c05f501fe1ea9f8c09fc06d12232d92f3a0e971786564453a9136e5639c7e72e84ed18c06c03be802081ee2428e4d) (bKB 0x3a2c59a36b734288066e66e52292b8744a490a8b6ce3fcbda8a984eee02de1bc6f16ac59abb76409e963588104820201c304e485b38df813249191d760b22fddbac0779a46c8790941285d80001612c66859e71feee2b821192118ca8f9583b89ec0779a46c8790941285d80001605c86859e71feee25821192118ca8f9583b89f264c9f05bc09fcc4008c27f33f95c5729c3f13c247478bee24738bf277239cc5c617dce02de2343e483f813eac5ecbd393a30884813994d1d2a338dd818d14932376a01ffc01f97816e21c2e616812eb1e337de12611ae764d1e61c4f04f32bd264814e7816e1a41e85c0d75b5a110070081cd29b38dc1345323e0067803f5816e010272c1c0fe3020c847b0fc501101306c13130140979c6fa009c8628870a7ac1a24e66040f919031820444e1db09985008d60a711138408503ce3fcf391f8a640c6111d6671dfac25b5e583b812f7043a146360152ec180d0a8ad9a59e71fbbdda5c10d18053b1816e1f08ec0bf240c61e32e2428643c43e11627e71fe9d481845598e5ec1940e1b)) (wC8 0x1a3816c726afdc273b46038fc451468e29744688c600dce26bc299892212de140c33af9cdfb9c8d180e3f01fe4bb81ef)) (bKB 0x2b3cedd87c8419a833021d0ec8c183a0397c881ac117c88c03e0b984898494d19c6f04c82f50ed1b00673f703dc5397c4704d45173b90a71194373b016091c260784371787670b0e27d8627954ef37f84095d1053536043c440002ba5ca22b5d1444008528f454ce37d36bd8807f7703dc3d11fa48d4f9c2210258cc52253998a0208522029338fefb4e0116309c0f786f1bbc4d023c9c0c9e1ea5c5b91208a000862ce71fc7ba13780673e07b86d23bc167779c0875f64898d41a459c8666464b3922164b206419f67a8ecf39bd91d5f691a80cebac0f713a4fe8f71c077470350f91e46c6b8c09836b0c538e71fc3ba23021cf81ee1b48e4e3c047b3e36672225f106c7dc781f84f4521465ce5fb7b68ced1c067301ee1f29e0f))))
  (_zz8 (_zz7 q y K r a0 p h8) (_zz8 J a7 c6 a9 d4 A U V) (_zz8 x t d0 G a8 c9 j n) (_zz8 S Q W a3 c4 c1 E b2) (_zz7 d8 D b3 b1 d9 F h2) (_zz8 c2 g3 d5 h3 e6 e7 rowX63 g2) (_zz8 d3 h7 b5 old62 ubc uCrb uCrd uCre) (_zz8 ud9 ucp ub3 ubn ubd ufx plusnnI bad62))
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r68hb (r:Cell .hb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .hb k l s a d o i b yy P R H T v):
 0<=2*k-1*l-2*s-1*a+2*d+2*o+12*i-5*b+7*yy-2*R+5*H+3*v:=by
 have old62:=row_j r pr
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
 simp only[Tag.route,score,ufZ,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 have pe:=old₂ (by simp[Tag.route])
 simp only[Tag.route,uey] at pe
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,ng,⟨nh,ni⟩⟩:=he
 subst zd
 refine uDqZ (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%4)) (rB:=((xr)%4)) (rC:=((yr)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 .clear * - r0;omega
 .clear * - r0;omega
 .clear * - r34;omega
 .clear * - r35;omega
 .clear * - r5;omega
 .clear * - r5;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - r9;omega
 .clear * - r10 r8;omega
 .clear * - r11;omega
 .clear * - r15 r18;omega
 .clear * - r15 r18;omega
 .clear * - r18 r44 r6 r7;omega
 .clear * - r27;omega
 .clear * - r17;omega
 .clear * - r45;omega
 .clear * - r38;omega
 .clear * - r24;omega
 .clear * - r10 r12 r8 r9;omega
 .clear * - r10 r21 r8 r9;omega
 .clear * - r0 r3 r33;omega
 .clear * - r18 r25 r43;omega
 .clear * - ex;omega
 .clear * - ex;omega
 .clear * - ey;omega
 .clear * - ey;omega
 .clear * - eu;omega
 .clear * - ez;omega
 .clear * - ez;omega
 .clear * - ty;omega
 .clear * - tw;omega
 .clear * - ex ey je op we;omega
 .clear * - na nb nc nd ne nf nh;omega
 .clear * - na nb nc nd ne nf ni;omega
 .clear * - pa;omega
 .clear * - pc;omega
 .clear * - pd;omega
 .clear * - pe;omega
 .clear * - na nb nc nd ne nf;omega
 .clear * - ex ey je op we;omega
 .clear * - na nb nc nd ne nf;omega
 .clear * - na nb nc nd ne nf nh;omega
 .clear * - ex nc;omega
 .clear * - ;omega
 .clear * - ex ey je op r32 we;omega
 .clear * - na nb nc nd ne nf;omega
 .clear * - na nb nc nd ne nf;omega
 .clear * - ;omega
 .clear * - old62;omega
 .clear * - r26 r32 r0 r11;omega
 .clear * - r32 r30 r18 na nb nc nd ne nf ng op we je ex ey;omega
 .clear * - r32 r30 r18 na nb nc nd ne nf ng op we je ex ey;omega
 .clear * - r32 r30 r18 na nb nc nd ne nf ng op we je ex ey;omega
 .clear * - r0 r7 r6 r5 r13;omega
 .clear * - r29 r44 r18 r0;omega
 .clear * - r0;omega
 .clear * - r3 r0;omega
 .clear * - r3 r0;omega
 .clear * - r23 r6;omega
 .clear * - r0;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end ProofsCompanionHb68
section ProofsCompanionEa66
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
private def bKC:=tree85 jP (fun i=>[jGAhx,jGAhy,jGAhz,jGAh0,jGAh1,jGje,jGAh2,jGAh3,jGAh4,jGAh5,jGAh6,jGjf,jGAh7,jGDD,jGAh8,jGAh9,jGAiA,jGAiB,jGST].getD i jGAhx) (fun i=>[(wFf),(wFO),(wHz),(wDF),(wHZ),(wRL),(wCN),(wI1),(wBS),(wY4),(wGp),((fun t=>jD (t%268435456) (t >>> 28))),(wCu),(wG0),(wGj),(wEo),(wGP),(wJ1),(wCq),(wEa),(wD3),(wJB),(wIX),(wJ5),(wEP),(wDp),(wDP),(wAk),(wIT),(wWc),(wKG),(wQU),(wXO),(wBn),(wN0),(wC0),(wBF),(wRY),(wQW),(wFN),(wDf),(wO4),(wHA),(wMe),(wZn),(wCF),(wLi),(wFC),(wFV),(wBA),(wH4),(wL7),(wJF),(wND),(wR1),(wCk),(wGq),(wPz),(wDS),(wLH),(wYQ),(wCd),(wBy),(wC1),(wFM),(wRo),(wGt),(wLO),(wZm),(wB0),(wI9),(wFi),(wFg)].getD i (wFf)) (wFf) 6 5 7
set_option maxHeartbeats 140000000 in
private theorem uDkX {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rC rD rE rF rG:ℤ}
 (e5:0<= i)
 (c3:0<= b)
 (M:0<= -i+e)
 (b1:0<= 1-e)
 (n:0<= H)
 (Q:0<= 1-i-H)
 (j0:0<= -H+e)
 (P:0<= a)
 (h:0<= a-z)
 (g0:0<= z)
 (k2:0<= 1-z)
 (e8:0<= m)
 (a3:bZAT o g m)
 (E:0<= k+2*i-m)
 (K:0<= -2*d+o)
 (a6:0<= 1+2*d-o)
 (q:bZDN a d o i)
 (b6:0<= g)
 (y:0<= yy)
 (f:0<= -l+2*s-o)
 (D:0<= k+3*i+T)
 (v9:bZBl R e π₀)
 (b9:bZAh T π₀)
 (d8:bZN a i m π₀ e)
 (G:bZm l i m)
 (b3:bZAK a i R m)
 (rowX63:bZG s yy R T g)
 (e6:bZ7 a d o R g i e m)
 (t:bZD4 k a R H l o g)
 (a8:bZq k a R H xr)
 (a4:bZj k a R H xr)
 (a7:bZl l a o R g yr)
 (C:bZAC xr yr)
 (S:bZMu R T v)
 (c8:bZBE k s a d o z i b)
 (W:bZOt k s a d z i)
 (w0:0<= 6*k-3*s+2*a+d+22*i-4*b+5*v)
 (j:bZF2 k l s a d o z i v)
 (c4:0<= 2-rA)
 (h6:0<= -R-T+2*v+rA)
 (U:0<= 2-rD)
 (q1:bZH g)
 (t3:bZMp R T rA)
 (c2:bZAY a z)
 (b8:bZCh k z)
 (u3:0<= -2*k+xr+rD\/0<= -4+2*k-xr-rD)
 (p9:bZP1 g xr rD)
 (ubc:bZC a e i m k z)
 (uCra:0<= -(k)+(-2)\/0<= (k)-(0))
 (uAjw:bZBB xr)
 (ucp:bZDV e o d g)
 (ub3:0<= 1-i)
 (utp:0<= rD)
 (uCrt:bZn s)
 (plusintI:bZBZ i)
 (uCr8:0<= (-4)-(k+T+o-2*d-z)\/0<= (k+T+o-2*d-z)-(-2))
 (uCr9:0<= (-2)-(k+T+o-2*d-z)\/0<= (k+T+o-2*d-z)-(0))
 (uCsA:0<= (0)-(k+T+o-2*d-z)\/0<= (k+T+o-2*d-z)-(2))
 (uCsB:0<= (0)-(k+R+o-2*d-z)\/0<= (k+R+o-2*d-z)-(2))
 (uCsC:0<= -s\/0<= (4)-(R+s-g)\/0<= (R+s-g)-(6)):
 0<=3*k-2*s+1*a+2*d-1*o+9*i+1*H+2*v:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (ebe k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rC rD rE rF rG)
   jFGU
  (jP 42 (bKC 0x1a345c2ad9238306e183610905cecfedee22e0f8ff5882c1a103042014ecfe7a22e0c8eebba11d561562470609c506450e0b8e3a7f033dc45c211bc4ab2248e81b04cc4e0c14483a38ff111480064f66265c2d19c4ab2248e01a8a20cb0e04e1c83638ff7113aa5255c2a01fa11b1510b0a20628c18e74fe09f12e0040b1e100bfaa038c990b2057d966164bb492152504ff6a447a0e39de7d01b2027f9d8c92102fc3a15c691764098212f8127846656788439583471bee3cbca4f598623e0660be4c82c02bec618b0a78948225407f62a099a0739de7a01b004f9d964948017e1d89e242e4c9b1c5b55a3202d1b120444542421823218088818e57d869ceb53c3261a111b87423d62aa225b15120f181813397f6a004d01a27708c3fe0dac749ae2785a1474bf837064e700df41006ef5790e710d62793423916259c9f9daf6902f12ee1405ee37f63c2544189b801422bcb479eb1c6faa1f2e33eca7bacd0fe045683709ca8205c1248b1a450e5fc0ee088810d0148a5c2507dc0d12e08bb204c2093c093c2332b3c421cac1a38df71e5e527acc313f03305c2b55d134740cc550758689b4131c7fb88dd060ea46b85403aee8044ab2248e01a8a20cb0e04e1c83638ff73e4f4e255c2a01fa01b0ab12389820a6587b3a7f48679f40d81ed5744d1d0331541d61a26d04c71fee6983a7b711ae1500e3b) (jP 50 (bKC 0x1c9a3480d95d0864113848c060f85265438781411b8e8e71be777125888023e8363fd4d18310000d4594aca4291081ca71bea6e63b40d682a3dd4a542d1a585d02f5ebd49b0eef844e10ab3002e20b8cec37e01f38ff2734f883ca4e844c063d06c779d6d88f8809c61cffc08217da6c1539fb7627448c45225c71051a219ce37c09268c106a2ba09cbf2d431166f4587ce37e0c783e258da074973274df060080dc2c4704c0b73772b70f80638ff466f22eeed1742e5c3437cabef6682300200de16914074f161e137d4fb86c700c71fe579b45114eed8b6b8a8b8846bd26d61845c98c86f3aff027a115fa06ccfac4d0170c22512614a442b9c8fc32e68009454f41318f7af5eedd89d1231148971c4146886738df0249a314e8aae8272ff01af6348e6dd971dc5f38dfc2d3b92a043d14083c292dcc8980a71abcc6d444fd6e5668ed638de6cfaa9e0c0279d53d5005f86a57956a34209c6ce561c738df631d12711f01f033f85170a4a72a2820915080d172a395f2c414fa25707c9f284a451c082036723e1aca047da06c97b0b456913436230909caa72be2c20abef41011e2a4d096172286341f391f8de5033df40f8fe284a301040c0a723e1938f740c10e37) (jP 50 (jP 53 (wXO 0x5129810c20c72bf10e055f) (jP 26 jGjf (jP 26 (wBn 0x68b4261c88432747e9d7fa) (jP 32 (bKC 0x163b76d9b9b4c305f1c98485c733e5c11c67ca0b22f682353c942f1246112897441a2723e0708a28aae82251c9a41823c5692141c8f810869112d681e4ffa701ed786c5b902195c71f389fb088e533944abd144fa0a937d83daf0d087eb50e39c8ff8161df1b72c1722fb41325f0e186c61430718280824e3a2308a266e5a727e5a964af40ca3ed766e9a02e1859339f0c111399f3e0b23527094527a0991711759268a145061ccf954047da0680f6215) (bKC 0xbb652b1d374d908130485909f8230a610c727fd027c6ae89909152d05ae3debd7a4c51b4ca85fe161b060e3fd85c0a4d389f173b851709dbf1b5940377e04391fc2c4c2c57b9e21707c37205c73bd90470b7544f0494d8e0593a38de6fdc89a822a5f037d62781af0edb78f0d3a23708aa1cc0c963c2473a3e7aba27f832bb81af0b5afc5bbb766d36930971c632304b052e2f871be187181d525e3d7dad8158432e1a34f1722008a209851cf24d0451c5fb03398292344806af40b34182fe2f42c2142811e4048c30859c8fc3460ce35f18a5f40182b20188bed6f5ebd262d31f62f6081a0095057c40449642cce04740d65114c3a1da057e7c559404aa393f32de5892e19df2e2f8e5237e2acab8becf905c4f7ae1080338b8013d839b964f8fd8112251c9f26d1030184b7ee96eb2b00bf886cbe0dcda6182f8e5c242e399f2e08e33e020057b411a9f63b76250bc491844a25d10689c8f81c2202b2ba08947b50c45a7cb6723f0e2c458da0618f6a83768cc43010b0a1428380ab0ee22d1176a04c77024f38fc260c87a39df2184c7313f02a4dc45a22ed20460a65b81279fe08c1486d1cef90c263793c7370315fec62bd7af36a5ddf089c21516009c11711d845c03e72be4e32716293a113018f41a1de7c00709ce7fe2418bed360a9cf06b3614f620904de12061c4a17fa60a6f1c1cdf92c01b09c464353104a093884b70f577827e305e14882417b1e089d0fe15c7958b852e122def5cdebd7bb762690608f15a4850723e0421a006d5a0793f1d1184335450d0d389f282021a2513a07c9f6a97d80612385ee112842e626065e010876ecc781cc743edb00bc333712cb6b1132e212cef5cb1708bd07cb6611cb2544906cf1a56335c20093f13c73bec3d7a0cae2256e1cabe22f41f2d98470ba412a2483678d2b19ae10049f89e39df61e23b8fa0cae2256e202ae4d))))) (bKC 0x393469036c0c0081b04c5983772bb93610c0cf38df5336d168ad682e71d4a5438354068d1758bd7af5ad8dae6e63ea461328461104bc45e72bf604b99c0d0410701da0ae4793dbb1288a4648c23e449e0a2723e1186a75d0401b9690c23911c0b1c8f822380094d036ffb51f9ea2407e3446f21f557131cafa71b1280104e05fa0aca76c3bbe113842acc00b882e33b08f807ce3fc9c53e327107b913018f41b1de3bb018000f84573348761811c7f9f17f19f14e885c0cf40182b241a8bf7366ee84928714f05b54f19713b35be4ec03c71bd78eb8d1727606c04041cad3f041e1f47e6f62288a8bc182e01b87906e1e38ff47121925c5c2e59195cf419c6f258604ff623046040b60da45b0a15a6692238fe2d95c666f9340d00a60d58de083c4165cde31d33212880535d158c0007234e323a5f20a07039665ae06bc348bdb097d80612385ee112a0a418b8042355aa5e0581d0fbdc533712c81705ac452b87f13f76030003e110387323e48bd8170c73bef89f7445c19887b8610f9519fb1c32fc372340e0e078530197533e0284e87f7f11ae29962f971f16970f217e8686444b0410727e1d291740b21e22f111ea4a92948dba0b62001091122e727c7f76dd4cb995b7035e1b41e5450412441a8473be45c20a9fc4ae0ec0e3800a7462148211961371a72c810a7276cfe7021139dd9494546013d96e581ae0200726238beb5a34e84d20c11c452804850727e0798896740f27eba28c4449181b4e4fc3ac33e2af40e01f6068521142cfcb4e57cb104a495e81b7fc549222c2edb395f90e303262be81b7dd6d04a2c0c395f81a20295028f7b46822592c81c10747e8428f740b21f597146b62030e2438d2214e8fd2205f88b83ef3e8c4061c485184421d6f805f88b836efeed551361ae258561864733f82f2626027df410bae40a74097e26335273bf0a82ae0cb9e48b5cd096172410116399f993df40e12ed196443061a24e9fc2aff40b21e4d))))
  (_zz8 (_zz7 e5 c3 M b1 n Q j0) (_zz8 P h g0 k2 e8 a3 E K) (_zz7 a6 q b6 y f D v9) (_zz8 b9 d8 G b3 rowX63 e6 t a8) (_zz7 a4 a7 C S c8 W w0) (_zz8 j c4 h6 U q1 t3 c2 b8) (_zz8 u3 p9 ubc uCra uAjw ucp ub3 utp) (_zz8 uCrt plusintI uCr8 uCr9 uCsA uCsB uCsC bad62))
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r66ea (r:Cell .ea o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .ea k l s a d o i b yy P R H T v):
 0<=3*k-2*s+1*a+2*d-1*o+9*i+1*H+2*v:=by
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
 obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,⟨ng,nh,ni,nj,nk⟩⟩:=he
 subst zd
 refine uDkX (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%4)) (rB:=((xr+uu)%4)) (rC:=((R-T+xr+uu)%4)) (rD:=((xr)%4)) (rE:=((-yy+g)%4)) (rF:=((yr)%4)) (rG:=((-yy+g+xr+yr)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 .clear * - r0;omega
 .clear * - r3;omega
 .clear * - r0;omega
 .clear * - r0;omega
 .clear * - r34;omega
 .clear * - r35;omega
 .clear * - hh;omega
 .clear * - r5;omega
 .clear * - r5;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - r9;omega
 .clear * - r10 r8;omega
 .clear * - r11;omega
 .clear * - r15 r18;omega
 .clear * - r15 r18;omega
 .clear * - r18 r44 r6 r7;omega
 .clear * - r27;omega
 .clear * - r17;omega
 .clear * - r45;omega
 .clear * - r38;omega
 .clear * - r39;omega
 .clear * - r24;omega
 .clear * - r18 r23 r44 r6 r7 r9;omega
 .clear * - r10 r12 r8 r9;omega
 .clear * - r10 r21 r8 r9;omega
 .clear * - r18 r25 r43;omega
 .clear * - r18 r19 r41 r43 r8;omega
 .clear * - r8 tr;omega
 .clear * - ex;omega
 .clear * - ex;omega
 .clear * - ey;omega
 .clear * - tz;omega
 .clear * - ex ey je op we;omega
 .clear * - previous;omega
 .clear * - pc;omega
 .clear * - pd;omega
 .clear * - pe;omega
 .clear * - na nb nc nd ne nf;omega
 .clear * - ex ey je op we;omega
 .clear * - na nb nc nd ne nf;omega
 .clear * - ;omega
 .clear * - na nb nc nd ne nf;omega
 .clear * - ;omega
 .clear * - ex na nb nc nd ne nf;omega
 .clear * - na nb nc nd ne nf r32;omega
 .clear * - na nb nc nd ne nf;omega
 .clear * - r26 r32 r0 r11;omega
 .clear * - r32;omega
 .clear * - r32 r30 na nb nc nd ne nf;omega
 .clear * - r29 r44 r18 r0;omega
 .clear * - r0;omega
 .clear * - ;omega
 .clear * - r32 r30 na nb nc nd ne nf;omega
 .clear * - ;omega
 .clear * - r32 na nb nc nd ne nf ey eu r47;omega
 .clear * - r32 na nb nc nd ne nf ey eu r47;omega
 .clear * - r32 na nb nc nd ne nf ey eu r47;omega
 .clear * - r32 na nb nc nd ne nf ey eu r47;omega
 .clear * - r32 na nb nc nd ne nf ey eu r47;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end ProofsCompanionEa66
