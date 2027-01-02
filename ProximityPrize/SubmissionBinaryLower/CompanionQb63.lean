import ProximityPrize.SubmissionBinaryLower.Z45OuterExteriorJetCap1_6430
import ProximityPrize.SubmissionBinaryLower.TreePack85
import ProximityPrize.SubmissionBinaryLower.Arrays85
import ProximityPrize.SubmissionBinaryLower.Props85
import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option Elab.async false
set_option linter.all false
private abbrev _2 {a b:Prop}(x:a)(y:b):=And.intro x y
private abbrev _q {a b c:Prop}(x:a)(y:b)(z:c):=And.intro x (And.intro y z)
private abbrev _4 {a b c d:Prop}(x:a)(y:b)(z:c)(w:d):=And.intro (And.intro x y) (And.intro z w)
private abbrev _8 {a b c d e f g h:Prop}(x1:a)(x2:b)(x3:c)(x4:d)(x5:e)(x6:f)(x7:g)(x8:h):=And.intro (And.intro (And.intro x1 x2) (And.intro x3 x4)) (And.intro (And.intro x5 x6) (And.intro x7 x8))
private abbrev _6 {a b c d e f g h j k l m n o p q:Prop}(x1:a)(x2:b)(x3:c)(x4:d)(x5:e)(x6:f)(x7:g)(x8:h)(r:j)(s:k)(t:l)(u:m)(v:n)(w:o)(x:p)(y:q):=_2 (_8 x1 x2 x3 x4 x5 x6 x7 x8) (_8 r s t u v w x y)
open ProximityPrize.SubmissionBinaryLower.afJ
open ProximityPrize.SubmissionBinaryLower.ue5
open ProximityPrize.SubmissionBinaryLower.IntSum67.ah6
open ProximityPrize.SubmissionBinaryLower.IntSum67.kB
section ProofsCompanionQb63
section UnitCompanionHaX63
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.KV
open O5
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private lemma mMQ{k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rD rE rF kO:ℤ}
 (d3:0<=i)
 (j:0<=b)
 (x:0<=-i+e)
 (b1:0<=1-e)
 (B:0<=H)
 (N:0<=1-i-H)
 (b5:0<=a)
 (I:0<=a-z)
 (d0:0<=z)
 (b0:0<=1-z)
 (e4:0<=m)
 (d5:sX o g m)
 (C:0<=k+2*i-m)
 (g5:0<=-2*d+o)
 (p:0<=1+2*d-o)
 (D:aab a d o i)
 (E:0<=g)
 (t:0<=yy)
 (q:0<=-l+2*s-o)
 (L:0<=k+3*i+T)
 (A:ajx l i o g m)
 (e5:sR l i m)
 (W:bZ7 a d o R g i e m)
 (c0:Dy k a R H xr)
 (M:tC k a R H xr)
 (c2:AD l a o R g yr)
 (h:tO l a o R g yr)
 (Q:BL a o R T g uu)
 (O:GC a o R T g uu)
 (F:0<=a-o-yy+R-g+zz)
 (c4:DV a o yy R g zz)
 (d4:Pq xr yr)
 (c1:GB xr yr)
 (y:Gp yr uu zz)
 (J:0<=2+yy+v-g)
 (g0:axK k l s a d o z i b yy H v)
 (G:axL k l s a d z i b yy v)
 (U:ayH k s a d z i b yy v)
 (S:0<=2-rA)
 (V:0<=yy+v-g+rA)
 (K:0<=2-rE)
 (f7:abz xr)
 (c8:ak7 yy g)
 (b6:Ms d)
 (m1:0<=3-d\/0<=-4+d)
 (n:a3F yy g rA)
 (P:oS i)
 (w8:c5k l a o g)
 (j5:aJd yy g rA)
 (k7:akm d)
 (u0:c5D k z)
 (v5:c5F k a)
 (n0:0<=-4+yy-R+T-g+2*zz+rA\/0<=-yy+R-T+g-2*zz-rA)
 (p0:dSC yy R T g zz rA)
 (s9:0<=-12+yy-R+T-g+2*zz+rA\/0<=8-yy+R-T+g-2*zz-rA)
 (r:0<=v-g+yy+zz-xr+rE)
 (c:GB g yy)
 (f:0<=-uu-4\/0<=uu):
 0<=k-l+a+2*d-o-z+4*i+4*yy+2*v:=by
 by_contra! u
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.Ci
  (ebd k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rD rE rF kO)
   kqW
  (jP 45 (jP 31 (jD 930449 0x43027bbcc3b807eaa00993b5e95d041c95c4f71d3ddc06e2e07f) (jP 22 (wDU 0x7e73870673e201161c1c1c080c0c7c74ff3b4f43f6) (wJa 0x279e60010733927643060812c4991302674ff9b534136))) (jP 47 (jP 42 (jP 31 (wUk 0x8604bddcda28a909c2bc8aca020384ac89cb8e9fbb91fd0b81ff) (jP 22 (wBy 0x52760411001c75fe05c5ea90f6) (wBl 0xd3922e11401c96c723c6282180001005c89b81b8e8fc10517145eadc86d6))) (jP 20 (wHL 0x308003c14043a5f247534) (jP 31 (wBz 0x2a4bb08445dc200c0f128001e00000ea7d7132994d4) (jP 41 (wCG 0x1725d8848bb8400d09e42c002780001d4fae2c0c9cad4) (jP 32 (wA 0x852840) (jP 33 (jP 43 (wSd 0x14afae6cc08d5cb46514147c1414eb7f8381c8d2014f) (jP 56 (wC 0x854870c22) (jP 22 (jP 52 (wJ2 0x1f37860cc7f13c11ca4810a3c723fb1be4f01d3f094) (wBY 0x424ae50159098acb0443d01023dc4302b108e67e9002e133b3383016f)) (jP 52 (jP 48 (jP 57 (wCg 0x99a1cc784d063243840c9001e0c38df69151e84114) (jP 49 (jP 50 (jP 46 (jD 525202 0x80af1be9c8e26b8a89c8f6dc9095a1d1808ee2c107) (jP 53 (wFf 0x58ebc560814a3a842028e4fe38ac34efb034910414) (jP 51 (wBo 0x446e34c72f090451a191091c0ac159c9ff1f8142bcfc5e8f02bb4014f) (wYh 0xc979454c534244c897c8d8c2c6ce57c9c8b178ff381ff)))) (wG0 0x109dce9718291618705c3e38e6fe07c6514)) (jP 53 (jP 44 (jP 50 (wNu 0x5c9621a28890a69059c9fb92c848b07d2c1f2010814f) (wLR 0x9af1a1cf127085132809518f393ff624e201c386a4e0569c154)) (jP 50 (wBy 0x17a16485041c08e7fc2c17a94) (jP 46 (jP 54 (wAF 0x1379de01616bc6af1560283bbc09f126335c9f80bf395fac50c00007ccac00497c13d4) (wEP 0xb96120a21e0c107808de8e3ff0b1d04f6203ff)) (wCu 0x9671c400473b8e85f8001780239df8063862bbc8704d4)))) (wKn 0x7012fc88943e28a620821b26401f91c7f4f99f023e80ff)))) (wCY 0x15167601e3003c7868488482f1161844c4685011d0f9f0c80154)) (wK 0x2824b5cb4068c8a98bd9671161f5020051f23e41a1a02b610e02a399fd4d6c262eccfc03081014f))))) (wIQ 0x1c88f18278a08e9788f0e1020f))))))) (jD 1053583 0x4b812e77423102180fe4913346731809dcc567478849dc16f)))
  (_6 (_q d3 j x) (_4 b1 B N b5) (_q I d0 b0) (_4 e4 d5 C g5) (_q p D E) (_4 t q L A) (_4 e5 W c0 M) (_4 c2 h Q O) (_q F c4 d4) (_4 c1 y J g0) (_4 G U S V) (_4 K f7 c8 b6) (_q m1 n P) (_4 w8 j5 k7 u0) (_4 v5 n0 p0 s9) (_4 r c f u))
  (by decide+kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w kO:ℤ}
set_option maxHeartbeats 7000000 in
lemma ja2(r:Cell .ha o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)(U:aaj .ha k l s a d o i b yy P R H T v)
 (j:umA .ha false (k+4*H) o l a g yy R T v kO):
 0<=k-l+a+2*d-o-(a%2)+4*i+4*yy+2*v:=by
 have A:=r.data.site
 have r3:=r.bs
 have O:=r.data.leading
 have r6:=r.data.middle
 have r7:=r.data.factor
 have x:=r.data.wronskian
 have S:=r.data.plane
 have n:=r.data.plane_upper
 have B:=r.data.determinant
 have p:=r.data.OU
 have V:=r.data.source
 have q:=r.data.second_source
 have C:=r.data.denominator
 have c:=r.data.second_factor
 have D:=r.data.second_wronskian
 have F:=r.data.polar
 have wa:=r.data.polar_lower
 have wb:=r.data.leading_odd
 have wc:=r.data.quartic
 have wd:=r.data.GW
 have wf:=r.data.second_companion
 have wg:=r.data.parity37
 have E:=r.g0
 have wh:=r.g1
 have wi:=r.node
 have t:=r.par
 have wj:=r.s0
 have u:=r.ke
 have wk:=r.lI
 have G:=r.h0
 have I:=r.hc
 have K:=r.tp
 have wl:=r.ro
 have wm:=r.one
 have L:=r.sharp
 have wn:=r.sharper
 have tr:=r.tr
 have red:=r.red
 have wo:=r.yr
 have hh:=r.hh
 have la:=r.large
 obtain⟨r43,r44,r45,r46,r47,dy⟩:=r.ze rfl
 obtain⟨J,W,je,we,op⟩:=ahE r.raw rfl
 simp only[Tag.FL,VG.DJ] at op
 obtain⟨previous,Ext,old₁,old₂⟩:=U.2 rfl
 obtain⟨pa,pc⟩:=old₁ true
 obtain⟨pb,pd⟩:=old₁ false
 simp only[Tag.FL,score,ufZ,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 have N:=old₂ (by simp[Tag.FL])
 simp only[Tag.FL,uey] at N
 obtain⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have M:=spec.new
 simp only[Tag.extra] at M
 obtain⟨⟨na,nb,nc,nd,ne,nf⟩,⟨ng,nh,ni,nj,nk⟩,nl⟩:=M
 subst zd
 obtain⟨x₀,y₀,u₀,z₀,hx,hy,hu,hz,det⟩:=j
 rw[show x₀=xr by omega,show y₀=yr by omega,show u₀=uu by omega,show z₀=zz by omega] at det
 simp only[ujk,Bool.false_eq_true,if_false,if_true] at det
 obtain⟨a₀,a₁,a₂,a₃⟩:=det
 refine mMQ (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%4)) (rB:=((xr+uu)%4)) (rD:=((R-T+xr+uu)%4)) (rE:=((xr)%4)) (rF:=((yr)%4)) (kO:=kO) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear*-A;omega
 ·clear*-r3;omega
 ·clear*-A;omega
 ·clear*-A;omega
 ·clear*-G;omega
 ·clear*-I;omega
 ·clear*-O;omega
 ·clear*-O;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-S;omega
 ·clear*-n x;omega
 ·clear*-B;omega
 ·clear*-q c;omega
 ·clear*-q c;omega
 ·clear*-c r44 r6 r7;omega
 ·clear*-E;omega
 ·clear*-C;omega
 ·clear*-r45;omega
 ·clear*-K;omega
 ·clear*-p x;omega
 ·clear*-n p x S;omega
 ·clear*-c D L r43 x;omega
 ·clear*-ex;omega
 ·clear*-ex;omega
 ·clear*-ey;omega
 ·clear*-ey;omega
 ·clear*-eu;omega
 ·clear*-eu;omega
 ·clear*-ez;omega
 ·clear*-ez;omega
 ·clear*-ty;omega
 ·clear*-tz;omega
 ·clear*-tw;omega
 ·clear*-ex ey je op we;omega
 ·clear*-pa;omega
 ·clear*-pc;omega
 ·clear*-N;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-ex ey je op we;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je op we;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-;omega
 ·clear*-eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-;omega
 ·clear*-eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear*-eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-u t na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear*-red;omega
 ·clear*-u t na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.KV
end UnitCompanionHaX63
section UnitCompanionPb63
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.KV
open O5
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private lemma mLX{k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (u:0<=b)
 (I:0<=-i+e)
 (A:0<=1-i-H)
 (P:0<=a)
 (h4:0<=a-z)
 (E:0<=m)
 (x:0<=k+2*i-m)
 (V:0<=-2*d+o)
 (J:0<=1+2*d-o)
 (h:aab a d o i)
 (M:0<=-l+2*s-o)
 (h6:0<=-d+o-z+i)
 (G:CJ a i R m)
 (q:auw k a R H l o g)
 (B:AD l a o R g yr)
 (y:BL a o R T g uu)
 (h9:DV a o yy R g zz)
 (N:agg uu zz yr)
 (j:0<=1-R-T+v)
 (K:afe k s a d o z i b)
 (L:0<=1-rA)
 (C:alD R T v rA)
 (D:Ms d)
 (w:aTN a o R rA)
 (n:a3H k a d o i T v)
 (r:aqx e o d g)
 (p:0<=1-i)
 (t:Rt s)
 (c:0<=-g\/0<=-yy):
 0<=k+a-d+2*o-z+4*i-2*T+2*v:=by
 by_contra! f
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.Ci
  (ebX k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA)
   kqX
  (jP 23 (jD 525706 0xa870d950023102800067b3ef7) (jP 22 (jP 25 (wSS 0x5021e7e2c0b7) (jP 25 (wHL 0x23d480c1202013d5f61b7) (jP 28 (wA 0x832838) (jP 27 (jP 17 (jD 263054 0xa08410150b8f3f10404008f) (jP 13 (wI3 0x749851a03c273007863cbf831a0c5318d) (jD 660621 0x3d401e11980580e79be1860a60d))) (jD 787339 0x392b1d20009ef8959ac13c9d36e8800b7))))) (wKN 0xf4821003dbf836)))
  (_6 u (_2 I A) (_2 P h4) (_2 E x) (_2 V J) (_2 h M) (_2 h6 G) (_2 q B) y (_2 h9 N) (_2 j K) (_2 L C) (_2 D w) (_2 n r) (_2 p t) (_2 c f))
  (by decide+kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w kO:ℤ}
set_option maxHeartbeats 7000000 in
lemma jTn(r:Cell .pb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)(K:aaj .pb k l s a d o i b yy P R H T v):
 0<=k+a-d+2*o-(a%2)+4*i-2*T+2*v:=by
 have c:=ch5 r K
 simp only[grade] at c
 have p:=r.data.site
 have r3:=r.bs
 have E:=r.data.leading
 have L:=r.data.middle
 have M:=r.data.factor
 have N:=r.data.wronskian
 have O:=r.data.plane
 have q:=r.data.plane_upper
 have t:=r.data.determinant
 have U:=r.data.OU
 have u:=r.data.source
 have n:=r.data.second_source
 have V:=r.data.denominator
 have j:=r.data.second_factor
 have F:=r.data.second_wronskian
 have wa:=r.data.polar
 have x:=r.data.polar_lower
 have wb:=r.data.leading_odd
 have wc:=r.data.quartic
 have wd:=r.data.GW
 have wf:=r.data.second_companion
 have wg:=r.data.parity37
 have wh:=r.g0
 have wi:=r.g1
 have A:=r.node
 have B:=r.par
 have wj:=r.s0
 have C:=r.ke
 have wk:=r.lI
 have wl:=r.h0
 have D:=r.hc
 have wm:=r.tp
 have wn:=r.ro
 have wo:=r.one
 have wp:=r.sharp
 have wq:=r.sharper
 have tr:=r.tr
 have red:=r.red
 have wr:=r.yr
 have hh:=r.hh
 have la:=r.large
 obtain⟨r43,r44,r45,r46,r47,dy⟩:=r.ze rfl
 obtain⟨J,W,je,we,op⟩:=ahE r.raw rfl
 simp only[Tag.FL,VG.DJ] at op
 obtain⟨previous,Ext,old₁,old₂⟩:=K.2 rfl
 obtain⟨pb,pc⟩:=old₁ true
 obtain⟨pa,pd⟩:=old₁ false
 simp only[Tag.FL,score,ufZ,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 have S:=old₂ (by simp[Tag.FL])
 simp only[Tag.FL,uey] at S
 obtain⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have G:=spec.new
 simp only[Tag.extra] at G
 have I:=G
 subst zd
 refine mLX (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R+T)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear*-r3;omega
 ·clear*-p;omega
 ·clear*-D;omega
 ·clear*-E;omega
 ·clear*-E;omega
 ·clear*-O;omega
 ·clear*-t;omega
 ·clear*-n j;omega
 ·clear*-n j;omega
 ·clear*-j r44 L M;omega
 ·clear*-r45;omega
 ·clear*-p u n j r44 E L M;omega
 ·clear*-q x N O;omega
 ·clear*-N tr;omega
 ·clear*-ey;omega
 ·clear*-eu;omega
 ·clear*-ez;omega
 ·clear*-tv;omega
 ·clear*-ex ey je op we;omega
 ·clear*-previous;omega
 ·clear*-;omega
 ·clear*-ex ey je op we;omega
 ·clear*-;omega
 ·clear*-eu I;omega
 ·clear*-c;omega
 ·clear*-A r44 j p;omega
 ·clear*-p;omega
 ·clear*-C B I;omega
 ·clear*-red;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.KV
end UnitCompanionPb63
section UnitCompanionQa63
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.KV
open O5
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private lemma mLY{k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz rA rB rC rD:ℤ}
 (I:0<=-i+e)
 (L:0<=1-e)
 (B:0<=1-i-H)
 (G:0<=a)
 (D:0<=z)
 (h0:0<=m)
 (E:0<=-2*d+o)
 (h:aab a d o i)
 (M:0<=g)
 (u:0<=-l+2*s-o)
 (S:Go R e π₀)
 (C:Ip a i m π₀ e)
 (p:auw k a R H l o g)
 (d1:afe k s a d o z i b)
 (K:0<=rC)
 (A:0<=1-rC)
 (J:bpj k z rC)
 (f:0<=2*k+d+z+7*i-2*b+2*T)
 (q:Ha a e i m k z)
 (n:0<=1-i)
 (t:0<=1-b)
 (r:EZ b i)
 (y:tZ T π₀)
 (x:a0E m k i b)
 (c:cjN b a k i m)
 (v:0<=-a\/0<=a-2\/0<=z-1):
 0<=k-d+o+2*z+3*i-2*b+T:=by
 by_contra! j
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.Ci
  (eba k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz rA rB rC rD)
   kqY
  (jP 24 eWi (jP 24 (jD 525704 0x399026900206c007abef8) (jP 21 (jD 525704 0x399026900206c007b7ef5) (jP 24 (jP 25 (wA 0x832830) (jP 25 (jP 11 (jP 16 (jP 12 (jP 23 (wPz 0xc2a721e6e14b060005f) (wIV 0xe613cdee000b0f9ecf7b1d0b)) gra) (jP 23 (wVy 0xcc0f5ec001eef23d1a0b) (wOg 0x3b0dd7c00b9ecf1794005f))) (jP 23 (jP 16 (jP 12 (wHp 0x18c09f3880013c5f144f37a2338bf1809b) gra) (wSY 0x1b07df80141e6e0b3e38005f)) (wSb 0x3982f8003e61e6f05ecb))) (jD 525704 0x395c081348010f67ec018))) (jP 16 (wQl 0x474813d7f1d0) (jP 11 (wOg 0x3b0fd7c00b9ebf2794005f) (jP 18 (jP 25 (wRH 0xcc17d7e004879fc7558e8005f) (jP 25 (wSb 0x3983f8003e61e6f01f0b) (wSb 0x3983f80001ebff07518b))) (jP 18 (wSY 0x1b07df8008207abf4cb8005f) (jP 18 (wHl 0x6607e0002c00a3d7e89b0b) (wA5 0xcf3fcb2))))))))))
  (_6 I (_2 L B) G (_2 D h0) E (_2 h M) (_2 u S) (_2 C p) d1 (_2 K A) (_2 J f) (_2 q n) t (_2 r y) (_2 x c) (_2 v j))
  (by decide+kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w kO:ℤ}
set_option maxHeartbeats 7000000 in
lemma jTo(r:Cell .qa o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)(K:aaj .qa k l s a d o i b yy P R H T v):
 0<=k-d+o+2*(a%2)+3*i-2*b+T:=by
 have c:=dHY r K
 have j:=r.data.site
 have t:=r.bs
 have L:=r.data.leading
 have M:=r.data.middle
 have N:=r.data.factor
 have r8:=r.data.wronskian
 have O:=r.data.plane
 have S:=r.data.plane_upper
 have n:=r.data.determinant
 have U:=r.data.OU
 have V:=r.data.source
 have u:=r.data.second_source
 have F:=r.data.denominator
 have p:=r.data.second_factor
 have wa:=r.data.second_wronskian
 have wb:=r.data.polar
 have wc:=r.data.polar_lower
 have wd:=r.data.leading_odd
 have x:=r.data.quartic
 have A:=r.data.GW
 have wf:=r.data.second_companion
 have B:=r.data.parity37
 have C:=r.g0
 have wg:=r.g1
 have wh:=r.node
 have wi:=r.par
 have wj:=r.s0
 have D:=r.ke
 have q:=r.lI
 have wk:=r.h0
 have E:=r.hc
 have wl:=r.tp
 have G:=r.ro
 have wm:=r.one
 have wn:=r.sharp
 have wo:=r.sharper
 have tr:=r.tr
 have red:=r.red
 have wp:=r.yr
 have hh:=r.hh
 have la:=r.large
 obtain⟨r43,r44,r45,r46,r47,dy⟩:=r.ze rfl
 obtain⟨J,W,je,we,op⟩:=ahE r.raw rfl
 simp only[Tag.FL,VG.DJ] at op
 obtain⟨previous,Ext,old₁,old₂⟩:=K.2 rfl
 obtain⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have I:=spec.new
 simp only[Tag.extra] at I
 obtain⟨na,nb,⟨nc,nd,ne,nf,ng⟩⟩:=I
 subst zd
 refine mLY (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%2)) (rB:=((xr+uu)%2)) (rC:=((xr)%2)) (rD:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear*-j;omega
 ·clear*-j;omega
 ·clear*-E;omega
 ·clear*-L;omega
 ·clear*-;omega
 ·clear*-O;omega
 ·clear*-u p;omega
 ·clear*-p r44 M N;omega
 ·clear*-C;omega
 ·clear*-r45;omega
 ·clear*-G;omega
 ·clear*-p x r44 M N O;omega
 ·clear*-r8 tr;omega
 ·clear*-previous;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-ex;omega
 ·clear*-c;omega
 ·clear*-B D j n;omega
 ·clear*-j;omega
 ·clear*-t j;omega
 ·clear*-t j;omega
 ·clear*-A;omega
 ·clear*-q t j n;omega
 ·clear*-q j t L n;omega
 ·clear*-;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.KV
end UnitCompanionQa63
section UnitCompanionQb63
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.KV
open O5
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private lemma mLZ{k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rB rC:ℤ}
 (f:0<=i-b)
 (y:0<=-i+e)
 (P:0<=1-e)
 (t:0<=1-i-H)
 (S:0<=1-z)
 (E:0<=m)
 (C:sX o g m)
 (L:0<=1+2*d-o)
 (w:0<=g)
 (x:0<=yy)
 (j:0<=-l+2*s-o)
 (A:0<=k+3*i+T)
 (Q:tZ T π₀)
 (M:a6S a i π₀ e m d o)
 (r:sR l i m)
 (U:CJ a i R m)
 (B:aj6 b a k i m)
 (n:NP b m k i)
 (N:auw k a R H l o g)
 (K:tC k a R H xr)
 (G:AD l a o R g yr)
 (h:DV a o yy R g zz)
 (d2:0<=1+yy+v-g)
 (I:Pa yy v g xr yr zz)
 (J:0<=k-2*s+a+2*d-z+6*i-2*b+4*yy+2*v)
 (c:0<=7*k-4*l-2*s+2*a+4*d-3*o+25*i-3*b+4*yy+2*v)
 (O:ajh k)
 (D:bZAY a z)
 (q:0<=2*k-2*l-a+2*o+10*i-3*b+4*yy-2*R+2*v)
 (u:0<=b-2\/0<=-b\/0<=a-2\/0<=-a\/0<=k+1\/0<=-k-3\/0<=R):
 0<=2*k-l+a+2*d-o-z+9*i-3*b+4*yy+T+2*v:=by
 by_contra! p
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.Ci
  (ebY k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rB rC)
   kqZ
  (jP 29 (jD 388 0x3c503b) (jP 17 (wIB 0x2b007e3f1) (jP 29 (wIB 0x2b007b3fd) (jP 16 (wIB 0x2b007e7f0) (jP 17 (jP 26 (jP 29 (jP 27 (wC 0x836c0883a) (wYT 0xa02cb04161a00b01f18614f2742808e008f)) (jP 16 (jP 29 (wA 0x82083a) (jP 29 (wA 0x83483a) (jP 29 (jD 394131 0x280b2c10586802c048718614f17a02f808087) (jP 18 (wA7 0x197660cd8b3c5fc41c0b0) (jD 799375 0xc6a001be00a722c278821e3cbcac03e4d2a043))))) (jD 132485 0x1413cdf250))) (jP 27 (jP 13 (wV8 0x1158d80908a8713c9e01f0d) (jP 13 (jD 525450 0x42c58020440041e5f38330d) (wEd 0x3b14798e6050230cc30800259fe793d02f059cd))) (wKc 0xd48b704c0830605b9e4f2061011f))) (jP 13 (wNp 0x3aa89b8088a8181808b008a82859eef931d) (jP 13 (wMC 0x1af60ef0619eefccd) (wJ6 0x17a78c30c104c08613c6202381ea73dddb7006f))))))))
  (_6 f (_2 y P) (_2 t S) (_2 E C) (_2 L w) (_2 x j) (_2 A Q) (_2 M r) (_2 U B) (_2 n N) (_2 K G) (_2 h d2) (_2 I J) (_2 c O) (_2 D q) (_2 u p))
  (by decide+kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w kO:ℤ}
set_option maxHeartbeats 7000000 in
lemma jTp(r:Cell .qb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)(S:aaj .qb k l s a d o i b yy P R H T v):
 0<=2*k-l+a+2*d-o-(a%2)+9*i-3*b+4*yy+T+2*v:=by
 have c:=dNU r S
 simp only[grade] at c
 have q:=r.data.site
 have G:=r.bs
 have r5:=r.data.leading
 have r6:=r.data.middle
 have r7:=r.data.factor
 have t:=r.data.wronskian
 have N:=r.data.plane
 have j:=r.data.plane_upper
 have U:=r.data.determinant
 have u:=r.data.OU
 have V:=r.data.source
 have x:=r.data.second_source
 have A:=r.data.denominator
 have n:=r.data.second_factor
 have F:=r.data.second_wronskian
 have wa:=r.data.polar
 have B:=r.data.polar_lower
 have wb:=r.data.leading_odd
 have C:=r.data.quartic
 have D:=r.data.GW
 have wc:=r.data.second_companion
 have wd:=r.data.parity37
 have E:=r.g0
 have wf:=r.g1
 have wg:=r.node
 have wh:=r.par
 have wi:=r.s0
 have I:=r.ke
 have p:=r.lI
 have wj:=r.h0
 have K:=r.hc
 have L:=r.tp
 have wk:=r.ro
 have M:=r.one
 have wl:=r.sharp
 have wm:=r.sharper
 have tr:=r.tr
 have red:=r.red
 have wn:=r.yr
 have hh:=r.hh
 have la:=r.large
 obtain⟨r43,r44,r45,r46,r47,dy⟩:=r.ze rfl
 obtain⟨J,W,je,we,op⟩:=ahE r.raw rfl
 simp only[Tag.FL,VG.DJ] at op
 obtain⟨previous,Ext,old₁,old₂⟩:=S.2 rfl
 obtain⟨pa,pc⟩:=old₁ true
 obtain⟨pb,pd⟩:=old₁ false
 simp only[Tag.FL,score,ufZ,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 obtain⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have O:=spec.new
 simp only[Tag.extra] at O
 obtain⟨na,nb,⟨nc,nd⟩⟩:=O
 subst zd
 refine mLZ (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rB:=((xr)%2)) (rC:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear*-G;omega
 ·clear*-q;omega
 ·clear*-q;omega
 ·clear*-K;omega
 ·clear*-;omega
 ·clear*-N;omega
 ·clear*-j t;omega
 ·clear*-x n;omega
 ·clear*-E;omega
 ·clear*-A;omega
 ·clear*-r45;omega
 ·clear*-L;omega
 ·clear*-D;omega
 ·clear*-n C r44 r7;omega
 ·clear*-j u t N;omega
 ·clear*-j B t N;omega
 ·clear*-q G p r5;omega
 ·clear*-q G p;omega
 ·clear*-t tr;omega
 ·clear*-ex;omega
 ·clear*-ey;omega
 ·clear*-ez;omega
 ·clear*-ex ey je op we;omega
 ·clear*-nd;omega
 ·clear*-pa;omega
 ·clear*-pb;omega
 ·clear*-I;omega
 ·clear*-;omega
 ·clear*-c;omega
 ·clear*-M;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.KV
end UnitCompanionQb63
end ProofsCompanionQb63
section ProofsCompanionHb63
section UnitCompanionHaU63
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.KV
open O5
set_option maxRecDepth 19000
private def lF:=IZ jP (fun i=>[grb,kDb,jGkE,jPO,jPP,jPQ,gT1,jPR,jPS].getD i grb) (fun i=>[(wBF),(wCk),(wPE),(wKc),(wEx),(wIU),(wEa),(wC),(wJZ),(wE6),(wFP),(wK1),(wAk),(wA5),(wIB),(wJC),(wSq),(wW),(wGy),(wNc),(wLJ),(wDD),(wUX),(wA),(wC1),(wCF),(wLH),((fun t=>jD (t%268435456) (t >>> 28))),(wHO),(wYT),(wDc),(wNA),(wFL),(wDU),(wLk),(wG0),(wHn),(wBg),(wQY),(wNp),(wEc),(wBC),(wEN),(wAo)].getD i (wBF)) (wBF) 6 4 6
set_option maxHeartbeats 140000000 in
private lemma mMP{k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rD rE rF kO restU restX restZ:ℤ}
 (d3:0<=i)
 (F0:0<=i-b)
 (x:0<=-i+e)
 (b1:0<=1-e)
 (B:0<=H)
 (N:0<=1-i-H)
 (b5:0<=a)
 (I:0<=a-z)
 (d0:0<=z)
 (b0:0<=1-z)
 (e4:0<=m)
 (d5:sX o g m)
 (C:0<=k+2*i-m)
 (g5:0<=-2*d+o)
 (p:0<=1+2*d-o)
 (a2:aab a d o i)
 (E:0<=g)
 (t:0<=yy)
 (q:0<=-l+2*s-o)
 (L:0<=k+3*i+T)
 (e5:sR l i m)
 (W:bZ7 a d o R g i e m)
 (c0:Dy k a R H xr)
 (M:tC k a R H xr)
 (h:tO l a o R g yr)
 (Q:BL a o R T g uu)
 (a5:GC a o R T g uu)
 (F:0<=a-o-yy+R-g+zz)
 (d4:Pq xr yr)
 (c1:GB xr yr)
 (y:Gp yr uu zz)
 (g7:afe k s a d o z i b)
 (l9:0<=rB)
 (h9:0<=2-rB)
 (t3:0<=rB-rD)
 (n1:0<=-rB+rD)
 (b6:Ms d)
 (u:anU R T)
 (b4:ak6 k z)
 (e3:aOk k z)
 (V:Ha a e i m k z)
 (we:Gk e g o d)
 (K:aj7 k)
 (wd:aqx e o d g)
 (S:eU3 zz restZ g yy)
 (O:0<=-(uu-restU+(2)*(R-T))+(-4)\/0<=(uu-restU+(2)*(R-T))-(0))
 (P:0<=-(uu-restU+(2)*(R-T))+(0)\/0<=(uu-restU+(2)*(R-T))-(4))
 (U:0<=1-i)
 (wb:0<=1-b)
 (wa:EZ b i)
 (c:bZo b m k i)
 (wg:dSs xr rB restU)
 (wf:0<=(-4)-(R-1*T+uu-1*restU)\/0<=(R-1*T+uu-1*restU)-(0))
 (wc:0<=(0)-(-1*R+T-1*xr+2*yr-1*uu+rD)\/0<=(-1*R+T-1*xr+2*yr-1*uu+rD)-(4))
 (f:0<=2-restU)
 (j:0<=2-restX)
 (n:0<=2-restZ)
 (r:ab4 d)
 (A:GB g yy)
 (D:0<=2*kO+restU)
 (G:0<=2*kO+uu-xr+restX\/0<=2*kO+uu-zz+restZ):
 0<=2*k-2*l+a-z+10*i-b+4*kO:=by
 by_contra! J
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.Ci
  (ebg k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rD rE rF kO restU restX restZ)
   kq0
  (jP 39 (wBF 0xc18a08213982945e) (jP 46 (lF 0x199d5879a156255e06b94780b3faf0a7e6a428c8685dc3ebca1383df4a033e6a3ee4c1edce5f53f051e053fd78d0703bc5757c92e98580998381010484801c009cbfbabf046a7d1d6275e06bb380da9d784103323e122f26e0a677839e79e7660a2e72fe57867482f01fe0bc39381de2827fc2b51ce2b7f02be9e00b3738a37c2b414e41a13b8c07c110c7f48a02a1329fb4a81f7ce1fad803f46f8a7b1cc037d6c07b8c297262a783bea9e008b3e098b3069c190260a4040120223bc04b387f4f3cf813e89fe1091ef1254680af68fa20577383203e6013399db500de98a03bc2d43b884a5b1d80af5a6c660502ad39a051047731074733ad123b00de91080e70e8ff53d9fa838049dd53d9faf40837b8784dad438176474fc05e7760761b0a9af80506f8b8081caff82e2e9cdfc1a19ec12cc0bf79d8abf81e630f6258226a0b2262c00469caef3979e26603fa666db039c432fb117c7823dc05014306007011d2f9dc7f04257784cc83885f3030631f22e2408ce8fd1cd3a097c08c9f6a462ad5860f11de5a0e2223839158e7fd8582ec8014caff82807d2a42f250ac91e6c0b0804f17c4f40c4538fff9ca229c47a843c0b48f807129440113105d05d0b101329602d05de72bf175e20fe0cfd9db81b89e14a18b010091fc2b4316020123fa54ab56922e4012250303a5f02a14201a57e0746e2835ab0bca0a91f9a05248bc4e44081ccff9c842733df82417e01c5b044c41741742c404ca580b41779cafc5cea07883f833f676e06e27049043e40a5ac28f9d0f064f937607bc1e0f91694073b062988c35e1f0445d11d2e5b147d2340738561720b117e3e063de0a050603082011d2ff180fde0981e3d) (lF 0x333a78c07ff88d23e6162803a3e01ffc381de00c271e1337fc4a7163a2a75d18c90c80a793e09013831126054073387f770f7b5ddaee04f3a550e2bf4a96049e8e3bc00e7c0f387ef1febcb53c33bc0af84d57313b9c0e090d05c36070002c76071c3ff4af1f218dd50b29f428506049e8e360b808c181e70fde3fd79e978677815f0a28ec12789931880db9879c3f71fd7270797037702be144fe176c459818e29acc62249923d82cda22e8be232c0099387d66656053e2d382603bc409bc82117e2e1a0512837858a4102a020e1fe9f47e2afe0a65f93264223f1c4231158581c6201108e27d52a513f95403d0a64fa40879090ee241039dc5015e53824e014271812b7c47e38604483e17079804727f242c7f2bf8228fe3043200cbfa9ecfd41c024ee744ee06f8d49e1264127a48845c3113ad40be7479dc0479fe6384f81de1d45d254ec8c98130e136b24082f88904387f4d0889f581742c87aa7b3f5e8106f9593264a1428539ff9340110799e1e32e0d1e2153702dc2d6e5087a49a9a5b91a06e4ca7a3c0f1c3edc0470a033830af592840e7115fef1954c25084c1814821d8fe41598177bbc13cc0d7d2c19c80c82203afe5ec0f70040391095bf0f8788bb31e32abc8d940d7e9b039e483412914763a247dc0f708dde8061223c3c078c805ea282289a0a074be795a09a77fc1639de4f3035f4b06720320880e6f8067f607b80201c884edf20d23e10119055a01220039bfa32f7e07c6ef1198e0da8a47881082560b1008eafc5a1780d35c40ac9b8b02c28535a44f3a3f83438307787702567cafd48092ab051d3f8193b3bf032c7c608640197ef094cce067a641a984c929309a1081510019d1e12399d389808f3e9c0f70e16e55)))
  (_6 (_q d3 F0 x) (_4 b1 B N b5) (_4 I d0 b0 e4) (_4 d5 C g5 p) (_4 a2 E t q) (_4 L e5 W c0) (_4 M h Q a5) (_4 F d4 c1 y) (_q g7 l9 h9) (_4 t3 n1 b6 u) (_4 b4 e3 V we) (_4 K wd S O) (_4 P U wb wa) (_4 c wg wf wc) (_4 f j n r) (_4 A D G J))
  (by decide+kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w kO:ℤ}
set_option maxHeartbeats 7000000 in
lemma ja1(r:Cell .ha o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)(pr:aaj .ha k l s a d o i b yy P R H T v)
 (t:umA .ha true (k+4*H) o l a g yy R T v kO):
 0<=2*k-2*l+a-(a%2)+10*i-b+4*kO:=by
 have p:=r.data.site
 have B:=r.bs
 have S:=r.data.leading
 have r6:=r.data.middle
 have r7:=r.data.factor
 have U:=r.data.wronskian
 have F:=r.data.plane
 have u:=r.data.plane_upper
 have q:=r.data.determinant
 have C:=r.data.OU
 have wa:=r.data.source
 have x:=r.data.second_source
 have D:=r.data.denominator
 have n:=r.data.second_factor
 have E:=r.data.second_wronskian
 have wb:=r.data.polar
 have wc:=r.data.polar_lower
 have wd:=r.data.leading_odd
 have wf:=r.data.quartic
 have wg:=r.data.GW
 have wh:=r.data.second_companion
 have G:=r.data.parity37
 have I:=r.g0
 have wi:=r.g1
 have A:=r.node
 have j:=r.par
 have wj:=r.s0
 have c:=r.ke
 have K:=r.lI
 have L:=r.h0
 have M:=r.hc
 have N:=r.tp
 have wk:=r.ro
 have wl:=r.one
 have O:=r.sharp
 have wm:=r.sharper
 have tr:=r.tr
 have red:=r.red
 have wn:=r.yr
 have hh:=r.hh
 have la:=r.large
 obtain⟨r43,r44,r45,r46,r47,dy⟩:=r.ze rfl
 obtain⟨J,W,je,we,op⟩:=ahE r.raw rfl
 simp only[Tag.FL,VG.DJ] at op
 obtain⟨previous,Ext,old₁,old₂⟩:=pr.2 rfl
 obtain⟨pa,pc⟩:=old₁ true
 obtain⟨pb,pd⟩:=old₁ false
 simp only[Tag.FL,score,ufZ,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 have pe:=old₂ (by simp[Tag.FL])
 simp only[Tag.FL,uey] at pe
 obtain⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have V:=spec.new
 simp only[Tag.extra] at V
 obtain⟨⟨na,nb,nc,nd,ne,nf⟩,⟨ng,nh,ni,nj,nk⟩,nl⟩:=V
 subst zd
 obtain⟨x₀,y₀,u₀,z₀,hx,hy,hu,hz,det⟩:=t
 rw[show x₀=xr by omega,show y₀=yr by omega,show u₀=uu by omega,show z₀=zz by omega] at det
 simp only[ujk,Bool.false_eq_true,if_false,if_true] at det
 obtain⟨a₀,a₁,a₂⟩:=det
 refine mMP (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%4)) (rB:=((xr+uu)%4)) (rD:=((R-T+xr+uu)%4)) (rE:=((xr)%4)) (rF:=((yr)%4)) (kO:=kO) (restU:=((uu)%4)) (restX:=((xr)%4)) (restZ:=((zz)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear*-p;omega
 ·clear*-B;omega
 ·clear*-p;omega
 ·clear*-p;omega
 ·clear*-L;omega
 ·clear*-M;omega
 ·clear*-S;omega
 ·clear*-S;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-F;omega
 ·clear*-u U;omega
 ·clear*-q;omega
 ·clear*-x n;omega
 ·clear*-x n;omega
 ·clear*-n r44 r6 r7;omega
 ·clear*-I;omega
 ·clear*-D;omega
 ·clear*-r45;omega
 ·clear*-N;omega
 ·clear*-u C U F;omega
 ·clear*-n E O r43 U;omega
 ·clear*-ex;omega
 ·clear*-ex;omega
 ·clear*-ey;omega
 ·clear*-eu;omega
 ·clear*-eu;omega
 ·clear*-ez;omega
 ·clear*-ty;omega
 ·clear*-tz;omega
 ·clear*-tw;omega
 ·clear*-previous;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-;omega
 ·clear*-ex ey je op we;omega
 ·clear*-eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear*-eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear*-G c p q;omega
 ·clear*-A r44 n p;omega
 ·clear*-c;omega
 ·clear*-A r44 n p;omega
 ·clear*-c j na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
 ·clear*-c j na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
 ·clear*-c j na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
 ·clear*-p;omega
 ·clear*-B p;omega
 ·clear*-B p;omega
 ·clear*-K p B S q;omega
 ·clear*-c j na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
 ·clear*-c j na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
 ·clear*-c j na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
 ·clear*-c j na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
 ·clear*-c j na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
 ·clear*-c j na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
 ·clear*-;omega
 ·clear*-red;omega
 ·clear*-c j na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
 ·clear*-c j na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.KV
end UnitCompanionHaU63
section UnitCompanionHb63
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.KV
open O5
set_option maxRecDepth 19000
private def RJ:=IZ jP (fun i=>[grc,kDc,jPT,kBb,kBc,kR5,jPU,grd,jPV,jPW].getD i grc) (fun i=>[(wAg),(wCk),(wIU),(wA5),(wV2),((fun t=>jD (t%268435456) (t >>> 28))),(wYx),(wLk),(wWO),(wFu),(wEp),(wJF),(wE6),(wDB),(wJx),(wHf),(wTH)].getD i (wAg)) (wAg) 6 4 5
set_option maxHeartbeats 140000000 in
private lemma mMR{k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA rB rC:ℤ}
 (q:0<=-i+e)
 (K:0<=H)
 (p:0<=a-z)
 (J:0<=1-z)
 (c6:sX o g m)
 (L:0<=k+2*i-m)
 (f6:0<=k+2*i)
 (d4:0<=-2*d+o)
 (A:0<=1+2*d-o)
 (U:aab a d o i)
 (V:0<=g)
 (x:0<=yy)
 (O:GB g yy)
 (t:0<=-l+2*s-o)
 (e2:0<=-d+o-z+i)
 (d0:0<=k+3*i+T)
 (M:ajx l i o g m)
 (I:sR l i m)
 (C:aj4 o g m a i R)
 (n:AU s yy R T g)
 (N:bZ7 a d o R g i e m)
 (S:Dy k a R H xr)
 (Q:tC k a R H xr)
 (c4:BL a o R T g uu)
 (W:GC a o R T g uu)
 (P:0<=a-o-yy+R-g+zz)
 (E:DV a o yy R g zz)
 (D:0<=2+yy+v-g)
 (f9:afe k s a d o z i b)
 (d9:axK k l s a d o z i b yy H v)
 (F:axL k l s a d z i b yy v)
 (g3:0<=2-rA)
 (d5:0<=yy+v-g+rA)
 (l6:0<=rB)
 (h3:0<=2-rB)
 (f5:aMg k z)
 (e5:bv5 uu rB)
 (k5:bZAY zz rA)
 (g2:bZAY k xr)
 (d3:bT7 yy g rA)
 (h:0<=2*k-l-s+a-2*z+8*i-2*b+2*yy+v)
 (u:Ha a e i m k z)
 (G:Gk e g o d)
 (B:aqx e o d g)
 (r:Mh d)
 (y:eU4 v xr rB)
 (w:0<=(0)-(R-1*T+xr+uu)\/0<=(R-1*T+xr+uu)-(4))
 (c:0<=b)
 (f:0<=i):
 0<=2*k-l-s+a-3*z+9*i+2*yy+H+v:=by
 by_contra! j
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.Ci
  (ebZ k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA rB rC)
   kq1
  (jP 35 (wAg 0x20e3308160a777f23) (jP 39 (RJ 0x8125a4c9a47e07f07316c8c44f121cbc2be31709a83011e0270279d3fd213e09e04390769f32952a48a8a950b83583a1c887d10eb0702fbadfcb050aa301610f802a47145c1f41d0e443658fe83817dd6fe882a8aa301610f802b4784d503d18e3007fd78c6b195a7156bbedc9d113a335d3fb3d1af5603fe827c0da33041e018682c2497c2a15c131fc89017c486063781363626f4a44792c9d3e662093007f258b809f0e8fc72403f7c288066f88e7549a4f1d9df027f0ca010c028ca40302f74c4cb14a95246a5464551106906432d2c7bc180a2ea7f419a0a34809085c0141bc05e08845b078871d4fe8380ca504045000413068505e6d4a8c8a0bc3709f614f11b067c398eee9fe056b2826fc48efc0040a888625ea15a54a92352a122941b04847e341f43575bfa82b4c102500404e6d4a848a0a678ffa60103e402404f7013c44e310c07004083b3f7a00560128b9c0dc04fa08069a015c683a04030ecfe87528804c1e45) (RJ 0x2049725289962952a489a2305c9480efa7514009e2e61603bf74d44e3599e18c3a5e2e6aaae674e04bce493d29c08380a41898a45e69cb0252c02d3b96185838182723900c3ad064bc0b41d3fc0c168855307960075154821307968098ff260d9e0a27770a4091c2e23c712e8950c1c80c22e97f1c19c64ee04d798bf12f40024cc242497aa59c1834189d59c7403f8358328f7ccd26436d438c434ddd2feb1a9387f435d848c88b3c0024ac262797dc671c087f4d6259c9db78e74440deea7cbdaceb049e812f805120886e5e9e0c641249ae1e706402017706b2bb0a716ad74bfdc69c3926023891401d43dc514a9524442304d780ae772c21100080d660964ec882d60697c1e7010c3a5f59890d0796921813183cb404c7f3477832980bbbbc616363098bae430c15d60ce0271d2f6324a87bc6e4e4a09387bc043c457713c2cc06e4f308e6149e66c851464c1a3a7f3327991cee2e0a7810f0ddbe952a48d694882504847a19e243ac10089d5fa2146c025c0256736b4a9c0d38033a70c1458e21410014c19c757f0830833878207033a01a2f8e06e0275081e025c483a04030ecfe875288048ae29)))
  (_6 (_q q K p) (_q J c6 L) (_q f6 d4 A) (_q U V x) (_q O t e2) (_q d0 M I) (_q C n N) (_4 S Q c4 W) (_q P E D) (_q f9 d9 F) (_q g3 d5 l6) (_q h3 f5 e5) (_q k5 g2 d3) (_q h u G) (_q B r y) (_4 w c f j))
  (by decide+kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w kO:ℤ}
set_option maxHeartbeats 7000000 in
lemma jTm(r:Cell .hb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)(V:aaj .hb k l s a d o i b yy P R H T v):
 0<=2*k-l-s+a-3*(a%2)+9*i+2*yy+H+v:=by
 have n:=eC2 r V
 have u:=r.data.site
 have r3:=r.bs
 have F:=r.data.leading
 have r6:=r.data.middle
 have r7:=r.data.factor
 have C:=r.data.wronskian
 have r9:=r.data.plane
 have x:=r.data.plane_upper
 have p:=r.data.determinant
 have A:=r.data.OU
 have D:=r.data.source
 have q:=r.data.second_source
 have E:=r.data.denominator
 have c:=r.data.second_factor
 have G:=r.data.second_wronskian
 have I:=r.data.polar
 have wa:=r.data.polar_lower
 have wb:=r.data.leading_odd
 have wc:=r.data.quartic
 have wd:=r.data.GW
 have K:=r.data.second_companion
 have L:=r.data.parity37
 have M:=r.g0
 have wf:=r.g1
 have B:=r.node
 have t:=r.par
 have wg:=r.s0
 have j:=r.ke
 have wh:=r.lI
 have N:=r.h0
 have wi:=r.hc
 have O:=r.tp
 have wj:=r.ro
 have wk:=r.one
 have S:=r.sharp
 have wl:=r.sharper
 have tr:=r.tr
 have red:=r.red
 have wm:=r.yr
 have hh:=r.hh
 have la:=r.large
 obtain⟨r43,r44,r45,r46,r47,dy⟩:=r.ze rfl
 obtain⟨J,W,je,we,op⟩:=ahE r.raw rfl
 simp only[Tag.FL,VG.DJ] at op
 obtain⟨previous,Ext,old₁,old₂⟩:=V.2 rfl
 obtain⟨pa,pc⟩:=old₁ true
 obtain⟨pb,pd⟩:=old₁ false
 simp only[Tag.FL,score,ufZ,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 have pe:=old₂ (by simp[Tag.FL])
 simp only[Tag.FL,uey] at pe
 obtain⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have U:=spec.new
 simp only[Tag.extra] at U
 obtain⟨⟨na,nb,nc,nd,ne,nf⟩,ng,⟨nh,ni⟩⟩:=U
 subst zd
 refine mMR (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%4)) (rB:=((xr)%4)) (rC:=((yr)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear*-u;omega
 ·clear*-N;omega
 ·clear*-F;omega
 ·clear*-;omega
 ·clear*-x C;omega
 ·clear*-p;omega
 ·clear*-p r9;omega
 ·clear*-q c;omega
 ·clear*-q c;omega
 ·clear*-c r44 r6 r7;omega
 ·clear*-M;omega
 ·clear*-E;omega
 ·clear*-red;omega
 ·clear*-r45;omega
 ·clear*-u D q c r44 F r6 r7;omega
 ·clear*-O;omega
 ·clear*-A C;omega
 ·clear*-x A C r9;omega
 ·clear*-I C;omega
 ·clear*-c K r43;omega
 ·clear*-c G S r43 C;omega
 ·clear*-ex;omega
 ·clear*-ex;omega
 ·clear*-eu;omega
 ·clear*-eu;omega
 ·clear*-ez;omega
 ·clear*-ez;omega
 ·clear*-ex ey je op we;omega
 ·clear*-previous;omega
 ·clear*-pa;omega
 ·clear*-pc;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-ex ey je op we;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-ex nc;omega
 ·clear*-na nb nc nd ne nf ng;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-ex ey je op j we;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-n;omega
 ·clear*-L j u p;omega
 ·clear*-B r44 c u;omega
 ·clear*-B r44 c u;omega
 ·clear*-j t na nb nc nd ne nf ng op we je ex ey;omega
 ·clear*-j t na nb nc nd ne nf ng op we je ex ey;omega
 ·clear*-j t na nb nc nd ne nf ng op we je ex ey;omega
 ·clear*-r3;omega
 ·clear*-u;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.KV
end UnitCompanionHb63
end ProofsCompanionHb63
section ProofsCompanionFourM64
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.KV
open O5
set_option maxRecDepth 19000
private def SX:=IZ jP (fun i=>[gSA,kyX,gre,grf,jGq,kG7,jPX,jPY,jPZ,jP0,kG8,jP1,jP2,dS4,jP3,dTi,gT2,kR6,gPS,jP4,kG9,jP5,jP6,kDd,jP7,jP8,kR7,gQo,gT3,jP9,kR8,jRa,kHa,kHb,gWL,grg,jRb,gQO,jRc,kzO,kBd,jRd,kR9,jRe,kzE,kzP,jRf,gWM,kSa,kSb,kSc,kHc,jPF,jPG,jPH,kHd,grh,jPI,kHe,jPJ,kSd,jPK,jPL,jPM,eLl,gri].getD i gSA) (fun i=>[(wNY),(wDU),(wFf),(wG0),(wIl),(wBA),(wDj),(wJ),(wCd),(wUQ),(wHp),((fun t=>jD (t%268435456) (t >>> 28))),(wEN),(wEc),(wDm),(wEb),(wOi),(wC0),(wG2),(wIR),(wD3),(wCT),(wEp),(wBB),(wBD),(wEP),(wRs),(wOg),(wFg),(wBg),(wHZ),(wFC),(wBz),(wLI),(wFW),(wIU),(wIB),(wML),(wSg),(wER),(wA5),(wE6),(wCu),(wAt),(wJ4),(wJv),(wB1),(wAw),(wRo),(wG8),(wGA),(wFx),(wD8),(wDF),(wH9),(wJb),(wFL),(wHS),(wBj),(wAT),(wGB),(wEd),(wPK),(wN0),(wMS),(wD9),(wRY),(wMO),(wQE),(wA),(wBe),(wAy),(wAk),(wDS),(wMt),(wWg),(wBn),(wD2),(wKG),(wWT),(wBb),(wDw),(wFO),(wKF),(wEF)].getD i (wNY)) (wNY) 6 7 7
set_option maxHeartbeats 140000000 in
private lemma mL6{k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA kO:ℤ}
 (w:0<=i)
 (D:0<=-i+e)
 (g9:0<=1-e)
 (j:0<=H)
 (c6:0<=1-i-H)
 (e0:0<=a)
 (y:0<=a-z)
 (f7:0<=z)
 (t:0<=1-z)
 (p9:0<=m)
 (f3:sX o g m)
 (C:0<=k+2*i-m)
 (d6:0<=-2*d+o)
 (r:0<=1+2*d-o)
 (b6:aab a d o i)
 (x:0<=g)
 (f:0<=yy)
 (g6:GB g yy)
 (J:0<=-l+2*s-o)
 (a8:0<=-d+o-z+i)
 (u:0<=k+3*i+T)
 (b7:Go R e π₀)
 (b1:tZ T π₀)
 (S:Ip a i m π₀ e)
 (h6:sR l i m)
 (n:AU s yy R T g)
 (q:bZ7 a d o R g i e m)
 (I:Dy k a R H xr)
 (a0:tC k a R H xr)
 (A:AD l a o R g yr)
 (P:tO l a o R g yr)
 (c0:BL a o R T g uu)
 (N:GC a o R T g uu)
 (k6:0<=a-o-yy+R-g+zz)
 (e4:DV a o yy R g zz)
 (h7:GH xr yr)
 (m3:Pq xr yr)
 (Q:GB xr yr)
 (e8:a3D l o T g yy R)
 (g3:b6Y l o yy R T g)
 (d3:bfz k s a d z i H)
 (c2:bZAY a z)
 (a4:Ms d)
 (d5:aOl d)
 (n4:aHR k z xr)
 (e7:arN k z xr)
 (f5:oS d)
 (k3:c5M yy g yr)
 (M:Ha a e i m k z)
 (F:Gk e g o d)
 (E:c5o R T)
 (wa:0<=1+o)
 (W:aqx e o d g)
 (L:0<=1-i)
 (U:0<=1-b)
 (O:EZ b i)
 (wb:Mh d)
 (c:cjN b a k i m)
 (G:0<=(-4)-(2*yy-2*g+zz)\/0<=(2*yy-2*g+zz)-(0))
 (V:aJb g zz)
 (h:ab4 a)
 (K:bZO b a k R)
 (p:0<=-uu\/0<=uu-4):
 0<=2*k-2*s+2*a+1*d-2*z+8*i-8*b+2*R:=by
 by_contra! B
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.Ci
  (ebY k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA kO)
   kq2
  (jP 50 (jP 47 (SX 0x193223f1240417058202860c00e1cdfd89eb790881f00c6643fc480e4c829c34060ce0300fc7a4e87d3afc96f90ac17dc90f8a5490649214140824042c17ce67fb3a59e96f21501e35ac38a6a21a12d85ac11e055068097413a1c11c8febf3eb551b21a80e09) (jP 45 (SX 0x5d2b7326504c14d043e7e51c9f91d1ddedc402fe0f93f04c14d043e7e51c9f9dc5dfedc402fe0f93e4118123000600188c1b92393f256faf0802fe1292e095c0304b17090b113a7f874d170648f955377af5ebd7af5001004141ce37f8a92da0a08ec1660951a90f40687ec99208c893204373b92387e172645bebc280bf846379015a29a086e7728e1f8a7738addf67180bf84843905104e00167e71be5b97291edc0cf83c3fa010c184001f079c6ff9ec7728323bb264833424d810fcfe50e1f854991efaf0c02fe118de20cd0936043f3f94387e153e17bbef0c02fe120de812612c11418173b9c6f4ba5659176b033e118ce4702de75448222c0b3a0370cc2f1c6f8fd44fc7904704be024a91c1b0be05405bc51604984c19e0c6759ccf7e53248b825f098577017e4098009fc2f2401f1e3add97f1812f08c4ff5ebd7af5ea0828182839c6ff3e1c941411d82cc12a3521e80d0fd09485a43d50400d0ff48105391fcf0e940f0dcb0184c2b1b88387f1ea71a5c180bcbec6608b23080a08c428010c237248e1fefefa1f8d95c2d09c0a31) (SX 0xddd914664c86338647facac24200017c6f9cbffe4c45ca87927e42633dc8ff7211157098b0c2418e72fffcec162521e24fe42a29e7647fa4d4200015c38279cbffe4c44ca865a4f3e8850639c8ff7214358acc24c29ce5fff9d82a4a432a93e7e885653b2642d0aac8bfc08264088a1200809f86c1f1cbfdf9fc137493a4dcfe88645fe8d02964ca3094331842158c1d323fa75a0101e397f61fe22270793c9e3cf1090b708a28cc990c4e47f9b188a8b8182c586120c738ff21ff4b14e24fe42b29ce47f9b1a16c162b30930a738ff21ff4a949549f3b442b29d932168545917f3d88a0424282630945d83904e38ff6877e9c935256cfb44342bf46814c664c84a210eb264190ab21fe280c9a3e0306c03e733f7c44664974a739f8852538441a3d))) (jP 23 (SX 0x1bac3265d91dfb4630c11918304f06b0070f50a51cbf99e421caca5182cae1a9ee391ab26591fe40b06609051000703016399f422e5297062e141de391ab265eb02383382a0968081c0484221f0e47ffc87f8270e2e161cf4710a41a073bfc7031e2017e0c1bfaac2a2d04c88000e03a884584b0ef1c8febe435f1182d2e179ae11) (jP 55 (jP 45 (jP 37 dTi gre) grf) (jP 36 (jP 25 dS4 (jP 25 (jP 37 gT2 (wFC 0x4c89fe8e317c64f0900708a07817c72fea10bec780f289f9)) (jP 38 (jP 44 (jP 35 (SX 0x17913495e34682267101547ad830602a018790c1578696d65ece7798779b907eaa4092405019f0bd3f84a1aab7d77399e68d61f700ae06200bf085372494455a04462871c6fd1d30ae29c739200d81a53c4262dc23ec01f1b3071c7fde4e1523402480da5fa3422431880c93d6c18301760a8693d67f6f30e8fcd61f567009f8802fc0208e402a17c92512ec62031b544673bee1b178881e430605e3f10951f08ca2ca43f789c7c3c743f8858a34402e15d09831e3884c67e8d029f8d0e41fea471781e2a07e291c660d827f1164e17c8e67091ce1fa04e02f850597c44045cab5b060c04d580328cf239fcde25387ebd39ac1e80d8017f0948724947060c04d7b1386f0b1a39bf61e16360e4216c05f10850f24f5882c540f2ef1be144e6fd8378571ae0e21059885e8858838448a3b) (SX 0x34bc8be4a40e0c180ba391feac44242088b425c45c05ce1fd8cb49c14aaa5000f862e192fe6d1f23ff5786316809dcc710fe378265387f78c9f22fc29f61c81807f0d170ed77d1a0403bffa64a14c40e5beb603e9457ae414104c76ac47389fca5e1b8be2283e4a0532fc42b59c23e2b60c180f3f0ea7136ae45fee30662d814bae3e34f84e272bff11fe1578cbe0388304e48c02f86cb87cafb048503d41b0a0727f0258a4078860b814418402df8856ab9a48b7914a2cfc3298643f789c7c3c743f885ae04b01684c18f1c42353c8a2d)) (SX 0x72e5c9722ff7284f11435c158c702609fc2a1c7f95c28d21c598a5056517c2a5c3b57dde3bfd3a4a2f9b65001c937ce4f8d229aa3ca33a942b55c067c3361c580b78b1580022986024e727efc516ac0b3c039122c2b17d0a07)) (jP 37 gWL grg)))) (jP 38 (jP 35 (jP 26 (SX 0x17914a11447f4499040739fe3e8d2399e4f42d948e2406988508b891811f0d9a78a23fa24c82039cff1f4691ccf27a16ca4712034c5af08b891811f0d9a78a23fa24c82039cff1f4691ccf27a16ee412780508b891811f0c99f64cad78a98b17445617373b3459b4992c558b05429d5ed85ce2c5cb972e88a50fa20ca0d59f13e40e27a713e1844a9741eda978610b7c08f862cbad562ad54a950aa14ef4c1813223a11808af0b091cf0918a3971c6f4793f0d7119899089471e02fe1b31e9594911e8046a3b) (jP 44 (jP 60 (SX 0x17914a9944199ee59f19f2d0e27bfa289f15f927b5fd2c422df811f0c5cf5a9a716264cba22e5cb960c1829c7fc8c00871ea766cca6aad651a4791102971426395f3df7934ef883adfad4929554ca23ac2c50e225109142c1460140fb825c71ff0c10e047f0db465a65d10e1b75aa15632a786008e820370c0433c2f38ff68737192d64246bd6a011aa853a2b) (jP 42 gWM (jP 47 (SX 0x18b13265d2e7668d2e18306094f52eca789f2c44007c14179de3c723e97712448700f56c84cd79252a8a524afc8f0162901582f12e42f8964e2fd7c5febb84be3f95303e0905bf8874ef8ef812bba2c2242c37123c9c71ffa29f8a7270b23a01dc127862e7ac7860c181d329e2ed24b77060c0e9b489cab170925ba8a95a64caf91e099441985e97f39f2d0e37fc4a2dc69e6f1fd4b07c222df811f0ddd71eda62ca5436046a0c6e63ce5c844e4f8caa39a392f86337ac184017f00e24910e05f1eac582011aa853a41) (SX 0x8a968d128899c40551d1218c40649f16286286801a2fc183010fcf40cb4e559c9f24e0bc1f34c9b900d78471390a534749ce48727d9382f0834c9b90880bf8490f92562a0363b877c77c2439ff7e07e0f0d7c4c245c2685d3a11c18303a6b7c9483ef14b05018a2b52d31c2e2943559411c2fde6364de2a7c9436f3e90229f023e20c1e36c04e988b00c92ca18e708a17ce2fd35a623c4c1b20cf13e21940e71f929a89c488145d62ce17d3849a538bb8e397faa23bc4297fc76c039bc541e4510ae91d9c4f9bc23349bc4c710016e58085bf163c4387dc930b26a900fe2e4bd119c2f2788e17abf540fe2caa011f915bf023c038ce483e17c92ddacc9960c180f2809506953364e722ce4fbac0cb03df440c215f023e153de497ebe46ac1850f1612e222727e4485cb007c98254111840b7e215bce31)))) (jP 25 dS4 (jP 25 (wBe 0x148be24ab0591c16e16061538cf9cbfd72714f9585c96f9) eLl)))) (jP 44 (jP 47 (SX 0x1932b5e2a62c5d115ced830414da95e1830606929ea5d66b494f176b34da95a4d091e9b7318804272b71f83038bfd0b5830970fce300c1015bc43291c4f37c2f68c400816141217dcb4992c558b05429d5ee2c5cb972e983060a71ff230021c74553b365a4a6aad59b23d3b18c202938882b05c1f1c8fd8564b852c62618f1e21747eb136a555aa952a15429de9830264da9594911e8046a55) (SX 0x226969932adf3060c129025d1d91dfd5b12311620b1bb091f058387f6c68fcc53888f08680e01de15970ee8f369f23ff5793204ce63884f2964e1fde32bc89f0a3c4b25640c03f864b87143e03ebf7e4a40b91febc483273718d8939c4ff19885c801e29159fc85453cf0bcca007f164ba2270bcfc461757d407e2f50047c85be0478653f9645fe9c6f0cbc24040ae0d027e72feb24f13d32fc8553b8d6513288333dc6fe2f0cf968727d44f8afc53defe962116fc08f862e78f650a8bfa13820ece5ccd9d1ccf2e88cb5912e04fa671ac08f85f37b265f0ca61208d746814f864cab7ca4d3d1feb92027cf878c44e17f18c907a0bbb00f84157c42b79cab8306074b43a8fc78f399fd4030a511a3882d339b5bb830606879121fbc4e3e064e393fc42c393025a53063c71094cf6871487ef0e13867961caf9e42c393025a5306082c710a0c736f23fdc47407c471bc5e1caff8460af0a74882657828b858abb44b48e0a40e27ec7b04bcc9e49049d26100b1f109a5f3d7f8d100c9917103e577c8d5a1a4821f8a838e3ff13131415070021e8fc42093c224f)) (jP 25 dS4 (jP 25 (wFO 0x91f11794710578de72fff52d124f9) eLl)))) (SX 0x46f8c994a40a265083d5625802800161c84a03100339c5facc822d9708d39c85f539046b68bfd142f92aefc4c40d5283013738bebec9a8bf6be56047e18d3f2993246b23ec5c03937073c380342181003f1ccfa6917d7703e0bc96fc866578d5932449046a17))))))
  (_6 (_4 w D g9 j) (_4 c6 e0 y f7) (_4 t p9 f3 C) (_4 d6 r b6 x) (_4 f g6 J a8) (_4 u b7 b1 S) (_4 h6 n q I) (_4 a0 A P c0) (_4 N k6 e4 h7) (_4 m3 Q e8 g3) (_4 d3 c2 a4 d5) (_4 n4 e7 f5 k3) (_4 M F E wa) (_4 W L U O) (_4 wb c G V) (_4 h K p B))
  (by decide+kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w kO:ℤ}
set_option maxHeartbeats 7000000 in
lemma mhz(r:Cell .four o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)(pr:aaj .four k l s a d o i b yy P R H T v)
 (u:umA .four true (k+4*H) o l a g yy R T v kO):
 0<=2*k-2*s+2*a+1*d-2*(a%2)+8*i-8*b+2*R:=by
 have n:=r.data.site
 have V:=r.bs
 have D:=r.data.leading
 have E:=r.data.middle
 have G:=r.data.factor
 have r8:=r.data.wronskian
 have r9:=r.data.plane
 have A:=r.data.plane_upper
 have q:=r.data.determinant
 have I:=r.data.OU
 have B:=r.data.source
 have t:=r.data.second_source
 have K:=r.data.denominator
 have c:=r.data.second_factor
 have L:=r.data.second_wronskian
 have wh:=r.data.polar
 have wi:=r.data.polar_lower
 have wj:=r.data.leading_odd
 have M:=r.data.quartic
 have N:=r.data.GW
 have O:=r.data.second_companion
 have S:=r.data.parity37
 have U:=r.g0
 have wk:=r.g1
 have C:=r.node
 have p:=r.par
 have wl:=r.s0
 have j:=r.ke
 have F:=r.lI
 have wa:=r.h0
 have wb:=r.hc
 have wc:=r.tp
 have wd:=r.ro
 have wf:=r.one
 have wg:=r.sharp
 have wm:=r.sharper
 have tr:=r.tr
 have red:=r.red
 have wn:=r.yr
 have hh:=r.hh
 have la:=r.large
 obtain⟨r43,r44,r45,r46,r47,dy⟩:=r.ze rfl
 obtain⟨J,W,je,we,op⟩:=ahE r.raw rfl
 simp only[Tag.FL,VG.DJ] at op
 obtain⟨previous,Ext,old₁,old₂⟩:=pr.2 rfl
 obtain⟨pa,pc⟩:=old₁ true
 obtain⟨pb,pd⟩:=old₁ false
 simp only[Tag.FL,score,ufZ,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 have pe:=old₂ (by simp[Tag.FL])
 simp only[Tag.FL,uey] at pe
 obtain⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 have x:=he
 subst zd
 obtain⟨x₀,y₀,u₀,z₀,hx,hy,hu,hz,det⟩:=u
 rw[show x₀=xr by omega,show y₀=yr by omega,show u₀=uu by omega,show z₀=zz by omega] at det
 simp only[ujk,Bool.false_eq_true,if_false,if_true] at det
 obtain⟨a₀,a₁,⟨a₂,a₃,a₄,a₅,a₆⟩⟩:=det
 refine mL6 (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%8)) (kO:=kO) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear*-n;omega
 ·clear*-n;omega
 ·clear*-n;omega
 ·clear*-wa;omega
 ·clear*-wb;omega
 ·clear*-D;omega
 ·clear*-D;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-r9;omega
 ·clear*-A r8;omega
 ·clear*-q;omega
 ·clear*-t c;omega
 ·clear*-t c;omega
 ·clear*-c r44 E G;omega
 ·clear*-U;omega
 ·clear*-K;omega
 ·clear*-red;omega
 ·clear*-r45;omega
 ·clear*-n B t c r44 D E G;omega
 ·clear*-wc;omega
 ·clear*-wd;omega
 ·clear*-N;omega
 ·clear*-c M r44 E G r9;omega
 ·clear*-A I r8 r9;omega
 ·clear*-c O r43;omega
 ·clear*-c L wg r43 r8;omega
 ·clear*-ex;omega
 ·clear*-ex;omega
 ·clear*-ey;omega
 ·clear*-ey;omega
 ·clear*-eu;omega
 ·clear*-eu;omega
 ·clear*-ez;omega
 ·clear*-ez;omega
 ·clear*-tx;omega
 ·clear*-ty;omega
 ·clear*-tz;omega
 ·clear*-la;omega
 ·clear*-la;omega
 ·clear*-pc;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je op we;omega
 ·clear*-;omega
 ·clear*-ex ey je op we;omega
 ·clear*-S j n q;omega
 ·clear*-C r44 c n;omega
 ·clear*-j p x op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 ·clear*-n G E D B;omega
 ·clear*-C r44 c n;omega
 ·clear*-n;omega
 ·clear*-V n;omega
 ·clear*-V n;omega
 ·clear*-j p x op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 ·clear*-F n V D q;omega
 ·clear*-j p x op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 ·clear*-j p x op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 ·clear*-;omega
 ·clear*-wf;omega
 ·clear*-j p x op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
