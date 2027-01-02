import ProximityPrize.SubmissionBinaryLower.JointMain67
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
section ProofsCompanionEa64
section UnitCompanionFourU64
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.KV
open O5
set_option maxRecDepth 19000
private def lF:=IZ jP (fun _=>kSh) (fun i=>[(wGQ),(wCM),(wGm),(wHL),(wMK),(wDl),(wDo),(wRD),(wSs),(wYu),(wSk),(wVz),(wCk),(wNu),(wMD),(wIY),(wG2),(wOf)].getD i (wGQ)) (wGQ) 6 1 5
set_option maxHeartbeats 140000000 in
private lemma mM3{k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA kO:ℤ}
 (w:0<=i)
 (g9:0<=1-e)
 (j:0<=H)
 (S:0<=1-i-H)
 (L:0<=-H+e)
 (W:0<=a)
 (y:0<=a-z)
 (t:0<=1-z)
 (p9:0<=m)
 (F:sX o g m)
 (C:0<=k+2*i-m)
 (U:0<=-2*d+o)
 (r:0<=1+2*d-o)
 (N:aab a d o i)
 (f:0<=yy)
 (g6:GB g yy)
 (u:0<=k+3*i+T)
 (J:tZ T π₀)
 (O:CJ a i R m)
 (q:bZ7 a d o R g i e m)
 (I:Dy k a R H xr)
 (E:tC k a R H xr)
 (A:AD l a o R g yr)
 (Q:GB xr yr)
 (K:aRV l o yy R T g)
 (G:0<=4-rA)
 (M:alD R T v rA)
 (d0:ak6 k z)
 (m8:aMg k a)
 (V:oS i)
 (P:axc rA)
 (n3:a3E k a)
 (D:aKn π₀ i a m e)
 (B:Gc a z)
 (n:0<=-(g-yy)\/0<=(g-yy)-8)
 (p:bfB xr)
 (c:0<=-(xr+(1)*(R-T-rA))+(-8)\/0<=(xr+(1)*(R-T-rA))-(0))
 (h:0<=-(xr+(1)*(R-T-rA))+(0)\/0<=(xr+(1)*(R-T-rA))-(8)):
 0<=3*k+2*a-4*z+12*i+2*v:=by
 by_contra! x
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.Ci
  (ebY k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA kO)
   jFK
  (lF 0x9519b405d20f44606d8320b4580009012c3bbee40102fe0f47a5ac316008f1f860c8f0c58ae76fd0be703c0bf84f0e986be0e36241e4a35c185f24c173b9fc17f21de03fc297f80db42400a906007972e1ced7b2e2719f01fe11bb896901988c00b4388c664b2504ced794be20c79fc07f858de9997c0e1b0903c4a1ae060be24c0b9dcff3d077bc276781b684801520c00f2e5c39daf68719f01fe10afcb480cc46005a1c4633259282676bca80c79fc07f852ae44b903403f8b07331b3b5ebae05fc1c3f402fe9140b4458497519daf8a481070793daf838e0b07971186727cee7a6fc06fc1f4712e40d00fe2c1ccc6ced7a8b823f070fe35c0e614f139b979daf85c11f8306eda43e5a06206ac78373b5f45831b05c9e138845b39ebf411c403fe0817ad0310331306e76be86f26e02e4e2d4e8cf17d026380787bc74b40c40cb931dcfa3dc3b60a8b91b19defb010f0c0307e8283eb450cb9306e76be8d85b60a8b9902d4e94f0fd027360787ae03904d86cae777f22d8280e2f)
  (_6 (_2 w g9) (_2 j S) (_2 L W) (_q y t p9) (_2 F C) (_q U r N) (_2 f g6) (_q u J O) (_2 q I) (_q E A Q) (_2 K G) (_q M d0 m8) (_2 V P) (_q n3 D B) (_2 n p) (_q c h x))
  (by decide+kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w kO:ℤ}
set_option maxHeartbeats 7000000 in
lemma mhA(r:Cell .four o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)(pr:aaj .four k l s a d o i b yy P R H T v)
 (p:umA .four false (k+4*H) o l a g yy R T v kO):
 0<=3*k+2*a-4*(a%2)+12*i+2*v:=by
 have O:=r.data.site
 have r3:=r.bs
 have S:=r.data.leading
 have U:=r.data.middle
 have r7:=r.data.factor
 have M:=r.data.wronskian
 have V:=r.data.plane
 have q:=r.data.plane_upper
 have x:=r.data.determinant
 have wa:=r.data.OU
 have wb:=r.data.source
 have t:=r.data.second_source
 have A:=r.data.denominator
 have c:=r.data.second_factor
 have B:=r.data.second_wronskian
 have wc:=r.data.polar
 have C:=r.data.polar_lower
 have wd:=r.data.leading_odd
 have D:=r.data.quartic
 have E:=r.data.GW
 have wf:=r.data.second_companion
 have wg:=r.data.parity37
 have wh:=r.g0
 have wi:=r.g1
 have wj:=r.node
 have j:=r.par
 have wk:=r.s0
 have n:=r.ke
 have wl:=r.lI
 have G:=r.h0
 have I:=r.hc
 have K:=r.tp
 have wm:=r.ro
 have wn:=r.one
 have L:=r.sharp
 have wo:=r.sharper
 have tr:=r.tr
 have red:=r.red
 have wp:=r.yr
 have hh:=r.hh
 have F:=r.large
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
 have N:=spec.new
 simp only[Tag.extra] at N
 have u:=N
 subst zd
 obtain⟨x₀,y₀,u₀,z₀,hx,hy,hu,hz,det⟩:=p
 rw[show x₀=xr by omega,show y₀=yr by omega,show u₀=uu by omega,show z₀=zz by omega] at det
 simp only[ujk,Bool.false_eq_true,if_false,if_true] at det
 obtain⟨a₀,a₁,a₂,a₃,a₄,⟨a₅,a₆,a₇⟩⟩:=det
 have _m0:(xr) % 8=0:=by clear*-n j u op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ eu ez;omega
 refine mM3 (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%8)) (kO:=kO) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear*-O;omega
 ·clear*-O;omega
 ·clear*-G;omega
 ·clear*-I;omega
 ·clear*-hh;omega
 ·clear*-S;omega
 ·clear*-S;omega
 ·clear*-;omega
 ·clear*-V;omega
 ·clear*-q M;omega
 ·clear*-x;omega
 ·clear*-t c;omega
 ·clear*-t c;omega
 ·clear*-c r44 U r7;omega
 ·clear*-A;omega
 ·clear*-red;omega
 ·clear*-K;omega
 ·clear*-E;omega
 ·clear*-q C M V;omega
 ·clear*-c B L r43 M;omega
 ·clear*-ex;omega
 ·clear*-ex;omega
 ·clear*-ey;omega
 ·clear*-tz;omega
 ·clear*-F;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je op we;omega
 ·clear*-;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je op we;omega
 ·clear*-D U;omega
 ·clear*-;omega
 ·clear*-n j u op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear*-n j u op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear*-_m0;omega
 ·clear*-_m0;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.KV
end UnitCompanionFourU64
section UnitCompanionEa64
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.KV
open O5
set_option maxRecDepth 19000
private def RJ:=IZ jP (fun i=>[gRe,kSi,kSj,kSk,kSL].getD i gRe) (fun i=>[(wBF),(wE),(wJy),(wZm),(wIq),(wHf),(wDR),((fun t=>jD (t%268435456) (t >>> 28))),(waL),(wHA),(wLQ),(wLk),(wJC),(wGZ),(wA),(wDh),(wRb),(wEx),(wPf),(wAD),(wDH),(wOR),(wQq),(wEU),(wAZ),(wU),(wC7),(wU2),(wM),(wC6),(wAW)].getD i (wBF)) (wBF) 6 3 5
set_option maxHeartbeats 140000000 in
private lemma mL1{k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rC rD rE rF rG:ℤ}
 (c3:0<=b)
 (M:0<=-i+e)
 (n:0<=H)
 (Q:0<=1-i-H)
 (g0:0<=z)
 (e8:0<=m)
 (a3:sX o g m)
 (E:0<=k+2*i-m)
 (K:0<=-2*d+o)
 (q:aab a d o i)
 (b6:0<=g)
 (y:0<=yy)
 (A:GB g yy)
 (f:0<=-l+2*s-o)
 (D:0<=k+3*i+T)
 (d5:ajx l i o g m)
 (G:sR l i m)
 (a8:Dy k a R H xr)
 (a4:tC k a R H xr)
 (a7:AD l a o R g yr)
 (p:tO l a o R g yr)
 (L:BL a o R T g uu)
 (B:0<=a-o-yy+R-g+zz)
 (e4:GH xr yr)
 (h1:agg uu zz yr)
 (S:aEq R T v)
 (c8:afe k s a d o z i b)
 (j:aJe k l s a d o z i v)
 (c4:0<=2-rA)
 (c9:0<=2-rB)
 (N:0<=2*w+rB\/0<=2*w+yr-zz+rA)
 (U:0<=2-rD)
 (x:0<=2-rE)
 (u:bpl w yr rD zz rE)
 (w2:0<=rG)
 (d3:0<=2-rG)
 (j3:aOk k z)
 (F:oS H)
 (u2:anU xr rD)
 (c2:bZAY a z)
 (s1:b6S yy g xr yr rG)
 (d7:0<=-2+yy+g\/0<=-yy-g)
 (r:0<=2*k-l+a-z+6*i-R+2*H+v+2*w)
 (P:Gk e g o d)
 (t:aic xr)
 (C:aic yr)
 (O:ag0 o d)
 (J:0<=1-i)
 (V:Xl k i m)
 (I:bpo k i m)
 (W:Mh d)
 (c:0<=-d\/0<=d-1):
 0<=2*k-1*l-2*d+1*o+6*i-1*R+2*H+1*v+2*w:=by
 by_contra! h
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.Ci
  (ebe k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rC rD rE rF rG)
   jFL
  (jP 36 (wBF 0xc0e605502109145e) (jP 39 (wE 0xc10c6884ec54) (jP 30 (RJ 0x1e84bb322f9b8e2cc124471c27184c11d05c703ee0fc0c1c0fb93f739df8ddcc04e38b31991cfb78913f73ef027d3babb11144ee6744b86208d453b969166b3339d3ee1f1291f9277576cba02fc45970e6c0dd3dc4044dc36c4141dc09781101d606074ff2712356205b93b8f79e1c479bcdb90091b84d98285b81380881e8139379cefa310c584137893786d0f7301bc09fdf01cdedb95e859de3787a521d6fa8bdc65165bc04fde05f80701c887a7e37813edf028de7669228b7988f537ce77195854c04f2137821e01ca7201d1f86d0de42d8b78446d0e4250c807503988b43be753e6e5c21bdda7864ff706f216bdbc6236872128640b988b43be74feea0372e0adf1d3c327fad9ab42b42e00cef8236313666449be4c04f8402cd0d8d0b2c7d2f318e6fbfbd829cefd8c0df0de08786cbe537814e6b2110b68986543d829ca39d1f23c82cd249235a08077a007f0e17c39b046c626ccc893148df26027c2016686c68591dfc3e9798c737dfdec14ef7e4606f86f043c396f9e053a7c084d08b309a418e91467c2406399d3ef4523311aa7811ee2980670f59c6f93013e100b3436342cb1f4bcc639befef60a7a3037c37814fbf019c395f28e029fab46489af0e447704743e3a04caf011ec03f854ae1ccba8188ba6acc7545c500c518cb8654a2be02488925538e8ebf98e06208d517622e8c7c0124494120fed53c93454f094048a298c011d6478c03040153e198e67c67294e898aa7c4a7607c9e32b816ecae4e01361a9067f08f51a99a9d89c938e6763fa6a76a17c5657ccfe01fac480fe24a3b2bc752232b8438004c66a019f123c0ea42a9d209c2138e67d8fd5a900a811f0565736547589789a5f0a50fe04f779925a774ec01e32b14bba4633902999dfffc89de603d80719498767ef3850e142481638502e1a9d4fedbf1c28d73c5e139b8caf4ca83950438004c66a019f123c16a41a9d209c2138e67d8fd65408f816542ca8ccfe7589789a5eb9f7b3ee11043e05084683ca0e511f739dfb0d6928af8afb9be8e93bc3727857053e74f202c94f1a9c224108c34f053c0b909b8ec7d7262688882a7a69e76abc3f1f0fdf4fb07ec1111df40fb04482350bec0f504e074ff37d6a7c5a817d85f633ef3c0f78882e4b) (RJ 0x1997303c8bef1780911c709c6130474171c0fb83f030703ee4fdce77e377302c5e5cc06473ede22fbd0b463ec82abbb37d80200143170b4889071044de0d016815171151d7fbb18d97ecbc6071551b048ef187415799987018010f3095e4c818164470c14912ccbdf11474bc8f4cc691587547ec8fc1239c45c0878be8b804c8b92e91692420eab982c87f86d4bb9cee47b73917618b17d7302fc45df1bff145b95bfe01f80310ea6160c039890ace15af8b39e43184631ccfc91d48b71ae056ff956ae02d59d63ef1635cf22fbc5e024471c19808b84c0f301d05c703ee0fc0c1c0c793f739df8ddcc0b179730191cc778979e53eea780288ac0f605304f07ec0220ab03d831f95a739df65d61c2242a9e5f603d1dd9e23e39ec1bd7de00313786dc4160ef025f06d006803075beb2a2484b85de36f1ef9e1ddf9bddb80091b84d98285b81380881e8139379cefa310c5842b7713786d0f28de05fb7828de4cc9115545bc30230ae194919dff9e22b7e602fc038ce483b3f37bb70012371180342050b706901105e3a9fcadc600856e6d2790f0da1ee605cc1f7817efbc1144ee49d95c24453514ee748b35999ce9f70f9293f57df4bb8ba02fc42b73ef02fdf781144ee2ec3ec4b85646ec0d453b9691de02e3cce74fb87c4a47eafbedd82e80bf12ebdbc0bfde01cdedb95e859de3787a521d6fa8bdc6516bbf6f02fc0380e443a3fdeedc0046e136381205b84f84e9379cefbb172305456fe0ba9c21f))))
  (_6 (_q c3 M n) (_q Q g0 e8) (_q a3 E K) (_4 q b6 y A) (_q f D d5) (_q G a8 a4) (_q a7 p L) (_4 B e4 h1 S) (_q c8 j c4) (_q c9 N U) (_q x u w2) (_4 d3 j3 F u2) (_q c2 s1 d7) (_4 r P t C) (_q O J V) (_4 I W c h))
  (by decide+kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w kO:ℤ}
set_option maxHeartbeats 7000000 in
lemma jTq(r:Cell .ea o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)(N:aaj .ea k l s a d o i b yy P R H T v):
 0<=2*k-1*l-2*d+1*o+6*i-1*R+2*H+1*v+2*w:=by
 have c:=dNV r N
 simp only[grade] at c
 have x:=r.data.site
 have r3:=r.bs
 have r5:=r.data.leading
 have r6:=r.data.middle
 have r7:=r.data.factor
 have K:=r.data.wronskian
 have O:=r.data.plane
 have t:=r.data.plane_upper
 have j:=r.data.determinant
 have u:=r.data.OU
 have S:=r.data.source
 have A:=r.data.second_source
 have B:=r.data.denominator
 have n:=r.data.second_factor
 have U:=r.data.second_wronskian
 have V:=r.data.polar
 have F:=r.data.polar_lower
 have wa:=r.data.leading_odd
 have wb:=r.data.quartic
 have wc:=r.data.GW
 have wd:=r.data.second_companion
 have wf:=r.data.parity37
 have C:=r.g0
 have wg:=r.g1
 have D:=r.node
 have p:=r.par
 have wh:=r.s0
 have q:=r.ke
 have wi:=r.lI
 have E:=r.h0
 have G:=r.hc
 have I:=r.tp
 have wj:=r.ro
 have wk:=r.one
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
 obtain⟨previous,Ext,old₁,old₂⟩:=N.2 rfl
 obtain⟨pa,pc⟩:=old₁ true
 obtain⟨pb,pd⟩:=old₁ false
 simp only[Tag.FL,score,ufZ,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 have M:=old₂ (by simp[Tag.FL])
 simp only[Tag.FL,uey] at M
 obtain⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have L:=spec.new
 simp only[Tag.extra] at L
 obtain⟨⟨na,nb,nc,nd,ne,nf⟩,⟨ng,nh,ni,nj,nk⟩⟩:=L
 subst zd
 refine mL1 (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%4)) (rB:=((xr+uu)%4)) (rC:=((R-T+xr+uu)%4)) (rD:=((xr)%4)) (rE:=((-yy+g)%4)) (rF:=((yr)%4)) (rG:=((-yy+g+xr+yr)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear*-r3;omega
 ·clear*-x;omega
 ·clear*-E;omega
 ·clear*-G;omega
 ·clear*-;omega
 ·clear*-O;omega
 ·clear*-t K;omega
 ·clear*-j;omega
 ·clear*-A n;omega
 ·clear*-n r44 r6 r7;omega
 ·clear*-C;omega
 ·clear*-B;omega
 ·clear*-red;omega
 ·clear*-r45;omega
 ·clear*-I;omega
 ·clear*-u K;omega
 ·clear*-t u K O;omega
 ·clear*-ex;omega
 ·clear*-ex;omega
 ·clear*-ey;omega
 ·clear*-ey;omega
 ·clear*-eu;omega
 ·clear*-ez;omega
 ·clear*-tx;omega
 ·clear*-tv;omega
 ·clear*-ex ey je op we;omega
 ·clear*-previous;omega
 ·clear*-M;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf ng;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf nh;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-ex nc;omega
 ·clear*-;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-ex ey je op we;omega
 ·clear*-c;omega
 ·clear*-D r44 n x;omega
 ·clear*-q p na nb nc nd ne nf;omega
 ·clear*-q p na nb nc nd ne nf;omega
 ·clear*-;omega
 ·clear*-x;omega
 ·clear*-j;omega
 ·clear*-j;omega
 ·clear*-q p na nb nc nd ne nf;omega
 ·clear*-;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.KV
end UnitCompanionEa64
end ProofsCompanionEa64
section ProofsCompanionEa65
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.KV
open O5
set_option maxRecDepth 19000
private def SX:=IZ jP (fun i=>[gT7,kSM,kSN,kSO,kSP,kAe,kyD,kHs,kSQ,kSR,kHt,kSS,kST,kSU,kHu,kHv,kSV,kSW,kSX,kSY,kSZ,kHw,kS0,kS1,kS2,kDi,kS3,kS4,kS5,kS6].getD i gT7) (fun i=>[(wGd),(wQH),((fun t=>jD (t%268435456) (t >>> 28))),(wGZ),(wAc),(wMZ),(wMD),(wNV),(wYg),(wBs),(wK1),(wWY),(wOW),(wCn),(wDg),(wSc),(wZk),(wBP),(wSg),(wCO),(wYp),(wBu),(wHB),(wJE),(wBZ),(wHS),(wIp),(wUI),(wP9),(wZB),(wCb),(wBK),(wOl),(wY0),(wFY),(wDR),(wIh),(XO),(wIY),(wDz),(wDB),(wDE),(wRJ),(wCy),(wB7),(wD9),(wRK),(wCs),(wWZ),(wUX),(wIZ),(wFU)].getD i (wGd)) (wGd) 6 5 6
set_option maxHeartbeats 140000000 in
private lemma mNa{k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rC rD rE rF rG:ℤ}
 (e5:0<=i)
 (M:0<=-i+e)
 (n:0<=H)
 (Q:0<=1-i-H)
 (P:0<=a)
 (h:0<=a-z)
 (g0:0<=z)
 (e8:0<=m)
 (W:sX o g m)
 (E:0<=k+2*i-m)
 (K:0<=-2*d+o)
 (a6:0<=1+2*d-o)
 (q:aab a d o i)
 (b6:0<=g)
 (e0:0<=s)
 (y:0<=yy)
 (f:0<=-l+2*s-o)
 (D:0<=k+3*i+T)
 (d5:ajx l i o g m)
 (G:sR l i m)
 (b3:CJ a i R m)
 (e6:bZ7 a d o R g i e m)
 (a8:Dy k a R H xr)
 (a4:tC k a R H xr)
 (a7:AD l a o R g yr)
 (p:tO l a o R g yr)
 (L:BL a o R T g uu)
 (B:0<=a-o-yy+R-g+zz)
 (c0:DV a o yy R g zz)
 (e4:GH xr yr)
 (h5:Pq xr yr)
 (F:aRV l o yy R T g)
 (c8:afe k s a d o z i b)
 (U:0<=2-rD)
 (x:0<=2-rE)
 (u:bpl w yr rD zz rE)
 (d3:0<=2-rG)
 (J:0<=2*w+rG\/0<=2*w+yr-uu+rE)
 (b4:bT7 yy g rE)
 (j3:aOk k z)
 (s1:b6S yy g xr yr rG)
 (h4:aHQ k z zz)
 (p9:dSH g xr rD)
 (g7:0<=-2+o-z-R-yr\/0<=-o+z+R+yr)
 (s8:0<=-k-6*z+xr-rD\/0<=-4+k+6*z-xr+rD)
 (O:0<=1+o)
 (C:0<=1-i)
 (N:0<=1-b)
 (I:EZ b i)
 (V:0<=rD)
 (S:Mh d)
 (c:bZo b m k i)
 (t:eU9 s l o)
 (j:ab4 z)
 (r:0<=-g\/0<=-yy):
 0<=2*k-1*l-1*s+1*z+7*i-1*b-1*R+2*H+2*w:=by
 by_contra! A
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.Ci
  (ebe k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rC rD rE rF rG)
   jFM
  (jP 35 (jP 37 (jP 48 (SX 0x7d52c68d4c52393a5a540302c98f1cf614b866dcafe8c06238780f09a0c87866a40d0bed553bc09774c56b06c28892bc43824b8f348f6188e8735dec3123a259b25404f600578845713c0976985982c2402062d3023a8fbd8e8f23b80a11a3934004fd80af0e43fa3652b1a98bc5b5948860afd6ec47a564c998808fab9d8efcfce5bc8610e5c36105a1ba48881e78072209888174a2c12fcab9965276057ce673fb97f88b0bb8478ceed07de01028241a85dd15ac450eca0e8693d48285068cb0c060a1cce4ff05e3c7c2c77f428279d9d4ac56c0579007e246c954a16ea53872fb3662212a520d00ff0b08e3673c6e0483bc530a659c23bcb60604916240c41d3f1162e83b2ce34c07fc3b1fb7604bf990240b816074e77b1f4c18016ac0ff84c3732e8ad6223683ab03bc097a7aa82dae26260148ef48e3cda72ff39fd7eea65f4efb715381de1d87f209d816f812e6f63698c8882dec4152773118e4f79dc49ede772f8bcd625b03bc3a17cf9638c47b02c240285a7078120a5894c67e14339ff473bb893ca761a7e87627495345813e04bfc9a03007f7081082a74f5f098a272dcafce7f47b6997d27e9dc0ff0f43e260efc0e16859cdda759ee8be209bc181b2b1d3c019f0049e01868221c05e605bc17240964c272380845448360e5fa667ba649a9207fc3007bbe903c22080171dce03182440995e2cd8153072017dc35183971cffebc52083cf0bbe2a43b106909e070245) (SX 0xcd5342455473661defb779a4021113b8c47ee6be62f2ae5f6655049f00805100c42ff3edc133c2f1486316393c111219d2fc0b25f9bed9896025e18abfe542e3e060788e07a2bc7bb9aff04f15e5a2506b6de2c902f53ce7cef7aad4060b93fbc4223b735f346ac4a835189d32a093e0100a241a85e7dd0f46f329961589c3980ae28f2881c66f9d1f93adc4551378dc7566404bc3e4f993007f80af4528d2bb59831473fbdceed811f0912efb4669c933173d75615b3c9164c042570cd0ff0c972df9616688e4c1a70b320050b090761717bd7d4395bbc9943a60a41841acd97fb9af971252df58f2a51871a73a0c92049f00e05141242f43658749f747d45ca200667444918ec58d70b61c78f6393fda490b01ec49f5c429503be201bce89ee8f4c66133844231b147be2d0e39cbf997a39852198301e8523c00ff8768f7454f376cedb4018e3c03cb01cc0222442a1cefb6af354f24aa379adb6a5004bc3d439defba62dc70e7c57735f91ef82a3871ecb824f84e7f33626ced94a4d179cfab75b1c3772ff840a683021e5a83ef8030a88056178a66773f5313393b0319010c0c0d13e737df3fe305858c80ff85a773341d6c9d04c959cf1aa02598013be040651a303a180548cb0c23abf4058e4e04a1e21ae81df0f8de90ef9f5ea07888200b9dce06309104caf2cd82a61c80bee3518e8fe5ca410f3c5df2a43e20c04bc4d33817a3d)) (jP 44 (SX 0x9d9b64c1d9ef012d14b381d0922105381d14e2442206e625853e72fe74a659c13853023f105ff4b466c0e9266db978be499b6e5b3a52c93a7659d84121662704e31c04aca7042496c43191672fd33ba2b05d89d023f0f5eefb424cd9aa2a5cf2f5d0742c27c3eb0e85e731fd04c4dc0e0d2edb0a5e40bddf84b3d6ca0564a0d030504a570783fb97fd0502ba28103a0f42b903373e5a8a91053e9b49a45063b4eac7ab9369cc56e57d24828e88c8247499c0df9562093c028105c460be1174a0564a0d030504ed5c1e0fee5ff4140968a040e83c3afe0c5be35edcf42349469099fd1b6251a47b735f358430066148c674e46093e0140a281f85c5dcd51407dc1091ce6fb4120a807fc0101240250bdd9983454cd5ae7ddb49e8e330b85704a38e672ff8f12c8873b415f3f47b8237c03954403b0baa4945f59bf80ff2fe0a7c898ca19a38a1913316982716744e304e63efa28dbb50a93a211226244cda9e5009fa02f3024f01474171802f98779f33e0c30f0e6c7d9cee5fe71425963c9070ed9c157c0205450350bf79f33e0c30f0e6c78e772ff38a12cbb3c968e1db382af8040a8a06a17544fc0a7b22356c84f1446246c83b5ca70794a2b387639bd075b4c70b64b23140379d015e23b5cf4c7c0c183c1c6c0ac5d8e772ff9c28238b0f120707367a80205850370bc5b9eed69d6120943599445876397f70af9fb9a48a677023f0bd9ef953b80a73a2154e83b158488895e86024a539522ec188e5722f759d94442746c9bb009e60057894c727814ed10ab4262c2402062d3023ab3bd8e5f23d23bca205a3930804fd80af0f97f2d816eba9f304b4b25311f30c88fb0b9c5a2c826090cfb6f9ce8f3f6f353e60f99ccc7c81fe25adeabd3249) (SX 0x3066d15122ac7ead069958291d0eb731fa226380d26e6e0ba409eaf7bd7e60a76c12e30e34734b868b6bb9af9743f38718b4c357b5e526093e0182a282105ccd8f6b3246085c59180cd0476104029180210a03c44700201a14248f3a3fc5865e05ac248c13ba0ab4853a7e69ceb64c78ecf9b580065ec18884276024a58e10a218b8ce393fda440a63ec1d9a701c03be203fdd9f36b000cbd8311084ec0494b1c214431719c727fb48814c7d83b34e0d8077c407fa4cdd72f12a93375477fb5ac0270012608da039722f8e77c5943ac45f1a3aa5d22812f0da8f21ef04f9fe09970392ff8684090ebfe43f0b690eacea7ecf9b9074047ca3fe170f5b97aa53025e274fccbe9be053f2196c85ca2541c8ed6a4d46259ee6bdc5e54ee4304c8d4ea07de018882a2005e773f630333033b0319010c0c0d13e737df3fe30585811f85a7732f7513029f01000b010f010a884538c1caf653aa06011f855379951f68aca523945bc8bcde7de0b219459b6786dec8a5f8ff396fc48240a20d04de1aa3bccde049f01265131242ed77f00fcc5c07732a5de06fca326a45de11946789a4201612325df27de74fd4113965de0bbcc7317703fc5397bad93c0afc00d6613007f309aacd5c9c67ccc727cd7ea43984c66a401de1bc9cabeada148aa73878800294470b4e57e20870e0478606e84b1fd98f02bd9304ad6056a4d21bce9b967b1efc966727d6ab3c4c2d3ac2b14dd9c24501de2245d09b702bd6d00ad5ec83205cabd989d26e0f542201123f660f39fd8b6261391af617b21db744bd607780a01cb0ae17d0f9e525b51239c5a7773f028305e0ef4d0b833dcafeb8088c3c0c91ef074ba40ca1fb2c14fa15ca343144ec0afe3c7f72fe8a42ed087479d60fbc020904c360bd58e0a7d9c7ad586c53a64cd3d40103643cf3e1cb7c508ee55a78ac773f82903cf00e541511c2f0c14fc38d095a1890aa4a19cf89198b8d18184cf995b96fa83b7ab43143b2d07de01c682c2485dd6029de26c11170432415cb1d9caf30f79cb8600fd207785b07b3029d9a13201747241e0b34721861268d008993cef872fd2da6d87ea4c0e49e6b4c0ef01203951382e4f))) (SX 0x98f855d1e0515129cd00c4908c0555ceb114ecfaa4a98c07fc2e07ca56e8f848e0d051f40619047052af3ae2a3b3eac342e3601ff0c73eeb013bc741982918a22410e052c60188214152759d1f866300c635440ef871979c0970d8323289210e0ab180c822854bacc273fc6027c60331d440ef0e31e5177bc252889a11acd84386d03ab6cf58ab3b3f44a8a9b03be1961df3ad09f66db0c7b8eca044c306e31cb7ce3963c0fbe131fe51cfd95bf03092b6000d9303270f0f0a672fd3d6c3950580ef8637f25d34719b044021588cc8804448a0562a397e9d881c42681181df0d6efdcfad9178852770b10892a2e31793602427d0a40b1e300767d3f2ee38a12603be20dbf64a9d49d773eb645e21489c1dc0ec224bdc33f94002e22962682c78f21d6f2624fc3b95d84980ef88f67d374cd0758274133904853a93b9f5ab1851710a71201278bc9b01205172fa148163c600ebf930a2e1dcaed91404bc44af81aa29))
  (_6 (_q e5 M n) (_4 Q P h g0) (_q e8 W E) (_4 K a6 q b6) (_q e0 y f) (_4 D d5 G b3) (_q e6 a8 a4) (_4 a7 p L B) (_q c0 e4 h5) (_4 F c8 U x) (_q u d3 J) (_4 b4 j3 s1 h4) (_q p9 g7 s8) (_4 O C N I) (_q V S c) (_4 t j r A))
  (by decide+kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w kO:ℤ}
set_option maxHeartbeats 7000000 in
lemma jTv(r:Cell .ea o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)(pr:aaj .ea k l s a d o i b yy P R H T v):
 0<=2*k-1*l-1*s+1*(a%2)+7*i-1*b-1*R+2*H+2*w:=by
 have j:=r.data.site
 have G:=r.bs
 have x:=r.data.leading
 have r6:=r.data.middle
 have r7:=r.data.factor
 have u:=r.data.wronskian
 have V:=r.data.plane
 have n:=r.data.plane_upper
 have p:=r.data.determinant
 have q:=r.data.OU
 have A:=r.data.source
 have t:=r.data.second_source
 have B:=r.data.denominator
 have c:=r.data.second_factor
 have C:=r.data.second_wronskian
 have wa:=r.data.polar
 have D:=r.data.polar_lower
 have wb:=r.data.leading_odd
 have wc:=r.data.quartic
 have wd:=r.data.GW
 have wf:=r.data.second_companion
 have wg:=r.data.parity37
 have E:=r.g0
 have wh:=r.g1
 have wi:=r.node
 have I:=r.par
 have K:=r.s0
 have L:=r.ke
 have M:=r.lI
 have N:=r.h0
 have O:=r.hc
 have S:=r.tp
 have wj:=r.ro
 have wk:=r.one
 have U:=r.sharp
 have wl:=r.sharper
 have tr:=r.tr
 have red:=r.red
 have wm:=r.yr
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
 have F:=spec.new
 simp only[Tag.extra] at F
 obtain⟨⟨na,nb,nc,nd,ne,nf⟩,⟨ng,nh,ni,nj,nk⟩⟩:=F
 subst zd
 refine mNa (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%4)) (rB:=((xr+uu)%4)) (rC:=((R-T+xr+uu)%4)) (rD:=((xr)%4)) (rE:=((-yy+g)%4)) (rF:=((yr)%4)) (rG:=((-yy+g+xr+yr)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear*-j;omega
 ·clear*-j;omega
 ·clear*-N;omega
 ·clear*-O;omega
 ·clear*-x;omega
 ·clear*-x;omega
 ·clear*-;omega
 ·clear*-V;omega
 ·clear*-n u;omega
 ·clear*-p;omega
 ·clear*-t c;omega
 ·clear*-t c;omega
 ·clear*-c r44 r6 r7;omega
 ·clear*-E;omega
 ·clear*-K;omega
 ·clear*-B;omega
 ·clear*-r45;omega
 ·clear*-S;omega
 ·clear*-q u;omega
 ·clear*-n q u V;omega
 ·clear*-n D u V;omega
 ·clear*-c C U r43 u;omega
 ·clear*-ex;omega
 ·clear*-ex;omega
 ·clear*-ey;omega
 ·clear*-ey;omega
 ·clear*-eu;omega
 ·clear*-ez;omega
 ·clear*-ez;omega
 ·clear*-tx;omega
 ·clear*-ty;omega
 ·clear*-la;omega
 ·clear*-previous;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf nh;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf nk;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-ex nc;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-ex ey je nf op we;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-eu ex ey je nd ne op we;omega
 ·clear*-ex na nb nc nd ne nf;omega
 ·clear*-j r7 r6 x A;omega
 ·clear*-j;omega
 ·clear*-G j;omega
 ·clear*-G j;omega
 ·clear*-;omega
 ·clear*-L I na nb nc nd ne nf;omega
 ·clear*-M j G x p;omega
 ·clear*-r47;omega
 ·clear*-;omega
 ·clear*-red;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.KV
end ProofsCompanionEa65
section ProofsCompanionEightQ64
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.KV
open O5
set_option maxRecDepth 19000
private def bKD:=IZ jP (fun i=>[gYK,kS7,gSE,kS8,kS9,kTa,kTb,kHx,kHy,kHz,kTc,kTd,kTe,kTf,kTg,kTh,kTi,kTj,kTk,kTl].getD i gYK) (fun i=>[(wQI),(wSx),(wQl),(wLL),(wSy),(wE),(wEE),(wI5),(wBD),(wBz),(wCn),(wK),(wAf),(wPK),(wAb),(wBH),(wGR),(wNu),(wAx),(wAF),(wAq),(wAS),(wSS),(wBk),(wAK),(wLB),(wGG),(wD4),(wCP),(wAk),(wLR),(wHr),(wEh),(wAN),(wSz),(wAJ),((fun t=>jD (t%268435456) (t >>> 28))),(wXO),(wF9),(wJv),(wS),(wKl),(wX),(wAd),(wA),(wSj),(wCJ),(wNT),(wG4),(wG0),(wW),(wD0),(wAZ),(wF6),(wAm),(wEr),(wLN),(wSd),(wZG),(wF2),(wFE),(wAz),(wV),(wKa),(wBa),(wBS),(wCY),(wUN),(wDS),(wBY),(wBN),(wCh),(wBL),(wB7)].getD i (wQI)) (wQI) 6 5 7
set_option maxHeartbeats 140000000 in
private lemma mL5{k l s a d o z i b yy R H T g e m π₀ xr yr uu zz kO creditW restG restX restE:ℤ}
 (d4:0<=b)
 (n:0<=-i+e)
 (a0:0<=1-e)
 (w:0<=H)
 (r:0<=1-i-H)
 (c1:0<=-H+e)
 (a1:0<=a)
 (V:0<=z)
 (d2:0<=m)
 (b6:sX o g m)
 (y:0<=k+2*i-m)
 (A:0<=-2*d+o)
 (b8:0<=1+2*d-o)
 (a7:aab a d o i)
 (b4:0<=g)
 (a9:0<=yy)
 (v:0<=-l+2*s-o)
 (W:0<=k+3*i+T)
 (b1:sR l i m)
 (c2:aKw a i R m o g)
 (D:CJ a i R m)
 (S:AU s yy R T g)
 (M:bZ7 a d o R g i e m)
 (P:auw k a R H l o g)
 (a4:Dy k a R H xr)
 (E:tC k a R H xr)
 (d0:AD l a o R g yr)
 (c3:tO l a o R g yr)
 (d6:BL a o R T g uu)
 (d1:DV a o yy R g zz)
 (d3:afe k s a d o z i b)
 (b2:aky k l s a d o z i H)
 (c9:aRU k l s a d o z i b yy R H)
 (K:bvY k l s a d o i b yy R H)
 (I:bjL R T)
 (b5:Ms d)
 (wd:aKz k l s a d o z i b H R)
 (wg:Gk e g o d)
 (wi:c5A R T)
 (wh:0<=1+o)
 (wf:aqx e o d g)
 (wj:0<=a+R+zz-o-g-yy)
 (we:0<=1-i)
 (c:0<=restG-(g-yy)+(-8)\/0<=(g-yy)-restG-(0))
 (f:0<=restG-(g-yy)+(0)\/0<=(g-yy)-restG-(8))
 (B:0<=(-8)-(xr+yr+g-yy-restE+-2*(g-yy))\/0<=(xr+yr+g-yy-restE+-2*(g-yy))-(0))
 (C:0<=(4)-(zz)\/0<=(zz)-(8))
 (G:0<=(-8)-(xr-restX+-2*(xr))\/0<=(xr-restX+-2*(xr))-(0))
 (J:0<=(-8)-(xr-restX+-2*(zz))\/0<=(xr-restX+-2*(zz))-(0))
 (N:aOi yr)
 (L:0<=(0)-(xr-restX+-2*(g-yy))\/0<=(xr-restX+-2*(g-yy))-(8))
 (h:0<=4-restE)
 (j:0<=4-restG)
 (p:0<=4-restX)
 (q:0<=restE)
 (t:0<=restG)
 (u:0<=restX)
 (O:0<=4*kO+restX+yr\/0<=4*kO-zz+yr+restG)
 (Q:0<=4*kO+restE\/0<=4*kO-uu+yr+restG)
 (U:0<=creditW-g+yy+restG)
 (F:0<=i)
 (x:UX o g m i a R)
 (wa:GB g yy)
 (wb:0<=-zz\/0<=zz-4):
 0<=2*k-1*l-1*s+1*d+6*i+2*yy-1*R+1*creditW+4*kO:=by
 by_contra! wc
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.Ci
  (eba k l s a d o z i b yy R H T g e m π₀ xr yr uu zz kO creditW restG restX restE)
   jFN
  (jP 45 (jP 49 (bKD 0x44e55bf2a68a9b4fe09420776016638110e9081b64f25803c94c42d9c0f81d553736cd219815f88c6bfa5cccc9999999f4adba0a04b1211c072e18a189e8084c81401280b463144703e390eac3ccce36bb9750d002fe2b19e4e84ec9f4c740393f03c31632021400a081050444703cec564c9dd3fbd5002fe2018f817463342809913162e3be80112160c2096714ac2bf400060898e608e178834d189271764c2c11f88a5fe06183502330a062a0224baa40ec72608f8185b89c6ad09c53b9df408930a66240b87be3603a2020282cf30c70bc91ce89c89f85d4280bf89057ae54a8e2716954224b0584868c1009c4c5a171c9ff2288fcc031d43029ca9d0d7a0745ed60005984e09d1d662880b840005b82ce2b38411c6fba4762769a5437ba88c4fc17186083028d503f0224ba5aca957a427a3d5f4be2c083e030f91d56723c46f71abe0f9702be1611e22459a5a9c102620e97e3c590762ea0f10e7459f459f559f0bd7025a3c6a3a8e8221294300cf81ca1f784f622506c20a58592395eb3f64b0b1bc67c08bc561feb728cbb01954a8895b21a9702c8b66b010086c25812c8e86c47228101c8043714370828e37d648b312cc7bb2f8018e7513c7754a88890ab952a1a2588d1669282600f84de09989008137847e72becde3dfd7c117d4331bd52a1a242e0a140778fa81de73b4bbfa1912c8564c0818b07f71f4023d20e08c80b82b3cccc71bfbd1de23b0f78acc0a3c5319c9f9a3f027ee0d29fe8389486699d0a8380b067179036087126f31e38de4fde3809f903093f227e0a3c5217c4e49c047d3f218c90a663053f16c1385701c12c2b732c71fe73a609c93899e0a3c4215d52a62315b488206038178281c1a0d1cefb1d32b21f64750ac4f1898bb48e03813830300b09e124e77f1cf2eaaf50a047f8b986b418aac1ad1c20444e9c4010aa40fc4fce1fdf931d011e1086bd4370fd86b418aac1ad1c47c244e9c4010aa40fc4fce1fdf931e3811e1086bd4390fd86b062aef82040f01848310c43858e27d64c74044d59d42e0dfe60e42b63443e01817c6e44e84ed3f3009e8109c049bb84002622260191c6f27d4f723047e1a04ff952a32194c0605ac88424610285c22180c12ce1fe4a6711aab59f50c81f4448e87edef503017431930432c304300b9870cf0821053b81910c50c501703938df9e03a4867623177cb51140f13a2754e1de6027a044e049f708005889300c8e07a754fb3dd1823f0dc07025b) (bKD 0x3956b09d13b279809c48c0227024bb8c0262c449806471bd3e27059e1929f114fcc04e384138b724694be8114a124c00a671f404b8ce190008a718638df39c8f0dc51849f057e24a8f7972a54e641c77fe0074540ea0040b140ca4e241c77fe02e0ea0727ec6b80331369c260953a8304aa81f13e70ff29033aa0540a881a3a1b6a1ca6ea950d620671dff800d5543a82897a0d620671dff800c1a43a80102c60389398d70066bc12d671201a0ea0c12aa07c4f9c3fca40d0a8150ca09e9806da8787fa01d4059800014381e93cf24f3c940b04f40108114d124461e2340942848a1201c68b9131c1f72d279d2b39214fc15f8968fa5acbbf2a542644ca984f422c3c2408735a030138892a225ce1fcf2a6734678539821b6a1e9fe30c9c18b81806f54b10b846ca028207f08d807c30a4e713e965cb37a92862ea1fa2e5872902c5583354ae108491cae2901814ba15f9c4f95cab1d61cc15a6430b1ea2021e3a34643a5e8557972e4000092d22ae39b13440e5418925308e07b96bd3eee6ab8f404fcf302fe26a0ff952a1322654c27a1161e118439ad01809c4495112e70fe795339233c29cc10db50f4ff61a7062e06037c1709b2809b07f09b01f0c2a7395fcb6f54a17f50d4f7bcc3b60318c047860687a0158640b16c17e72be649828ea942cea199de30ed80c59603011e18072280561902c5b05f9caf9930c28eecea1a1dee93a5e8557972e40000b822ae39b13440e5418519028519108e07b96bd3b1e6ab8f404fcf302fe271ce4e89d5386b0d4628876263a07c2614e29c200624a727d3ba33d0c3057e1d1be2b)) (jP 57 (jP 48 (bKD 0x7eadd225e1349940622898480d41221b686c4441034964738bea044e4623587822f0e9c754a937ac51ae4cc8b3e5813689b5a8122634002080182404c200a702c0cb52c104060b18e2fc80a1008d3716b47015f129ef7a31a6301be040196116200fe3ae9312114101130850071c1f9fcc6d8c2fae348e01fe2945013e263cff1cbbd3bd77c053800850338f7083803f4867b8f14c3488cc74707fdb9dec861da0669de890c07f8be05b8a4ef8c8cb40d2bc842de021c44aa4e727d98c0a9083680af858e79e91ec06a010fc81e80f1880c181e08485c8c98458ec9c5fbd5f917b2658270a89884eb8888a345a80840d43d0446723d210044ca5d003100af858e7fc542a04160b9765c0a032233c0272101b8a6713e665959067fa910013f0e5c70285aa644cb5e490966100d8671125341080d0c2723e9a571a681d8984e986edf8894caa8024e001310747f38e8987a83c439d2a7a2a7b33bc84a08c01e2677054f02a76a2214b9038493c61005e0610e78e5bce07b3ba2a7f213c2a7822f15db7bd0532a5512e4cf58b27c596067233958c35211d010d3c2e09234582403d8962fc2f84ee717f503a44c367b45d44265deb920cf4833d5c371496851e81a600ce4e1a817c0f5e1fc9c82f891e049b824f86778f82f383f70f9a4b0386fb067a7af026f189af2644caf8134a2c042688535a014138892a225ce4fd331401c0024d83f50e93742d47b13d8fec8144080d674130d500e83000310ce028c386ce2ffd96b38bd89dd0ee09d4c4669cb7b45bdab99eb6b409e00384b886de117464578fd8218c816029e12de29d79c5f5bdcb99c73d60b7b15bdc5cac5c4057c6167cf89f0ee0941fab5e310940fe0bf85e0bc8d60ac713f5e4f9450dbd17ecbf0a7cc4165d123c819680701c405c61c6fd92755b0acc2263c91880918c2bbdc2408104190321c00310ce17ee54a4236d66194c3561d8fcc1c856c6887c0302fbd9167459d96799a122188b3220fa536c4e12a41c022c0603866399ce37acec54917a0bfc4535d7087808797f1430e6b822bfbb1e5f841e6b8180bc458b481d103aa6b081e057d61103160c7009580c74ac3605603c118e768e0f903440f388d03c12bb34605bc525dee2c5a8c8db8b80fe3cb282284648504432b032b3f383ef22027942d140a78816e1e2df42842843e00cb3aa54232e0947829a43a06380033c08c17395ea4582124a44d66602be1a00e7138ad82fc305098121be3648b897391fe4d0df134baa1689e3867c1c57605eae6b04a90a8d8b00a1d7157391fe4ab0708f89a47ea1c2bf324ca63077d27e423485c618e7e04302789804094283328e3fcd3d027c98e48f051e222ae9c9392503cc2748a0650004014c2550d0190961458a2c031a9c891c0fbdace85194a05be2415e59) (bKD 0x15a35e8bd117a359022f8e1a223624c204b3b8863252e244401d904f312e71bd17c117022e2c28bdd07823f014349716127b139e813acad3d08a428441c83b8a8042821127331c6f4f1234f1e047e1c1bfd227ac9313fa27f573056fa65f02249f0b290302780e7009814d9228b0c26a16a606a16a631e38de9fe32c6bbd79c09bc5891ee0e5e5cb833f9958168e2dbc4e59a5b82edf732e28955810a263bde71b84f31ecdbc66d99da3af0796deafec23780a2a0c0c293c92693011e8b015c04914b1012317360a0908024902124908e1749cd9c24593007f10481171223f8b3622a55eb25c989fe6d4e09feab3056f80cd2cbf02324942cb32181cf009c0a6e48b165026b13bf9c7c717c6604978cb8d77d79e04de2f46e3d89f63fd91144440759d1261d501741c001621ce03461e1b709f9d0decbace2fb13dd0f754024ec282924f27c9e535b5eb854c60331e71d0398bc8bce27d8fcdc1354f39b84b3c057c3a8be288487881858203a106072ff1d0e902d91a845139dc8a95139139dafc1e2210c0481c09e020170bf23f13f38ff601f31f32742f62fa87907a63f82671dce13920120420f81e008161f97e727e303ccf34eb7a86ac399d633c06fa3a12d34700917ce57d8b499e0579e0578570fd0a0a95186b831f24b7c24120603612c0786157393fc98083c28ca9b17a8690bb1345bb5044980b584d80f861138939c8fe30d09b041e11396a8667b8a19f051e928de44883a03b0f0906408e28e71ff49220223a12322b6a3a87707aa5430d781a30da41a390081dc09c08d0bce57d8c442840c361272d33aa1babec4d16ed4112602d60260362844e24e723f8c3426c107847e5aa199ee3c6ae1e7b4bbe884fd387a0af12b3e1ff97f9c7ff49d81d8987c45e96d5702be2018e9a4c047a7c04f09a45cc329584810c13c980825141b28e3f9b3849e0873247828e2140e2432486023e487b83a2034490852120e4102448f189ade1097912010340499893fe7cf8e37c86890c9219e6e7047e2ebfe9e84f50826f497a08a619112148e6e17012c7c0404214581428b118e3793e0968e7057e23bee35)) (bKD 0x2b6288a7a4dbd0530db936e536af6e10214122080aba11b276ac66a0cc06ba20801781818e9a38dfb73c0c26d1b6f817fae809f8ae3fb1318c7031913849ab1a8588e849a2282a718009c41603819e32e38df8cf3c69c2b382bf11a4f4a0d)))
  (_6 (_4 d4 n a0 w) (_4 r c1 a1 V) (_4 d2 b6 y A) (_4 b8 a7 b4 a9) (_4 v W b1 c2) (_4 D S M P) (_4 a4 E d0 c3) (_4 d6 d1 d3 b2) (_4 c9 K I b5) (_4 wd wg wi wh) (_4 wf wj we c) (_4 f B C G) (_4 J N L h) (_4 j p q t) (_4 u O Q U) (_4 F x wa (_2 wb wc)))
  (by decide+kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w kO:ℤ}
set_option maxHeartbeats 7000000 in
lemma mhy(r:Cell .aaD o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)(pr:aaj .aaD k l s a d o i b yy P R H T v)
 (A:ulN .aaD true true (k+4*H) o l a g yy R T v w kO):
 0<=2*k-1*l-1*s+1*d+6*i+2*yy-1*R+1*w+4*kO:=by
 have q:=bu0 r pr
 simp only[grade] at q
 have t:=r.data.site
 have r3:=r.bs
 have r5:=r.data.leading
 have r6:=r.data.middle
 have r7:=r.data.factor
 have x:=r.data.wronskian
 have r9:=r.data.plane
 have u:=r.data.plane_upper
 have E:=r.data.determinant
 have G:=r.data.OU
 have I:=r.data.source
 have B:=r.data.second_source
 have K:=r.data.denominator
 have p:=r.data.second_factor
 have L:=r.data.second_wronskian
 have M:=r.data.polar
 have C:=r.data.polar_lower
 have wa:=r.data.leading_odd
 have wb:=r.data.quartic
 have wc:=r.data.GW
 have N:=r.data.second_companion
 have wd:=r.data.parity37
 have O:=r.g0
 have wf:=r.g1
 have D:=r.node
 have c:=r.par
 have wg:=r.s0
 have j:=r.ke
 have wh:=r.lI
 have S:=r.h0
 have U:=r.hc
 have V:=r.tp
 have wi:=r.ro
 have wj:=r.one
 have F:=r.sharp
 have wk:=r.sharper
 have tr:=r.tr
 have red:=r.red
 have wl:=r.yr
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
 have n:=he
 subst zd
 obtain⟨x₀,y₀,u₀,z₀,hx,hy,hu,hz,det⟩:=A
 rw[show x₀=xr by omega,show y₀=yr by omega,show u₀=uu by omega,show z₀=zz by omega] at det
 simp only[unC,Bool.false_eq_true,ite_false,ite_true] at det
 obtain⟨a₀,a₁,a₂,⟨a₃,a₄,a₅,a₆,a₇⟩⟩:=det
 have _m0:(2*g+6*yy) % 8=0:=by clear*-j c n op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 have _m1:(zz) % 4=0:=by clear*-j c n op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 refine mL5 (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (kO:=kO) (creditW:=w) (restG:=((g-yy)%8)) (restX:=((xr)%8)) (restE:=((xr+yr+g-yy)%8)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear*-r3;omega
 ·clear*-t;omega
 ·clear*-t;omega
 ·clear*-S;omega
 ·clear*-U;omega
 ·clear*-hh;omega
 ·clear*-r5;omega
 ·clear*-;omega
 ·clear*-r9;omega
 ·clear*-u x;omega
 ·clear*-E;omega
 ·clear*-B p;omega
 ·clear*-B p;omega
 ·clear*-p r44 r6 r7;omega
 ·clear*-O;omega
 ·clear*-K;omega
 ·clear*-r45;omega
 ·clear*-V;omega
 ·clear*-u G x r9;omega
 ·clear*-C x;omega
 ·clear*-u C x r9;omega
 ·clear*-p N r43;omega
 ·clear*-p L F r43 x;omega
 ·clear*-x tr;omega
 ·clear*-ex;omega
 ·clear*-ex;omega
 ·clear*-ey;omega
 ·clear*-ey;omega
 ·clear*-eu;omega
 ·clear*-ez;omega
 ·clear*-previous;omega
 ·clear*-pa;omega
 ·clear*-pb;omega
 ·clear*-pe;omega
 ·clear*-ex ey je op we;omega
 ·clear*-;omega
 ·clear*-q;omega
 ·clear*-D r44 p t;omega
 ·clear*-j c n op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear*-t r7 r6 r5 I;omega
 ·clear*-D r44 p t;omega
 ·clear*-ez;omega
 ·clear*-t;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-_m0;omega
 ·clear*-_m1;omega
 ·clear*-j c n op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear*-j c n op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear*-j c n op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear*-_m0;omega
 ·clear*-j c n op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear*-j c n op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear*-j c n op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear*-j c n op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear*-j c n op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear*-j c n op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear*-j c n op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear*-j c n op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear*-j c n op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear*-t;omega
 ·clear*-M x;omega
 ·clear*-red;omega
 ·clear*-_m1;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.KV
end ProofsCompanionEightQ64
section ProofsCompanionPbPlus67
section UnitCompanionNrRoot68
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.KV
open O5
set_option maxRecDepth 19000
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w kO:ℤ}
end ProximityPrize.SubmissionBinaryLower.ubQ.KV
end UnitCompanionNrRoot68
section UnitCompanionPbPlus67
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.KV
open O5
set_option maxRecDepth 19000
private def Ux:=IZ jP (fun i=>[gYL,kTm,kHA,kTn,kTo,kTp,kTq,kTr,kTs,kTt,kBe,kTu,kDj,kTv,kHB,gQp,kTw].getD i gYL) (fun i=>[((fun t=>jD (t%268435456) (t >>> 28))),(wAx),(wDR),(wbT),(wAo),(wSy),(wWT),(wHy),(wGG),(wLX),(wBc),(wNJ),(wGQ),(wSo),(wA7),(wCM),(wA),(wJ),(wEh),(wNC),(wLY),(wAw),(wQU),(wDN),(wE2),(wTD)].getD i ((fun t=>jD (t%268435456) (t >>> 28)))) ((fun t=>jD (t%268435456) (t >>> 28))) 6 5 5
set_option maxHeartbeats 140000000 in
private lemma mOQ{k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (F:0<=i)
 (I:0<=-i+e)
 (w:0<=H)
 (A:0<=1-i-H)
 (b5:0<=-H+e)
 (P:0<=a)
 (h4:0<=a-z)
 (h8:0<=1-z)
 (b0:0<=m)
 (b3:sX o g m)
 (x:0<=k+2*i-m)
 (V:0<=-2*d+o)
 (c7:0<=1+2*d-o)
 (h:aab a d o i)
 (Q:0<=g)
 (c4:0<=s)
 (f0:0<=yy)
 (M:0<=-l+2*s-o)
 (h6:0<=-d+o-z+i)
 (y:0<=k+3*i+T)
 (b7:Go R e π₀)
 (n:Ip a i m π₀ e)
 (b9:sR l i m)
 (b1:CJ a i R m)
 (N:Dy k a R H xr)
 (f1:tC k a R H xr)
 (B:AD l a o R g yr)
 (a8:BL a o R T g uu)
 (h9:DV a o yy R g zz)
 (d6:GH xr yr)
 (p:GB xr yr)
 (f2:agg uu zz yr)
 (j:0<=1-R-T+v)
 (W:aGT k a z i b H v)
 (L:0<=1-rA)
 (a9:alD R T v rA)
 (b4:ajh k)
 (t:abz k)
 (D:Ms d)
 (U:aTN a o R rA)
 (S:oS H)
 (r:a3H k a d o i T v)
 (K:aqx e o d g)
 (E:0<=1-i)
 (J:0<=1-b)
 (G:EZ b i)
 (O:Xl k i m)
 (u:Rt xr)
 (C:bZO b a k R)
 (c:0<=(a+R)-1\/0<=0-(a+R))
 (f:0<=(a+R)+0\/0<=-1-(a+R)):
 0<=10*k+1*s+1*a-3*d+18*o-1*z+42*i-3*b+1*yy+10*H-18*T+19*v:=by
 by_contra! q
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.Ci
  (ebX k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA)
   jFP
  (jP 21 (jP 45 (Ux 0x5c9939d50bc84ee24b2843ec147ae2010020240080a3a220c3871ce8fd1c0e16c03d8165f15438279e96941219820418104bd66673fe6e267005937c09605700e9e0ce67500e15931001e85e42765192b88a66e47b87da08c06ce39c4739de49405af209fc271f90db0f5690810011a5487a18e77e22280a5dc5350a05f20a05185ca2b10b90320241f52a3a2320809725d01620926c61ec09e83e73f92e02d4fc6443a03bc0404e4836071a242ce7c201ff1ca38468200e183f94e22ce8fa3016b1de03fe01829201903900ff924180385202002283f491388b3a3e8405ac9700ff8060a4906c0ef009d041c04047ce428c87c0e182e061512ab01002b3a3f4140159507421682a8091ac98880e29) (Ux 0x3a9d2330bc4796b018b0618907d145913c01d3fa158f243e0057c2f2fc906660c183060c0573a1f428b4067a07bfb0428ac86060a01b1f0910c0034395ce87f0a2d019e81eff884129b08743e2e3272a0a3b922bb24a126002992641a6249d0f14a5742513d937240af85edef5702d0e743ee48de10d7414677cf18ad78c4f317c87ed8f1af9f83c5804cbf83c2e14c9580c7a73a9e575c7bf806607bc3d5f7d3a43617011e3d678ad8a7121f6401a79d4f5b63d23cc07f80711c88660f52a396aa5e315b7314e997623d5eb07e5c17094251ac0c35c0b357d720c315e743b1ec8fb078c7f2e24b81de21abd4a92130b897000b08114b096b19f3a9f3ca29602c50b4077c030524833071a254bb17a1fdee6bdf0e04e09cb28e8c97cb1177c28eb77d0477dc03fe29e0778789f32444c35dd56a8020845844280443101c6b1223e0459cff1ec9170dfd95b14c5a2722c0af88c8e4c0b2a076a7503a90e50085d603b242947af3a3e3b213b9cc5beceb03be02029262103b35ad2eb2091188c2203125c2662330400944c753d2e766a7c09c0ef8707ef270cc2f10e41ea9b0a0c50e0f64000644f3a7e8e03eb0f180f78625e362eb6ee7bd49bd43441a80749e74f807ef7011f01ee161b8cc2f72ea848530a0c48606e400064d73a7ed203fc96180ef8625e3f)) (Ux 0x9d69d483985f12726b00e2e0e18b83fc58b913e0474fe86b27243f0015f0d33f241189204b370939df6da6671505f1ea5491985e25e1025c283148842a40067e753e94b14b921b603be1797b96aa663ac496e21282c364969e0a0280202ad2c14f6711cefd898a1a2c342b70977f00af8777e39f27132c01c2e07062e07f8585c220a8c22f3a3f43805e593c42a1b5bd064b15f89baf02c160305f8382dca6c7c74be5c9ac0fc17e1950cabe519b8549f2d0002c080020c08e08693e116747e8402cb2d37403056443207a951d64ce7574bd91cf160c28d040891cf021489e73fe3e81754b827f01024900e41c8c8100fe4b011c0588249b13bb027a0f9d4e0b52258a5910e80ef01013920e41dc890b69e31398bcb9b9c7bdc44164a0f838d8204f8f9c04ce9f99af3c11c4015f0de9de017c74f3738f79f0b0c03092132b03c9f1e38501d9d2f2f5e77e0138402be1ccf9f48bedaf80c18f9fc1f109a0969249f07c6be9ec330f8e23b9d2f2dd75f7f809b8480af8912e31))
  (_6 (_q F I w) (_q A b5 P) (_q h4 h8 b0) (_4 b3 x V c7) (_q h Q c4) (_q f0 M h6) (_q y b7 n) (_4 b9 b1 N f1) (_q B a8 h9) (_q d6 p f2) (_q j W L) (_4 a9 b4 t D) (_q U S r) (_q K E J) (_q G O u) (_4 C c f q))
  (by decide+kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w kO:ℤ}
set_option maxHeartbeats 7000000 in
lemma ja6(r:Cell .pb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)(pr:aaj .pb k l s a d o i b yy P R H T v):
 0<=10*k+1*s+1*a-3*d+18*o-1*(a%2)+42*i-3*b+1*yy+10*H-18*T+19*v:=by
 have j:=ch5 r pr
 simp only[grade] at j
 have n:=r.data.site
 have r3:=r.bs
 have V:=r.data.leading
 have F:=r.data.middle
 have r7:=r.data.factor
 have r8:=r.data.wronskian
 have x:=r.data.plane
 have p:=r.data.plane_upper
 have u:=r.data.determinant
 have A:=r.data.OU
 have B:=r.data.source
 have q:=r.data.second_source
 have C:=r.data.denominator
 have c:=r.data.second_factor
 have wa:=r.data.second_wronskian
 have wb:=r.data.polar
 have D:=r.data.polar_lower
 have wc:=r.data.leading_odd
 have E:=r.data.quartic
 have wd:=r.data.GW
 have wf:=r.data.second_companion
 have wg:=r.data.parity37
 have G:=r.g0
 have wh:=r.g1
 have I:=r.node
 have K:=r.par
 have L:=r.s0
 have t:=r.ke
 have wi:=r.lI
 have M:=r.h0
 have N:=r.hc
 have O:=r.tp
 have S:=r.ro
 have U:=r.one
 have wj:=r.sharp
 have wk:=r.sharper
 have tr:=r.tr
 have red:=r.red
 have wl:=r.yr
 have hh:=r.hh
 have la:=r.large
 obtain⟨r43,r44,r45,r46,r47,dy⟩:=r.ze rfl
 obtain⟨J,W,je,we,op⟩:=ahE r.raw rfl
 simp only[Tag.FL,VG.DJ] at op
 obtain⟨previous,Ext,old₁,old₂⟩:=pr.2 rfl
 obtain⟨pb,pc⟩:=old₁ true
 obtain⟨pa,pd⟩:=old₁ false
 simp only[Tag.FL,score,ufZ,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 have pe:=old₂ (by simp[Tag.FL])
 simp only[Tag.FL,uey] at pe
 obtain⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 have na:=he
 subst zd
 refine mOQ (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R+T)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear*-n;omega
 ·clear*-n;omega
 ·clear*-M;omega
 ·clear*-N;omega
 ·clear*-hh;omega
 ·clear*-V;omega
 ·clear*-V;omega
 ·clear*-;omega
 ·clear*-x;omega
 ·clear*-p r8;omega
 ·clear*-u;omega
 ·clear*-q c;omega
 ·clear*-q c;omega
 ·clear*-c r44 F r7;omega
 ·clear*-G;omega
 ·clear*-L;omega
 ·clear*-C;omega
 ·clear*-r45;omega
 ·clear*-n B q c r44 V F r7;omega
 ·clear*-O;omega
 ·clear*-S;omega
 ·clear*-c E r44 F r7 x;omega
 ·clear*-p A r8 x;omega
 ·clear*-p D r8 x;omega
 ·clear*-ex;omega
 ·clear*-ex;omega
 ·clear*-ey;omega
 ·clear*-eu;omega
 ·clear*-ez;omega
 ·clear*-tx;omega
 ·clear*-tz;omega
 ·clear*-tv;omega
 ·clear*-ex ey je op we;omega
 ·clear*-pe;omega
 ·clear*-;omega
 ·clear*-ex ey je op we;omega
 ·clear*-t;omega
 ·clear*-t;omega
 ·clear*-;omega
 ·clear*-eu na;omega
 ·clear*-;omega
 ·clear*-j;omega
 ·clear*-I r44 c n;omega
 ·clear*-n;omega
 ·clear*-r3 n;omega
 ·clear*-r3 n;omega
 ·clear*-u;omega
 ·clear*-t K c na;omega
 ·clear*-U;omega
 ·clear*-;omega
 ·clear*-;omega
