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
section UnitCompanionNrFlat67Part1
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
private def bKA:=tree85 jP (fun i=>[jGWt,jGym,jGyn].getD i jGWt) (fun i=>[(wA),(wJn),((fun t=>jD (t%268435456) (t >>> 28))),(wFY),(wCB),(wB2),(wDa),(wEs),(wFK),(wNl),(wQn),(wGU),(wHL),(wJ),(wCp),(wJq),(wXw)].getD i (wA)) (wA) 6 2 5
set_option maxHeartbeats 14000000 in
theorem uDkj {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (M:0<= i)
 (j4:0<= b)
 (U:0<= -i+e)
 (a4:0<= H)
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
 (x:0<= -d+P)
 (rowX63:0<= d+P)
 (p:0<= k+3*i+T)
 (s3:bZBl R e π₀)
 (L:bZAh T π₀)
 (d6:bZN a i m π₀ e)
 (a3:bZm l i m)
 (b8:bZAK a i R m)
 (c:bZG s R zd T g₁)
 (b4:bZKc a d o R g g₁)
 (b7:bZj k a R H xr)
 (b2:bZl l a o R g yr)
 (B:bZh l a o R g yr)
 (J:bZAs a o R T g uu)
 (r:bZF3 a o yy R g zz)
 (n3:bZ9 xr yr)
 (C:0<= yr-uu)
 (F:bZL k l s a d o z i b P)
 (d2:0<= yy+v-g+rA)
 (c9:0<= yy+v-g+zz+rB)
 (e1:bZAB d)
 (j8:0<= -g)
 (n9:bZH H)
 (e9:0<= yy+g-rA)
 (q2:0<= g-g₁)
 (r9:bZk d g₁ P)
 (l9:0<= -k+a-z-2*i)
 (r7:bZY k o T g₁)
 (m4:bZOJ a o T g₁ rB)
 (score61:bZt k l s a d o z i b P R v yy)
 (score62:bZX k l s a d o z i b yy P R T v)
 (ud6:bZBY o d)
 (ubT:0<= 1-i)
 (ubU:0<= 1-b)
 (ub5:bZA1 k i m)
 (ubg:bZb e g₁ o d)
 (ucA:0<= (s)-(1))
 (ub1:bZO b a k R)
 (ubb:bZQ a z)
 (pluspolar62:bZM o g m i a R)
 (plusrootb157:0<= 0-(R-T))
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (ebc k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB)
   jFAW
  (bKA 0x30619366c73022d807e9658a086d0e286252486849f4d46d2711689db75616a0405307399c71e077c3ec0c713a1cc06f88e046fc023fa7b4049b1c79b857c387a0bca9ce672db26819edf031c3d7fd5ab56ad5a8739d6fdc600a774355181820c0c035bca054f1c7b35840b500384f093f0309024af24863ece67d67807688aae6a7e00511644451771f19b30869083a3fbcf80559e1b21a8060740bb200ff8b43e7a743ea1eb1d39ce5c299cde8d6019fcc0c70c97c4d062f9d034f7008fb89e5bb0d3011a62393e123c3e4395087292ce871da067acf031c4557d9b150cf83d33e56c5541e9b11672f4c4c593d3435639b00261550210a1572d17ef6cffc2973887e0aa19cbfb74077d5cb55400578c89fab56ad5aa44f4f9b0bc1bedcf16f895c9becb63d4837c40e122746ff41703968399b47c6a472fd5c110039e44eb5202bc57475401fd007d98f125c01f82363811ce503f089d8074c1b397c983a073e746c0af0fcfd0a14b807f0ec43e61c454a1d17c4d80a0bdc21c11466bd15fb48b0b66b263dc72fda85680e79af5ee02bc55371c8ab437674033dc023ee2796e00fc223750e16797c1bf0f93f688732586ece5f69db1a067d9e8dd02bc4f2f34ee8221ee8dc2780b0ee02c02a0c1021c47059e05822037e110973221c64b0304e5f9d66380cfd9e460815f1609f4236740d3dc023ee2796ec69808d311c2cf2f837e1f239510e64b3a1ced033ecf031c451fd5ab56ad525c299ba3d066cc4c7d20fb0615cab82b218f24439f84c7e15119ccfbce675d31f8073cc7818e02ce72a298bac3643500c0e28be01fbb78ba3a78968437071cfca61c2c2c54ce6743046073e7818e1c878e3441800c0e35)
  (_zz8 (_zz7 M j4 U a4 j N d4) (_zz7 a9 Q w e2 b9 b0 b1) (_zz7 b3 a1 x rowX63 p s3 L) (_zz8 d6 a3 b8 c b4 b7 b2 B) (_zz7 J r n3 C F d2 c9) (_zz7 e1 j8 n9 e9 q2 r9 l9) (_zz7 r7 m4 score61 score62 ud6 ubT ubU) (_zz8 ub5 ubg ucA ub1 ubb pluspolar62 plusrootb157 bad62))
  (by decide +kernel)
set_option maxHeartbeats 14000000 in
theorem uDkk {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (M:0<= i)
 (j4:0<= b)
 (U:0<= -i+e)
 (a4:0<= H)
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
 (x:0<= -d+P)
 (rowX63:0<= d+P)
 (p:0<= k+3*i+T)
 (s3:bZBl R e π₀)
 (L:bZAh T π₀)
 (d6:bZN a i m π₀ e)
 (a3:bZm l i m)
 (b8:bZAK a i R m)
 (c:bZG s R zd T g₁)
 (b4:bZKc a d o R g g₁)
 (b7:bZj k a R H xr)
 (b2:bZl l a o R g yr)
 (B:bZh l a o R g yr)
 (J:bZAs a o R T g uu)
 (r:bZF3 a o yy R g zz)
 (n3:bZ9 xr yr)
 (C:0<= yr-uu)
 (F:bZL k l s a d o z i b P)
 (d2:0<= yy+v-g+rA)
 (c9:0<= yy+v-g+zz+rB)
 (e1:bZAB d)
 (j8:bZH g)
 (n9:bZH H)
 (e9:0<= yy+g-rA)
 (q2:0<= g-g₁)
 (r9:bZk d g₁ P)
 (l9:0<= -k+a-z-2*i)
 (r7:bZY k o T g₁)
 (m4:bZOJ a o T g₁ rB)
 (score61:bZt k l s a d o z i b P R v yy)
 (score62:bZX k l s a d o z i b yy P R T v)
 (ud6:bZBY o d)
 (ubT:0<= 1-i)
 (ubU:0<= 1-b)
 (ub5:bZA1 k i m)
 (ubg:bZb e g₁ o d)
 (ucA:0<= (s)-(1))
 (ub1:bZO b a k R)
 (ubb:bZQ a z)
 (pluspolar62:bZM o g m i a R)
 (plusrootb157:0<= 0-(R-T))
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 obtain j8|j8:=j8
 .exact uDkj M j4 U a4 j N d4 a9 Q w e2 b9 b0 b1 b3 a1 x rowX63 p s3 L d6 a3 b8 c b4 b7 b2 B J r n3 C F d2 c9 e1 j8 n9 e9 q2 r9 l9 r7 m4 score61 score62 ud6 ubT ubU ub5 ubg ucA ub1 ubb pluspolar62 plusrootb157 bad62
 .rcases c with c|c|c
  .linarith only[c,ucA]
  .linarith only[B,C,J,M,N,Q,rowX63,a1,a4,b1,b4,b8,b9,bad62,c,c9,d4,j8,m4,p,ubU,ucA,r]
  .linarith only[B,C,J,N,rowX63,a4,b1,b4,b9,bad62,c,c9,j8,l9,m4,p,ubU,ucA,plusrootb157,r,w,x]
set_option maxHeartbeats 14000000 in
theorem uDkv {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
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
 (x:0<= -d+P)
 (rowX63:0<= d+P)
 (p:0<= k+3*i+T)
 (s3:bZBl R e π₀)
 (L:bZAh T π₀)
 (d6:bZN a i m π₀ e)
 (a3:bZm l i m)
 (b8:bZAK a i R m)
 (c:bZG s R zd T g₁)
 (b4:bZKc a d o R g g₁)
 (b7:bZj k a R H xr)
 (b2:bZl l a o R g yr)
 (B:bZh l a o R g yr)
 (J:bZAs a o R T g uu)
 (r:bZF3 a o yy R g zz)
 (n3:bZ9 xr yr)
 (C:0<= yr-uu)
 (F:bZL k l s a d o z i b P)
 (d2:0<= yy+v-g+rA)
 (c9:0<= yy+v-g+zz+rB)
 (e1:bZAB d)
 (j8:bZH g)
 (n9:bZH H)
 (e9:0<= yy+g-rA)
 (q2:0<= g-g₁)
 (r9:bZk d g₁ P)
 (l9:0<= -k+a-z-2*i)
 (r7:bZY k o T g₁)
 (m4:bZOJ a o T g₁ rB)
 (score61:bZt k l s a d o z i b P R v yy)
 (score62:bZX k l s a d o z i b yy P R T v)
 (ud6:bZBY o d)
 (ubT:0<= 1-i)
 (ubU:0<= 1-b)
 (ub5:bZA1 k i m)
 (ubg:bZb e g₁ o d)
 (ucA:bZn s)
 (ub1:bZO b a k R)
 (ubb:bZQ a z)
 (pluspolar62:bZM o g m i a R)
 (plusrootb157:0<= 0-(R-T))
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 obtain ucA|ucA:=ucA
 .linarith only[B,C,F,J,M,Q,rowX63,a0,a4,a9,b0,b1,b9,bad62,c9,d4,j,j4,m4,ucA,plusrootb157,r,score62]
 .exact uDkk M j4 U a4 j N d4 a9 Q w e2 b9 b0 b1 b3 a1 x rowX63 p s3 L d6 a3 b8 c b4 b7 b2 B J r n3 C F d2 c9 e1 j8 n9 e9 q2 r9 l9 r7 m4 score61 score62 ud6 ubT ubU ub5 ubg ucA ub1 ubb pluspolar62 plusrootb157 bad62
set_option maxHeartbeats 14000000 in
theorem uDk6 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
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
 (x:0<= -d+P)
 (rowX63:0<= d+P)
 (p:0<= k+3*i+T)
 (s3:bZBl R e π₀)
 (L:bZAh T π₀)
 (d6:bZN a i m π₀ e)
 (a3:bZm l i m)
 (b8:bZAK a i R m)
 (c:bZG s R zd T g₁)
 (b4:bZKc a d o R g g₁)
 (b7:bZj k a R H xr)
 (b2:bZl l a o R g yr)
 (B:bZh l a o R g yr)
 (J:bZAs a o R T g uu)
 (r:bZF3 a o yy R g zz)
 (n3:bZ9 xr yr)
 (C:0<= yr-uu)
 (F:bZL k l s a d o z i b P)
 (d2:0<= yy+v-g+rA)
 (c9:0<= yy+v-g+zz+rB)
 (e1:bZAB d)
 (j8:bZH g)
 (n9:bZH H)
 (e9:0<= yy+g-rA)
 (q2:bZBH g g₁)
 (r9:bZk d g₁ P)
 (l9:0<= -k+a-z-2*i)
 (r7:bZY k o T g₁)
 (m4:bZOJ a o T g₁ rB)
 (score61:bZt k l s a d o z i b P R v yy)
 (score62:bZX k l s a d o z i b yy P R T v)
 (ud6:bZBY o d)
 (ubT:0<= 1-i)
 (ubU:0<= 1-b)
 (ub5:bZA1 k i m)
 (ubg:bZb e g₁ o d)
 (ucA:bZn s)
 (ub1:bZO b a k R)
 (ubb:bZQ a z)
 (pluspolar62:bZM o g m i a R)
 (plusrootb157:0<= 0-(R-T))
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 obtain q2|q2:=q2
 .exact uDkv M j4 U a4 a0 j N d4 a9 Q w e2 b9 b0 b1 b3 a1 x rowX63 p s3 L d6 a3 b8 c b4 b7 b2 B J r n3 C F d2 c9 e1 j8 n9 e9 q2 r9 l9 r7 m4 score61 score62 ud6 ubT ubU ub5 ubg ucA ub1 ubb pluspolar62 plusrootb157 bad62
 .rcases c with c|c|c
  .linarith only[F,M,Q,a0,a4,a9,b3,b8,bad62,c,c9,d4,j,m4,p,ubU,q2,r,w,x]
  .linarith only[F,N,Q,a1,a4,a9,b1,b3,b8,b9,bad62,c,c9,d4,m4,p,ubT,ubU,q2,r,w,x]
  .linarith only[F,Q,a3,a4,a9,b3,b8,bad62,c,c9,d4,j,m4,p,ubT,ubU,plusrootb157,q2,r,x]
set_option maxHeartbeats 14000000 in
theorem uDlH {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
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
 (x:0<= -d+P)
 (rowX63:0<= d+P)
 (p:0<= k+3*i+T)
 (s3:bZBl R e π₀)
 (L:bZAh T π₀)
 (d6:bZN a i m π₀ e)
 (a3:bZm l i m)
 (b8:bZAK a i R m)
 (c:bZG s R zd T g₁)
 (b4:bZKc a d o R g g₁)
 (b7:bZj k a R H xr)
 (b2:bZl l a o R g yr)
 (B:bZh l a o R g yr)
 (J:bZAs a o R T g uu)
 (r:bZF3 a o yy R g zz)
 (n3:bZ9 xr yr)
 (C:0<= yr-uu)
 (F:bZL k l s a d o z i b P)
 (d2:0<= yy+v-g+rA)
 (c9:0<= yy+v-g+zz+rB)
 (e1:bZAB d)
 (j8:bZH g)
 (n9:bZH H)
 (e9:0<= yy+g-rA)
 (q2:bZBH g g₁)
 (r9:bZk d g₁ P)
 (l9:bZCL k a z i)
 (r7:bZY k o T g₁)
 (m4:bZOJ a o T g₁ rB)
 (old62:bZAS k l s a d o z i b P R v yy)
 (score61:bZt k l s a d o z i b P R v yy)
 (score62:bZX k l s a d o z i b yy P R T v)
 (ud6:bZBY o d)
 (ubT:0<= 1-i)
 (ubU:0<= 1-b)
 (ub5:bZA1 k i m)
 (ubg:bZb e g₁ o d)
 (ucA:bZn s)
 (ub1:bZO b a k R)
 (ubb:bZQ a z)
 (pluspolar62:bZM o g m i a R)
 (plusrootb157:0<= 0-(R-T))
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 obtain l9|l9:=l9
 .exact uDk6 M j4 U a4 a0 j N d4 a9 Q w e2 b9 b0 b1 b3 a1 x rowX63 p s3 L d6 a3 b8 c b4 b7 b2 B J r n3 C F d2 c9 e1 j8 n9 e9 q2 r9 l9 r7 m4 score61 score62 ud6 ubT ubU ub5 ubg ucA ub1 ubb pluspolar62 plusrootb157 bad62
 .rcases c with c|c|c
  .linarith only[B,C,F,J,M,a0,a3,a4,a9,b1,b4,b9,bad62,c,c9,e2,j,j4,l9,m4,old62,plusrootb157,r]
  .linarith only[B,C,F,J,M,N,Q,a1,a4,a9,b1,b4,b8,b9,bad62,c,c9,j,l9,m4,old62,plusrootb157,r,x]
  .linarith only[B,C,F,J,M,N,a4,a9,b4,b8,bad62,c,j,j4,l9,old62,plusrootb157,w]
private def bKB:=tree85 jP (fun i=>[jGyo,jGyp,jGWu,jGWv,jGWw,jGyq,jGDp,jGWx].getD i jGyo) (fun i=>[(wDs),(wEh),(wG7),(wDW),(wEe),(wCC),(wCV),(wCZ),(wH3),(wNZ),(wBk),(wGf),(wJA),(wEj),(wCw),(wFl),(wTF),(wDM),(wAp),(wA1),((fun t=>jD (t%268435456) (t >>> 28))),(wC),(wah),(wBv),(wDI),(wDv),(wEs),(wHW),(wKw),(wEi),(wJm),(wCh),(wEH),(wKT),(wDA),(wA),(wBJ),(wZA),(wCi),(wBQ),(wIA),(wMT),(wBE),(wK9)].getD i (wDs)) (wDs) 7 3 6
set_option maxHeartbeats 14000000 in
theorem uDlS {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ P rA rB:ℤ}
 (M:0<= i)
 (U:0<= -i+e)
 (d0:0<= 1-e)
 (a4:0<= H)
 (a0:0<= a)
 (j:0<= a-z)
 (d1:0<= z)
 (N:0<= 1-z)
 (d4:0<= m)
 (a9:bZAT o g m)
 (w:0<= -2*d+o)
 (e2:0<= 1+2*d-o)
 (b9:0<= 1-y)
 (b0:0<= g₁)
 (b1:bZBk a o i y)
 (b3:0<= g)
 (n:0<= yy)
 (x:0<= -d+P)
 (rowX63:0<= d+P)
 (p:0<= k+3*i+T)
 (L:bZAh T π₀)
 (d6:bZEV i e m π₀)
 (a3:bZm l i m)
 (c1:bZBj b a k i m)
 (I:bZd b m k i)
 (c:0<= -s-T-g₁)
 (b4:bZKc a d o R g g₁)
 (A:bZAF g a d i e m g₁)
 (b7:bZj k a R H xr)
 (b2:bZl l a o R g yr)
 (B:bZh l a o R g yr)
 (J:bZAs a o R T g uu)
 (r:bZF3 a o yy R g zz)
 (n3:bZ9 xr yr)
 (C:0<= yr-uu)
 (q:0<= 1+yy+v-g)
 (K:bZFx yy v g zz)
 (c0:bZFv yy v g xr yr zz)
 (F:bZL k l s a d o z i b P)
 (d2:0<= yy+v-g+rA)
 (c9:0<= yy+v-g+zz+rB)
 (e1:bZAB d)
 (j8:bZH g)
 (n9:bZH H)
 (e9:0<= yy+g-rA)
 (r9:bZk d g₁ P)
 (l9:bZCL k a z i)
 (q4:bZKl k o yy R g rA)
 (r7:bZY k o T g₁)
 (m4:bZOJ a o T g₁ rB)
 (score61:bZt k l s a d o z i b P R v yy)
 (score62:bZX k l s a d o z i b yy P R T v)
 (ubc:bZC a e i m k z)
 (ud6:bZBY o d)
 (ubT:0<= 1-i)
 (ubU:0<= 1-b)
 (ucX:bZAl e g y)
 (ubk:bZR e g₁ o d)
 (ubg:bZb e g₁ o d)
 (ubZ:bZi P d g g₁)
 (pluslocal67:bZg e i a m y o d)
 (ubb:bZQ a z)
 (pluspolar62:0<= 2*o+4*g-3*m)
 (plusrootb157:bZJH R T)
 (plusrootb158:bZBV R T)
 (plusrootb159:bZCZ R T)
 (plusrootb160:bZDM R T)
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (ebb k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ P rA rB)
   jFAX
  (jP 27 (bKB 0x18181943960d43300be0271651608a8e7dcb04b1169b9f31aaca310ccb01e0f275b26b606388c4f2e2e28e6f0832c0af9f008ff14afd9977b0d822e4274ba2a09654f3b1e5e43a1e40fe05f88647747419b81803f4010fe9e4e0e5beb418182dc7a6f807e5e3c19cb0e37f021ee611c0bf1087e31b81ce4d4f4784cbe667908301804b81b04e03f0538e0e37d3c0f78fc8861602fe218dc63703b3d1e132f999e420c06012e064a7b89c07e0a71339c6f2681ef1f910c2c05fc441bae3434344071331d011f21f149f0be013e09c46fc7301300c385f0ebf0fe2e607e029e198703e7a21a47f888fc0a02f146008f3a1d265304a37d8f2736f2f448f014ca6808dff1805f4db0012ff2880c71084ee67866019df008efa93e5f027c4e8dfbd836041cbe75f9fd4e72a7820471cbffa86025cff447818e2807c2733c3300cef80477d49f2f813e2746fdec1b020e5f3afcfea73953c10238e5ffd487025cff447818e2887dd1d10d8107a81028241e010805bc502f61e1ef3007012ce47cfaccc8f891e03a0bb8de079cbd4fa3e1397e667c860401006dc0ebd8447053c5038df4fd90e04bc7f2b80c788e0f10d9bc8e09178cce2013f80894e3600047c4a613338df33599c87c5580e40e1b) (jP 24 (jP 42 (bKB 0x181a1a1a0d28033ba39b83a13cb813c09e37ecccf991cba104f829c904e6738b25300ee2f447031c4743bccf86300cefc023bf527e5f813f13d1bfbd41a810b97e757cff537e54f82827c72fff306a77c08f23e0638ac7fe67806f7c023bea9f2f827c4e9bf6c0301272f8a7cc7cfeb787e14f2c0584e5f63bcc05fa3c0c7138efe67c1180677e011dfaa7e5f827e27a6fedd03a0a5cbf11e3af9feb7c69f11063f397ff9c3017e8f818e299bdd1d2198163908a4286209385c0270488de380200630b873e7b0340530c0e37fcf37891e04433b30cce050c74808cf219e080c3f382cf03ce03cc45a78de403c804fb85862e0c599819f0110e1790e37e39ef327c776c0c05f78df010f9fa3f3fe6dfca70680d01d38fe3e7dcbf1a7c5ff38df4ac90eb0ff1fe48f818f120ae0d) (jP 60 (bKB 0xd0d0d04b248e09098c04c04a3759e21d83222029122713c2b9d9b88911031e018292e1fa9c7c61c17598d18c86c09fc71813f813f3360dfe6a5414a97f01b121f5d963e434fcb859c3fb1af8fc0c79e3247e063c5e4fd8d7019fbc4a78de053c3b0ae2a7cfe07c089c2f1a60fc09853211e29b916387e21d6f96bf887235c0c78a89718ce0231e87953c5e04f09937ce409031c5e22017c084b8e9cb6387ea6fc4cddf123818f1211e07) (jP 60 (bKB 0x2d3434343939560a2b24d81264610645309de3501de03ba53e7405017388bfafb808703c245884f423e44fe2fc8d7031e2837e1e21cb0080957a90033b466c1a272c1382737b4e13ac66ef130698b2717f500ff1e0023cea46063884d7b35c067de4a79bc14f1d8ae54fbf83e089e2609f84c53423ca6e041c5e5803f5bf5e4d780ee43a35c0c71519e86501186418640f42b0740e2539b00c04aad7ac46fa171c5fa1f065892e58b4031e21afdc9c9d1d1ba580677008ee8e09e5c13c13cdf7c1c18e0c2c1d0cdc7c69c40e2fb15f03dcbd23818e2331d2f4f4219404619061903d0ac1d03894e6c03012a386be85c713e20a09eed824b924b4031e222fcfe63782c6019db7108d9b7011d13fe5b704ff89fd37fee3208c8316e72f023d08f3bfce9fe26c1c4ee7847e01dd2f011e93f48ff031c6c5b8cc7019e796e2786e0988e46fb501402dcdec992e7987c389eb023d47e02fbe44780ee53a8c06389c1f878872c020255e1b) (bKB 0xf0f0f0f0f0d0d0d105111f090c04426200980946e6000431d50948a37fe104b91927c3c88818f0ea9f00e8e869134033a0804741429043650410d8864bcee3823821396b0292fef42852598da8946ff859e10ebac700dff2018e2e51da2c033bc023bd49e5e04f1333837dd82c0972f5da97ca9c0046387fe33fb701be47031c479fa132019ea011ea8d0599a82cc1667ddadc2dd11c3493e4c7eb2413795fd37fc6b8bbc1031d029420638a5371164314985804c10360371c02009c2c38e1a18049854888dffc8674f093712381025e63380cfbc4de2f03784c2716f9d01405b83c8bef70b3890081c3f99d7e63f9e247031e2349cb1aed7d0f88f121e37810f0ec238a9f3e81d02471bc7cf897ea478b6e0a04b1c3f4ddc9f94bc08f9ae063c564bba3a43c43a00d1fd2c033b804774704f2e09e09e6fbe0e0c706160e866e3e34e206c717af81ee5e91c0c71198ed0d0d04b248e09098c04c04a3759e21e88880a4489c4f042a9d9b88911031e018292e1fa9e94033f008fd539e09c136c37b5214ae67eeb3c69ade70f91b371818e7d23031c408b899a7018e2c27916f33c0b786629ca17bb817018385681d598b7140e71be314ca77c04f41e03b9075ac0638ac7f2cd7024033de011ef124e71bc2704d2777705c0ef944de7be9bee8d1c3f389bb4b7031c835780c713c3ed0d0d0e1d2592470484c60260251bacf10ec1911014891391e14cecdc4488818f00c14970fd4ee1d3e61c2e8067c6011f1a1b04fe71827f04fd9b0dfed4a852abf81b243f7659f234fd70b38fec6bc7e0639e348fc0c71760f8ce033ef1378bc0de1309c5be7405016e0c0084806c4125c030339c6f41df663fa8247031e2523dc3a2c6bb6f45e1247386f04e04c93b9dc0b80ef8a2274193afa37dc8d1c3f7468c9a8733b9915e031e27a5c59ae033ef253cde0a78ec572a7dfc1f044e2f34c3f04c53423ca6e0412c70fade047b5e03b90e8d7031c5467bd3d5e91e019e7c40da7c01cc5c0efccf81df8ef3370a7f78818812ae6fc09c8dfc04f7df13c336385c8fc6181072c746be0638c50f8074744699c067d706e0b3cd7059e0b3cfbefc0780e0e48f86e49fe9af779c321ee37fc791075cc07b9574a1c0c7158fed2c033b804774704f2e09e09e6fbe0e0c706160e8665ee9c40d8e17f25f03dcbd23818e23b1fe974033e3008f8d0d827f38c13f827ecd86ff641410518fcff036487e97f74fd651bfe1cbc96e01ee78d23f031c5b839d38019fe011fea9f3f04f827b238dfbe07031e200e24051c210bee9e70bcc8de087f091e063898ffcae3434343939560a22808f0248c0121191fc900fe3a212a7de19bb74ca69d67079908ea2f136027a1c0774da35818e26bfc96491c1213180980946eb3c43b06444052244e3f8543b3711222063c030525c3f538895601090701086e3006e03693a66e06e42a78f5e2fa10635270fe9de365b8b48b40c788ef708b18d9301d07293e27013e027a3ae65181462804970f8bee0f58c6e70fe6f78255b7327f8852d80c78a2ef19b80cff2379f0378139726fb40409b8f3701f8713327a338e1c5e4701bcfed1e03b89d11c0c7135ce47)))) (bKB 0xc04745bb7dcc0200b06b80476baa7b96b827b89e998c374da8e851d5093fcaa545c2379e5581501e4fe12c63031c5aaf9717155337007e8e00043f9379f06f04e5cb7d9482916e3ce417c4b17967283ade3c077f2871202fc4963f3784196057cf8047f8a57eccbbd86c117213a5d1504b2a79d8eb721c08f1e40fe05f88a476376fa3cfe6df290402018e060b1bfb9781829c094f379b925823817f0e6ae09)))
  (_zz8 (_zz8 M U d0 a4 a0 j d1 N) (_zz8 d4 a9 w e2 b9 b0 b1 ⟨b3,n⟩) (_zz8 x rowX63 p L d6 a3 c1 I) (_zz8 c b4 A b7 b2 B J ⟨r,n3⟩) (_zz8 C q K c0 F d2 c9 e1) (_zz8 j8 n9 e9 r9 l9 q4 r7 ⟨m4,score61⟩) (_zz8 score62 ubc ud6 ubT ubU ucX ubk ubg) (_zz8 ubZ pluslocal67 ubb pluspolar62 plusrootb157 plusrootb158 plusrootb159 ⟨plusrootb160,bad62⟩))
  (by decide +kernel)
private def bKC:=tree85 jP (fun _=>(wA4 0)) (fun i=>[(wA4),((fun t=>jD (t%268435456) (t >>> 28))),(wDa),(wCi),(wC),(wCw),(wHR),(wLz),(wLl),(wDM),(wAp),(wA),(wA1),(wBS),(wNQ),(wC5),(wFh),(wCZ),(wA8),(wJE),(wHb),(waZ),(wGs)].getD i (wA4)) (wA4) 6 1 5
set_option maxHeartbeats 14000000 in
theorem uDld {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ P rA rB:ℤ}
 (M:0<= i)
 (U:0<= -i+e)
 (d0:0<= 1-e)
 (a4:0<= H)
 (a0:0<= a)
 (j:0<= a-z)
 (d1:0<= z)
 (N:0<= 1-z)
 (d4:0<= m)
 (a9:bZAT o g m)
 (w:0<= -2*d+o)
 (e2:0<= 1+2*d-o)
 (b9:0<= 1-y)
 (b0:0<= g₁)
 (b1:bZBk a o i y)
 (b3:0<= g)
 (n:0<= yy)
 (x:0<= -d+P)
 (rowX63:0<= d+P)
 (p:0<= k+3*i+T)
 (L:bZAh T π₀)
 (d6:bZEV i e m π₀)
 (a3:bZm l i m)
 (c1:bZBj b a k i m)
 (I:bZd b m k i)
 (c:0<= -s-T-g₁)
 (b4:bZKc a d o R g g₁)
 (A:bZAF g a d i e m g₁)
 (b7:bZj k a R H xr)
 (b2:bZl l a o R g yr)
 (B:bZh l a o R g yr)
 (J:bZAs a o R T g uu)
 (r:bZF3 a o yy R g zz)
 (n3:bZ9 xr yr)
 (C:0<= yr-uu)
 (q:0<= 1+yy+v-g)
 (K:bZFx yy v g zz)
 (c0:bZFv yy v g xr yr zz)
 (F:bZL k l s a d o z i b P)
 (d7:0<= 1-rA)
 (d2:0<= yy+v-g+rA)
 (c9:0<= yy+v-g+zz+rB)
 (e1:bZAB d)
 (j8:bZH g)
 (n9:bZH H)
 (e9:0<= yy+g-rA)
 (r9:bZk d g₁ P)
 (l9:bZCL k a z i)
 (q4:bZr k o yy R g rA)
 (r7:bZY k o T g₁)
 (m4:bZOJ a o T g₁ rB)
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
 (ubZ:bZi P d g g₁)
 (pluslocal67:bZg e i a m y o d)
 (ubb:bZQ a z)
 (pluspolar62:0<= 2*o+4*g-3*m)
 (plusrootb157:bZJH R T)
 (plusrootb158:bZBV R T)
 (plusrootb159:bZCZ R T)
 (plusrootb160:bZDM R T)
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 obtain q4|q4:=q4
 .exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
    (ebb k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ P rA rB)
   jFAY
    (bKC 0x172e68200a092e0ec2a4a814aa04ba25c0972b966c836568881a46908d9244b3cdc8d533817e235bf307b0f76226a6b17b4f70652f7009f38f43e05210521262738f26ea3cb330725213cdcf7e9eee05f8a35eb1610c0255f4e4424c64cd35651804de04de36c7356231ea41e04c164e24de7a7cba421fc0b78934f4060762815dbd1e2457b32db41a08b003a5a9a4854e5a3b1fe021cde3e02dc3c9f108080278bfd11603e5f468307036400bfe9e4e0e5beb418182dc79ef807e5e3c19cb0e67f01cee611c0b70fe3c60e00fc6afd3c01ffb37d48404031c7938b87a8bc13c29cc0e67af81ce8304702dc438730700bfe9e26beccf421818097064e14f0ec2704f0a7277399cba0739cc580b71021da54d9b366cd9b361c0f04c02f9e8f9be09f49f13a6fdcc13051cbe839ee358d3c20397e700bf9807fdc91e05f894fe783e1380570c1d30c3b3ec13f21827e09f9bfbe83a0cbc7e4188686793469f1c0e5fcc02faa01fce748f817e2c3be8d149702f03b5af25f1df01df23be1dc94fcec02c025b987013f29e229e24c2fbc2b0e5f875ab05f715f235e05fc5767cd9a1a2198065f40180458641c638131260249b8d302624b47231a1cc3482c1cbfc825d87a71a811de20491017f1355d80e04ace478de04f24f09937cd806035c76191841a069c70395f20d40872b75448e05fc474f28c5b0630498c267303b9181dc74d614f710884fc5c98c81d0bece6760abc0cf891ac0bf1211f83c26017de9f3f827d27c13e6fdf038197070b8bd89e6634f2f1caef12a809eb00fe6f48f02fc4d1f80cc6270f93bc5003a03a1e10040342321d21a610395ff2bd6f3624770e5bf468a4b81781dad792f8ef80ef91df0ee4a7e76016012dcc3809f8070cf117737de15872fc9ad582fb8af91af02fe2bb3e6cd0d10cc032f90060116190718e04c4980926e34c09892d1c83910833a4160e5fe612ec3d38d408ef1024880bf89caec070256723c6f02792784c9be6c0301ae3b0c83225c74e381cafa06a04395baa24702fe23a78a316c18c1263099cc0ee460771d35853dc42213f17260b108edf6733e855e067c48d605f8928fc1e1300bef4f9fc13e93e09f37ef81c0cb8385c5e2f43bba7978e579895404f5807f37a47817e268f887077850c02787c5de9df3ef8287d287c143e71fdf583ac19c71ff20b885c6de87c7364f1b81cbe6ef017da601fce3e911e05f8ce7f9b360704a840c31068f409e2204f0274df3e07032c3d266241a70e1cbf116a1003fcec91c0bf8926e703c1300be7a3e6f827d27c4e9bf7304c1472fabe4bf218d3c70397e729f808f9807f5fa47817e2717c364336010124e383c26017de9f3f827d27c13e6fdf0381971f2188c6e467271a7918e57f005f5807f37a47817e268fbc3e1500aef01801f781d0e07057bb82bcac013dfe44381c1f38b89d37e027a7c254ebe5f80fccf91f02f809314d0b81fa341b837863b142c634c72170c72176c3f516058058176e37cf0fc03f29f02e125e4b0733ef80cf63f47de05f8ac2ea7853e0265f1d2d71b830671b860e0bf960e08f8c6e08f811e90dfdf301cc032a725f8057197e046f86e3e7981ccf54fc0cf483eacf017e03947343b07b01c082dc4f00c2f273c420300c05380c3cf1b064e1a70b39ccface5fc56b87a0e3f)
    (_zz8 (_zz7 M U d0 a4 a0 j d1) (_zz7 N d4 a9 w e2 b9 b0) (_zz7 b1 b3 x rowX63 p L d6) (_zz8 a3 c1 I c b4 A b7 b2) (_zz7 B J r n3 C q K) (_zz7 c0 F d7 c9 e1 r9 l9) (_zz7 q4 m4 score61 score62 ud6 ubT ubU) (_zz8 ub5 ubk ubg ubZ pluslocal67 pluspolar62 plusrootb157 bad62))
    (by decide +kernel)
 .exact uDlS M U d0 a4 a0 j d1 N d4 a9 w e2 b9 b0 b1 b3 n x rowX63 p L d6 a3 c1 I c b4 A b7 b2 B J r n3 C q K c0 F d2 c9 e1 j8 n9 e9 r9 l9 q4 r7 m4 score61 score62 ubc ud6 ubT ubU ucX ubk ubg ubZ pluslocal67 ubb pluspolar62 plusrootb157 plusrootb158 plusrootb159 plusrootb160 bad62
private def bKD:=tree85 jP (fun _=>jGyr) (fun i=>[(wDv),(wQM),(wUt),(wJq),(wFx),(wG8),(wAw),(wCi),(wHy),(wWd),(wNc),(wK1),(wFk),(wQn),(wHu)].getD i (wDv)) (wDv) 6 1 4
set_option maxHeartbeats 14000000 in
theorem uDlo {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ P rA rB:ℤ}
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
 (n:0<= yy)
 (x:0<= -d+P)
 (rowX63:0<= d+P)
 (p:0<= k+3*i+T)
 (L:bZAh T π₀)
 (d6:bZEV i e m π₀)
 (a3:bZm l i m)
 (c1:bZBj b a k i m)
 (I:bZd b m k i)
 (c:0<= -s-T-g₁)
 (b4:bZKc a d o R g g₁)
 (A:bZAF g a d i e m g₁)
 (b7:bZj k a R H xr)
 (b2:bZl l a o R g yr)
 (B:bZh l a o R g yr)
 (J:bZAs a o R T g uu)
 (r:bZF3 a o yy R g zz)
 (n3:bZ9 xr yr)
 (C:0<= yr-uu)
 (q:0<= 1+yy+v-g)
 (K:bZFx yy v g zz)
 (c0:bZFv yy v g xr yr zz)
 (F:bZL k l s a d o z i b P)
 (d7:0<= 1-rA)
 (d2:0<= yy+v-g+rA)
 (c9:0<= yy+v-g+zz+rB)
 (e1:bZAB d)
 (j8:bZH g)
 (n9:bZH H)
 (e9:0<= yy+g-rA)
 (r9:bZk d g₁ P)
 (l9:bZCL k a z i)
 (q4:bZr k o yy R g rA)
 (r7:bZY k o T g₁)
 (m4:bZOJ a o T g₁ rB)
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
 (ubZ:bZi P d g g₁)
 (ucR:bZAO R g₁)
 (pluslocal67:bZg e i a m y o d)
 (ubb:bZQ a z)
 (pluspolar62:bZM o g m i a R)
 (plusrootb157:bZJH R T)
 (plusrootb158:bZBV R T)
 (plusrootb159:bZCZ R T)
 (plusrootb160:bZDM R T)
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 obtain pluspolar62|pluspolar62:=pluspolar62
 .exact uDld M U d0 a4 a0 j d1 N d4 a9 w e2 b9 b0 b1 b3 n x rowX63 p L d6 a3 c1 I c b4 A b7 b2 B J r n3 C q K c0 F d7 d2 c9 e1 j8 n9 e9 r9 l9 q4 r7 m4 score61 score62 ubc ud6 ubT ubU ub5 ucX ubk ubg ubZ pluslocal67 ubb pluspolar62 plusrootb157 plusrootb158 plusrootb159 plusrootb160 bad62
 .exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
    (ebb k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ P rA rB)
   jFAZ
    (bKD 0x2d5a5cbb21454dd50e015ced3e3fca83e1f3382452600d9fd9f8b19cdef01afd605f877de44e6c772c02388fb35c6bcf01ac1adf81899e016de8c9aca4ce6f1581af7b02fc412e62787ed180ee3cb703c3704c072dc6f4982616c0fc2e1705c33298923d1ed817e208fc58ad64138a038255ae011eb11bf9cb8e3e9806032ba1be1d174cd4d1e4c49cfe181e3655c16f11b79d04b5a1b21107f194b82978580a978bf00f04f0da127584859cffca009f190bae2b8899e650c85898a03fa2270bac9b898d44110296883c2816edf7788e6f080ad71210021d1017e21df238a4280febe2b237ece56395d6786783eba2ffc58088a4086f3d90e9cde220802f3d0bc043b580bf146bb125013db7063d94c53a1702e11de1c6015dd381f3a3cb59bc62c09b8713c584c6891417bba18e18f1105028137331898c106a4f1fb8d02c76bf1e09bc3d8e30f82fc05779bd6e0f0b82ca9e1be46140a031cbc5e2f133ab9a9cd04c273bcfc0cf23817e253fb5927501057bf951c1bc302de23e420100094c25c2ece6ff885c8d04770cdb91847e79d20fc20d20cd05068d0a9c50428e77d01098fae027f0c97cea0a26f01fdcfd96e29e78a9e87f1434291f648e4e6737fa11e183807f35817e1e9f248487333950870a788854f941346283028e77c41f190d5e04fe19a7c944a6c571c02bbb27c3fcd00fc0fdb848c98048dbedc3ce6ff055b7582de1d9f1227363b96011c47d9ae35e780d60d6fc0c4cf03aef46f467378ac43ddec16f0fcb989e1fb4603b8f2dc0f0dc1301cb71bd260985b03f0b85c170cca6248e97b60b78823cb027c26efb6bcef21cb70bc3706c9ff13faf83e07dcae318c6257afcdf7101363a5cbf05bc4a0e27)
    (_zz8 (_zz6 M j4 U d0 a4 a0) (_zz7 j d1 N a9 Q w e2) (_zz7 b9 b0 b1 n x rowX63 p) (_zz7 L d6 a3 I c b4 A) (_zz7 b7 B J r C q c0) (_zz7 F d7 d2 c9 e1 r9 q4) (_zz7 m4 old62 score61 score62 ubc ud6 ubT) (_zz7 ubU ubk ubZ ucR pluspolar62 plusrootb157 bad62))
    (by decide +kernel)
set_option maxHeartbeats 14000000 in
theorem uDlu {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ P rA rB:ℤ}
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
 (n:0<= yy)
 (x:0<= -d+P)
 (rowX63:0<= d+P)
 (p:0<= k+3*i+T)
 (L:bZAh T π₀)
 (d6:bZN a i m π₀ e)
 (a3:bZm l i m)
 (c1:bZBj b a k i m)
 (I:bZd b m k i)
 (c:0<= -s-T-g₁)
 (b4:bZKc a d o R g g₁)
 (A:bZAF g a d i e m g₁)
 (b7:bZj k a R H xr)
 (b2:bZl l a o R g yr)
 (B:bZh l a o R g yr)
 (J:bZAs a o R T g uu)
 (r:bZF3 a o yy R g zz)
 (n3:bZ9 xr yr)
 (C:0<= yr-uu)
 (q:0<= 1+yy+v-g)
 (K:bZFx yy v g zz)
 (c0:bZFv yy v g xr yr zz)
 (F:bZL k l s a d o z i b P)
 (d7:0<= 1-rA)
 (d2:0<= yy+v-g+rA)
 (c9:0<= yy+v-g+zz+rB)
 (e1:bZAB d)
 (j8:bZH g)
 (n9:bZH H)
 (e9:0<= yy+g-rA)
 (r9:bZk d g₁ P)
 (l9:bZCL k a z i)
 (q4:bZr k o yy R g rA)
 (r7:bZY k o T g₁)
 (m4:bZOJ a o T g₁ rB)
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
 (ubb:bZQ a z)
 (pluspolar62:bZM o g m i a R)
 (plusrootb157:bZJH R T)
 (plusrootb158:bZBV R T)
 (plusrootb159:bZCZ R T)
 (plusrootb160:bZDM R T)
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 obtain d6|d6:=d6
 .exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
    (ebb k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ P rA rB)
   jFAa
    (jP 44 (jP 34 (jP 40 (wBZ 0xf8315964354c86302de31816f0a4588e0b47dc1f728cb0592e291512f4ebceaf8c67b4147) (jP 43 (wZc 0x2c4402328f801ff0d0324782025b60139fcf1db1e4e3a003c4ce29cf39d6e9e0af) (jP 41 (wNU 0x1c1eab3f9fc125f571685081420b190840245880958a784b67579f3296c143a12c117) (jP 41 (jD 1196949 0x3075504a579f8217ab8284f02782c400b8b89b14e75b9ea64104fd094117) (jP 33 (jP 32 (wN 0x41010a4c54) (jP 20 (wN1 0x10601ff8f260c779c14284711f2b84199d5e4b8452e1b80ce8c0a7) (jP 20 (wB5 0xc0e5470312f1f8fcbbe32020103dc33f29cecfa3a9785781fd9c814f) (wJq 0xc1546e842ceced596600760767454256143cd045654e7b7adc0a7)))) (wU9 0x1ec2f8880401fbc5e47038c16780f07830eee3651d97ceaf190a630a3381ac10f)))))) (jD 930454 0x304023a00b90c0f8c0f9493371785eb536f28313862cb9d5e004e7208b)) (jD 799384 0x89e01746027e1b9c3709ac3737cb45a3f08a1148ddc32cd2674f7e0b3))
    (_zz8 (_zz5 M U a4 a0 j) (_zz6 N d4 a9 Q w e2) (_zz6 b9 b0 b1 x rowX63 p) (_zz6 L d6 a3 c1 c b4) (_zz6 b7 b2 B J r C) (_zz6 c0 F c9 e1 r9 l9) (_zz6 m4 score61 score62 ubT ubU ub5) (_zz6 ubg ucI ucA pluspolar62 plusrootb157 bad62))
    (by decide +kernel)
 .exact uDlo M j4 U d0 a4 a0 j d1 N d4 a9 Q w e2 b9 b0 b1 b3 n x rowX63 p L d6 a3 c1 I c b4 A b7 b2 B J r n3 C q K c0 F d7 d2 c9 e1 j8 n9 e9 r9 l9 q4 r7 m4 old62 score61 score62 ubc ud6 ubT ubU ub5 ucX ubk ubg ubZ ucR pluslocal67 ubb pluspolar62 plusrootb157 plusrootb158 plusrootb159 plusrootb160 bad62
set_option maxHeartbeats 14000000 in
theorem uDlv {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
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
 (L:bZAh T π₀)
 (d6:bZN a i m π₀ e)
 (a3:bZm l i m)
 (b8:bZAK a i R m)
 (c1:bZBj b a k i m)
 (I:bZd b m k i)
 (c:bZG s R zd T g₁)
 (b4:bZKc a d o R g g₁)
 (A:bZAF g a d i e m g₁)
 (b7:bZj k a R H xr)
 (b2:bZl l a o R g yr)
 (B:bZh l a o R g yr)
 (J:bZAs a o R T g uu)
 (r:bZF3 a o yy R g zz)
 (n3:bZ9 xr yr)
 (C:0<= yr-uu)
 (q:0<= 1+yy+v-g)
 (K:bZFx yy v g zz)
 (c0:bZFv yy v g xr yr zz)
 (F:bZL k l s a d o z i b P)
 (d7:0<= 1-rA)
 (d2:0<= yy+v-g+rA)
 (c9:0<= yy+v-g+zz+rB)
 (e1:bZAB d)
 (j8:bZH g)
 (n9:bZH H)
 (e9:0<= yy+g-rA)
 (r9:bZk d g₁ P)
 (l9:bZCL k a z i)
 (q4:bZr k o yy R g rA)
 (r7:bZY k o T g₁)
 (m4:bZOJ a o T g₁ rB)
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
 (ubb:bZQ a z)
 (pluspolar62:bZM o g m i a R)
 (plusrootb157:bZJH R T)
 (plusrootb158:bZBV R T)
 (plusrootb159:bZCZ R T)
 (plusrootb160:bZDM R T)
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 rcases c with c|c|c
 .linarith only[F,M,Q,a0,a4,a9,b0,b1,b2,b7,b9,bad62,c,c0,c9,d4,j,m4,p,plusrootb157,r,score61,w]
 .linarith only[F,N,Q,rowX63,a1,a3,a4,a9,b1,b8,b9,bad62,c,j,n,p,ubT,plusrootb157,q,score61]
 .exact uDlu M j4 U d0 a4 a0 j d1 N d4 a9 Q w e2 b9 b0 b1 b3 n x rowX63 p L d6 a3 c1 I c b4 A b7 b2 B J r n3 C q K c0 F d7 d2 c9 e1 j8 n9 e9 r9 l9 q4 r7 m4 old62 score61 score62 ubc ud6 ubT ubU ub5 ucX ubk ubg ucI ucA ubZ ucR pluslocal67 ubb pluspolar62 plusrootb157 plusrootb158 plusrootb159 plusrootb160 bad62
set_option maxHeartbeats 14000000 in
theorem uDkl {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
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
 (b4:bZKc a d o R g g₁)
 (A:bZAF g a d i e m g₁)
 (b7:bZj k a R H xr)
 (b2:bZl l a o R g yr)
 (B:bZh l a o R g yr)
 (J:bZAs a o R T g uu)
 (r:bZF3 a o yy R g zz)
 (n3:bZ9 xr yr)
 (C:0<= yr-uu)
 (q:0<= 1+yy+v-g)
 (K:bZFx yy v g zz)
 (c0:bZFv yy v g xr yr zz)
 (F:bZL k l s a d o z i b P)
 (d7:0<= 1-rA)
 (d2:0<= yy+v-g+rA)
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
 (m4:bZOJ a o T g₁ rB)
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
 obtain plusrootb157|plusrootb157:=plusrootb157
 .exact uDlH M j4 U a4 a0 j N d4 a9 Q w e2 b9 b0 b1 b3 a1 x rowX63 p s3 L d6 a3 b8 c b4 b7 b2 B J r n3 C F d2 c9 e1 j8 n9 e9 q2 r9 l9 r7 m4 old62 score61 score62 ud6 ubT ubU ub5 ubg ucA ub1 ubb pluspolar62 plusrootb157 bad62
 .exact uDlv M j4 U d0 a4 a0 j d1 N d4 a9 Q w e2 b9 b0 b1 b3 a1 n x rowX63 p L d6 a3 b8 c1 I c b4 A b7 b2 B J r n3 C q K c0 F d7 d2 c9 e1 j8 n9 e9 r9 l9 q4 r7 m4 old62 score61 score62 ubc ud6 ubT ubU ub5 ucX ubk ubg ucI ucA ubZ ucR pluslocal67 ubb pluspolar62 plusrootb157 plusrootb158 plusrootb159 plusrootb160 bad62
private def bKE:=tree85 jP (fun i=>[jGWy,jGWz,jGIT,jGys,jGyt].getD i jGWy) (fun i=>[(wLz),(wA),(wU),(wE2),(wA9),((fun t=>jD (t%268435456) (t >>> 28))),(wBd),(wCM),(was),(wGg),(wKa),(wJ),(wA5),(wBi),(wFH),(wCV),(wHL),(wCJ),(wCp)].getD i (wLz)) (wLz) 6 3 5
set_option maxHeartbeats 14000000 in
theorem uDkm {k l s a d o z i b yy R H T v g e m π₀ xr yr zz y g₁ zd P rA rB:ℤ}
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
 (x:0<= -d+P)
 (rowX63:0<= d+P)
 (p:0<= k+3*i+T)
 (s3:bZBl R e π₀)
 (L:bZAh T π₀)
 (d6:bZN a i m π₀ e)
 (a3:bZm l i m)
 (b8:bZAK a i R m)
 (c:bZG s R zd T g₁)
 (b4:bZKc a d o R g g₁)
 (b7:bZj k a R H xr)
 (b2:bZl l a o R g yr)
 (B:bZh l a o R g yr)
 (c8:0<= a-o-yy+R-g+zz)
 (r:bZF3 a o yy R g zz)
 (n3:0<= xr-yr)
 (C:0<= yr-zz)
 (F:bZL k l s a d o z i b P)
 (d7:0<= 1-rA)
 (d2:0<= yy+v-g+rA)
 (c9:0<= yy+v-g+zz+rB)
 (e1:bZAB d)
 (j8:bZH g)
 (n9:bZH H)
 (e9:0<= yy+g-rA)
 (q2:0<= g-g₁)
 (r9:bZk d g₁ P)
 (l9:bZCL k a z i)
 (q4:bZG0 k o yy R g rA)
 (r7:bZY k o T g₁)
 (m4:bZOJ a o T g₁ rB)
 (score61:bZt k l s a d o z i b P R v yy)
 (score62:bZX k l s a d o z i b yy P R T v)
 (ubT:0<= 1-i)
 (ubU:0<= 1-b)
 (ub5:bZA1 k i m)
 (ubg:bZb e g₁ o d)
 (ucA:bZn s)
 (ubZ:bZi P d g g₁)
 (ub1:bZO b a k R)
 (ubb:bZQ a z)
 (pluspolar62:bZM o g m i a R)
 (plusrootb157:0<= 0-(R-T))
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (ebb k l s a d o z i b yy R H T v g e m π₀ xr yr zz y g₁ zd P rA rB)
   jFAb
  (bKE 0x65c1970d1b3870e1c05a753f05c640b97609303a8c88700357d644582abba23bd3788e15ea2c2028c021ae0e360b84b1f023ee0584e4f8ff166e2b0c0d7d9b22c205bc508f741bb08690839ffa1fcf90561f92c88c0577b010cbd3e23179c45804b818dc14f07289c94e18393e5d31f81af679600b7886fe90b744e2f8159e07e007b81e17df3fb83ee048f10502a63e581fe3c6871a14980162678e8fbfae637ec8f819f149df6204f7d3cbc87c4820f18727b4e160e1a672bd18d091c3fbec0cf868de16e8d9c3870e1c075fe1e640867609303a8c88700357d616b50db432e027400386af4d5e231455798a6901747538a737155c0cab82ae25cbc4a910ec476bcf51482fd39b819f1655f56ac7420e107c20f84251896307c64b82cde23b8553e0b372ab01d59a8fe153f0ca40aff0ca45d889ef1d0f6fc13fd89fc4c0fea3f819f1ad3d5dc03a63b87724a5e9b8a50ca5e1b8929704a5c886f03105a3471260c4983013bc4bab219ece87ed4e10c4c0fb64879f468e067c06992606f2f36d0cb84070d5e1172f32e5f3abc4628172fc172fc55d7c8b97c8b4c405d1d4e227371483f019570483f5ec46bbf6733d77ec0bd960f514ab3f139b819f01ea49a208bd2d01d1cbd32f11b026f04bc43700dcc4b084bc283048ae06f03d4038983d4b5a1156e04b09c9f1bac556b14b0e134023f22b912c205bc6d47721f3aff4384d7903cfd61797214501174f11173811b0e021ce2c0fc189dad3036723c981f30035f9c8d816f0f8df7008e77089137c027b7c87e292e1be5250929a78b060df10f859f849711206ff1122f8943cf06391d2f62f281af67eb0602dc05a4e686c2f4ac2ccb0e9394e620082880e0386bcbe35325894c22393f10fc2d6bd95e51016f0ec9cf20ec24240cea7d8437b1e4171f08d0231dd00d0b727708f0b718d30041a608e059e17c06fc0f84728887149673be76eacfc8902f8cd0e00307e380570f887c69e653f61f233829fc419ca8fcde4106607e3cb078251ccffe4ffe8fb619801b1c3819cace3cfe5be0678c00e43)
  (_zz8 (_zz7 M j4 U a4 a0 j N) (_zz8 d4 a9 Q w e2 b9 b0 b1) (_zz7 b3 a1 x rowX63 p s3 L) (_zz8 d6 a3 b8 c b4 b7 b2 B) (_zz7 c8 r n3 C F d7 d2) (_zz8 c9 e1 j8 n9 e9 q2 r9 l9) (_zz8 q4 r7 m4 score61 score62 ubT ubU ub5) (_zz8 ubg ucA ubZ ub1 ubb pluspolar62 plusrootb157 bad62))
  (by decide +kernel)
private def bKF:=tree85 jP (fun i=>[jGyu,jGW0,jGyv,jGyw].getD i jGyu) (fun i=>[(wVm),(wA),(wAM),(wAe),(wFI),(wBI),(wQn),(wBi),(wOZ),(wHL),(wHh),(wJ),(wCp),(wAR),(wDD),(wAf),(wAQ),(wA1),(wH6),(wAL),(wL3)].getD i (wVm)) (wVm) 6 2 5
set_option maxHeartbeats 14000000 in
theorem uDkn {k l s a d o z i b yy R H T v g e m π₀ xr yr zz y g₁ zd P rA rB:ℤ}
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
 (c:bZG s R zd T g₁)
 (b4:bZKc a d o R g g₁)
 (b7:bZj k a R H xr)
 (b2:bZl l a o R g yr)
 (B:bZh l a o R g yr)
 (c8:0<= a-o-yy+R-g+zz)
 (r:bZF3 a o yy R g zz)
 (n3:bZ9 xr yr)
 (C:0<= yr-zz)
 (F:bZL k l s a d o z i b P)
 (d7:0<= 1-rA)
 (d2:0<= yy+v-g+rA)
 (c9:0<= yy+v-g+zz+rB)
 (e1:bZAB d)
 (j8:bZH g)
 (n9:bZH H)
 (e9:0<= yy+g-rA)
 (q2:0<= g-g₁)
 (r9:bZk d g₁ P)
 (l9:bZCL k a z i)
 (q4:bZG0 k o yy R g rA)
 (r7:bZY k o T g₁)
 (m4:bZOJ a o T g₁ rB)
 (score61:bZt k l s a d o z i b P R v yy)
 (score62:bZX k l s a d o z i b yy P R T v)
 (ubT:0<= 1-i)
 (ubU:0<= 1-b)
 (ub5:bZA1 k i m)
 (ubg:bZb e g₁ o d)
 (ucA:bZn s)
 (ubZ:bZi P d g g₁)
 (ub1:bZO b a k R)
 (ubb:bZQ a z)
 (pluspolar62:bZM o g m i a R)
 (plusrootb157:0<= 0-(R-T))
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 obtain n3|n3:=n3
 .exact uDkm M j4 U a4 a0 j N d4 a9 Q w e2 b9 b0 b1 b3 a1 x rowX63 p s3 L d6 a3 b8 c b4 b7 b2 B c8 r n3 C F d7 d2 c9 e1 j8 n9 e9 q2 r9 l9 q4 r7 m4 score61 score62 ubT ubU ub5 ubg ucA ubZ ub1 ubb pluspolar62 plusrootb157 bad62
 .exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
    (ebb k l s a d o z i b yy R H T v g e m π₀ xr yr zz y g₁ zd P rA rB)
   jFAc
    (bKF 0x242e5c4741fdf6515b23bc04723bd1a6364811de9640bdfd244522787ecd057282b955bc6d05ec840a31e19ddf7bf80cfd9f817e3153e2502c178d11de8bc470af197e308ab0842a7c2f0de1ec0d19260902fb815e73fdd617f94f956029e26cfe0c993264c9ab01234477a2f11c11f6178be00bf439a1280215bb0bc3787b1f0339a73bc6c8357073762ff2dd91cd029e2acbcb64763de8de23e14961bc44940df9050a390de01e2b3e1bc3bc3fc07c48879a3939de804552d9bfcb3e48e40a78b51e2874395c7e1002048c1c0e2af070b894cac4a604673bc8c0fc257ecaf223029e2043a8c330186bd15e2450d930af12c9057e2d14eac052283e15e1af0f181a29fc80cc4c3ce77ebfc57f907c0bf8aafe436031af008f5e48a2b262bc8b2415f923d75605275e35e3c6068a60c7e409dd28f9dbe57e033d6f817e2a3be25cbb0281706b732e106eee03ee3dc0ec1f407dd12f8cb0f712cf29202361704dc52fce7fc670f537dd9afc92f814f159bf264c993264131d9fc065702d9d0c945c60830300d5f2981ec7503851e847887a11b8c11e2dc0c3212cdc086036922bf423861232cdce7788aa095382cf771f63c7e459b814f1815dc86ac218420ea7e83e7dc154f14f03e4f0425807c63f008f1f91ee26e3c47e4371d8ce2578413770db9a3e1017c23ea213d95e139dcc9e95c66063ae5f457840a71a51d0277e8e5e33e241058c393da70b070d339fe8c2808d9fcf605fc343f53418bb740d2dc023ee4796ea34c044988e4f848f0f90e5421d24b3a3c76818eb3c0bf114df0283a09b139ffc1e3114044bf264c993268a6043283863d11e23d09b8c23c43713190acdc10c0da2f1f891fd11c2213359b9cef22a84a9c2cf7623fcf1f92cdc0a78c24f253303863d11e23d0b7184788dc4c642cd610e06d15cb818811fc0c4479a02a1213366b39dea5e32f36aecb97266b029e300fab42bd0af10003cd02bc4e6055c46b096e415e0560a35e20f1957415a1830cb7273bf0a040981d06ebec8d7916e40a78be2ea30c505c03078acd8298aef12de6b7c977916d0b7e0e30cacf05be071842f713e92d4d84e14b9e683345150bae3e44d91b9cef527c0675c7e0938d00e3b)
    (_zz8 (_zz6 M U a4 a0 j N) (_zz7 d4 a9 Q w e2 b9 b0) (_zz6 b1 a1 n x rowX63 p) (_zz7 s3 d6 a3 b8 c b4 b7) (_zz6 B c8 r n3 C F) (_zz7 d7 d2 c9 e1 j8 e9 q2) (_zz7 r9 l9 q4 r7 m4 score61 score62) (_zz7 ubT ubU ub5 ucA ub1 plusrootb157 bad62))
    (by decide +kernel)
set_option maxHeartbeats 14000000 in
theorem uDko {k l s a d o z i b yy R H T v g e m π₀ xr yr zz y g₁ zd P rA rB:ℤ}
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
 (c:bZG s R zd T g₁)
 (b4:bZKc a d o R g g₁)
 (b7:bZj k a R H xr)
 (b2:bZl l a o R g yr)
 (B:bZh l a o R g yr)
 (c8:0<= a-o-yy+R-g+zz)
 (r:bZF3 a o yy R g zz)
 (n3:bZ9 xr yr)
 (C:0<= yr-zz)
 (F:bZL k l s a d o z i b P)
 (d7:0<= 1-rA)
 (d2:0<= yy+v-g+rA)
 (c9:0<= yy+v-g+zz+rB)
 (e1:bZAB d)
 (j8:bZH g)
 (n9:bZH H)
 (e9:0<= yy+g-rA)
 (q2:bZBH g g₁)
 (r9:bZk d g₁ P)
 (l9:bZCL k a z i)
 (q4:bZG0 k o yy R g rA)
 (r7:bZY k o T g₁)
 (m4:bZOJ a o T g₁ rB)
 (score61:bZt k l s a d o z i b P R v yy)
 (score62:bZX k l s a d o z i b yy P R T v)
 (ubT:0<= 1-i)
 (ubU:0<= 1-b)
 (ub5:bZA1 k i m)
 (ubg:bZb e g₁ o d)
 (ucA:bZn s)
 (ubZ:bZi P d g g₁)
 (ub1:bZO b a k R)
 (ubb:bZQ a z)
 (pluspolar62:bZM o g m i a R)
 (plusrootb157:0<= 0-(R-T))
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 obtain q2|q2:=q2
 .exact uDkn M j4 U a4 a0 j N d4 a9 Q w e2 b9 b0 b1 b3 a1 n x rowX63 p s3 L d6 a3 b8 c b4 b7 b2 B c8 r n3 C F d7 d2 c9 e1 j8 n9 e9 q2 r9 l9 q4 r7 m4 score61 score62 ubT ubU ub5 ubg ucA ubZ ub1 ubb pluspolar62 plusrootb157 bad62
 .rcases c with c|c|c
  .linarith only[B,C,F,M,Q,a0,a4,a9,b3,b8,bad62,c,c9,d4,d7,j,m4,p,ubU,q2,q4,r,x]
  .linarith only[F,N,Q,a1,a4,a9,b1,b3,b8,b9,bad62,c,c9,d4,m4,p,ubT,ubU,q2,r,w,x]
  .linarith only[B,C,F,Q,rowX63,a4,a9,b3,b8,bad62,c,c9,e9,j,m4,p,ubT,ubU,plusrootb157,q2,q4,r,x]
set_option maxHeartbeats 14000000 in
theorem uDkp {k l s a d o z i b yy R H T v g e m π₀ xr yr zz y g₁ zd P rA rB:ℤ}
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
 (c:bZG s R zd T g₁)
 (b4:bZKc a d o R g g₁)
 (b7:bZj k a R H xr)
 (b2:bZl l a o R g yr)
 (B:bZh l a o R g yr)
 (c8:0<= a-o-yy+R-g+zz)
 (r:bZF3 a o yy R g zz)
 (n3:bZ9 xr yr)
 (C:0<= yr-zz)
 (q:0<= 1+yy+v-g)
 (c0:bZFv yy v g xr yr zz)
 (F:bZL k l s a d o z i b P)
 (d7:0<= 1-rA)
 (d2:0<= yy+v-g+rA)
 (c9:0<= yy+v-g+zz+rB)
 (e1:bZAB d)
 (j8:bZH g)
 (n9:bZH H)
 (e9:0<= yy+g-rA)
 (q2:bZBH g g₁)
 (r9:bZk d g₁ P)
 (l9:bZCL k a z i)
 (q4:bZG0 k o yy R g rA)
 (r7:bZY k o T g₁)
 (m4:bZOJ a o T g₁ rB)
 (score61:bZt k l s a d o z i b P R v yy)
 (score62:bZX k l s a d o z i b yy P R T v)
 (ubT:0<= 1-i)
 (ubU:0<= 1-b)
 (ub5:bZA1 k i m)
 (ubg:bZb e g₁ o d)
 (ucA:bZn s)
 (ubZ:bZi P d g g₁)
 (ub1:bZO b a k R)
 (ubb:bZQ a z)
 (pluspolar62:bZM o g m i a R)
 (plusrootb157:bZBF R T)
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 obtain plusrootb157|plusrootb157:=plusrootb157;exact uDko M j4 U a4 a0 j N d4 a9 Q w e2 b9 b0 b1 b3 a1 n x rowX63 p s3 L d6 a3 b8 c b4 b7 b2 B c8 r n3 C F d7 d2 c9 e1 j8 n9 e9 q2 r9 l9 q4 r7 m4 score61 score62 ubT ubU ub5 ubg ucA ubZ ub1 ubb pluspolar62 plusrootb157 bad62;rcases c with c|c|c;linarith only[B,C,F,M,Q,rowX63,a0,a4,b1,b7,b9,bad62,c,c0,c8,d4,d7,j,n,p,ubU,plusrootb157,q4];linarith only[B,C,F,N,Q,rowX63,a1,a4,a9,b1,b8,b9,bad62,c,c8,j,n,p,ubT,plusrootb157,q,score61];obtain r9|r9:=r9;obtain d6|d6:=d6;linarith only[B,C,L,N,Q,rowX63,a4,b1,b7,b9,bad62,c,c0,c8,d6,e2,e9,j,n,p,ubT,ubU,plusrootb157,q4,r9];obtain pluspolar62|pluspolar62:=pluspolar62;linarith only[B,C,L,N,U,rowX63,a4,b0,b1,b4,b7,b9,bad62,c,c0,c8,d6,d7,j,n,p,ubU,pluspolar62,plusrootb157,q4,w];linarith only[B,C,L,N,U,rowX63,a4,a9,b1,b4,b9,bad62,c,c8,d6,d7,e2,n,p,ubU,pluspolar62,plusrootb157,q4,score61,x];linarith only[B,C,N,a4,a9,b0,b1,b4,b8,b9,bad62,c,c8,e9,p,ubT,ubU,plusrootb157,q4,r9,score61,score62,w]
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end UnitCompanionNrFlat67Part1
section UnitCompanionPb68
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem uDqb {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (a6:0<= i)
 (I:0<= -i+e)
 (w:0<= H)
 (A:0<= 1-i-H)
 (b5:0<= -H+e)
 (r:0<= z)
 (h8:0<= 1-z)
 (b0:0<= m)
 (b3:bZAT o g m)
 (x:0<= k+2*i-m)
 (c7:0<= 1+2*d-o)
 (h:bZDN a d o i)
 (Q:0<= g)
 (M:0<= -l+2*s-o)
 (y:0<= k+3*i+T)
 (b7:bZBl R e π₀)
 (e7:bZAh T π₀)
 (rowX63:bZN a i m π₀ e)
 (b9:bZm l i m)
 (N:bZq k a R H xr)
 (f1:bZj k a R H xr)
 (B:bZl l a o R g yr)
 (d6:bZ9 xr yr)
 (p:bZAC xr yr)
 (j:0<= 1-R-T+v)
 (e4:bZBE k s a d o z i b)
 (j0:bZOi k a d z i b v)
 (a4:bZIF k a z i b H v)
 (L:0<= 1-rA)
 (a9:bZQZ R T v rA)
 (b2:bZAY a z)
 (a2:bZGp a o R rA)
 (a0:bZH H)
 (old62:bZJu k a d o i T v)
 (ucp:bZDV e o d g)
 (ub3:0<= 1-i)
 (ueY:bZA1 k i m)
 (uAj6:bZn xr)
 (ugo:bZAA a z)
 (plusbs:0<= i-b)
 (uds:bZEu k)
 (pluspbc113:0<= (a+R)-3\/0<= 2-(a+R))
 (pluspbc129:bZGK o)
 (pluspbc13:0<= (R-a-rA+o) - (-4)\/0<= -6-(R-a-rA+o)):
 0<=11*k+3*a+2*d+1*o-2*z+51*i-15*b+2*H-1*T+8*v:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (ebX k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA)
   jFAd
  (jP 30 (jD 796041 0x424718082806a0143c7f27e) (jP 31 (jP 23 (jD 1070222 0xd25ceb60b89e451023682419006518f07ecf5017f) (jP 17 (jD 1471379 0x25240680ae77e18895031f436f200c001b706de440081a56aac7839df842c6df60008f) (jP 32 (jP 42 (wFy 0x82426ae20011e5711867d0480be25050501c4301d5fb2ae72f817f) (jP 38 (jP 43 (wNV 0x98902ebb07c1041d89d108350098a009c76c753cd50dd0126061bb017f) (jD 1193108 0x234806917001a045c88b2818132c0774114489310420eaf892827b19ae8bac011f)) (wF0 0xec9b1e9a790f03bf23864806d1c09f83708b0e22f71d7f30e79ccd3ddc3817f))) (jD 1471380 0x1b5314c05745f48c1b7d167c302a760b3c13f90238c7c8983f23bfc7a422f87acb3f4c008f)))) (jP 36 (wIV 0x2765fcd2482ce3863b7e74781ff) (jP 32 (jP 17 (jP 22 (jP 40 (jP 34 (wUA 0x422570020e4ec79a993e400fdc0b7) (jP 34 (jD 799625 0x124fa16007f28140eefa244107) (wHa 0x139257ac342f11e303c63e02d002c7700646058ec7851bd9178e3bbc679de3a40011f))) (wRD 0x13a5f989014c4c464ebf9c381ff)) (wH1 0x64ed2fa2b18c0ac698172380384e0ee7b2ce620f8243abd32011f)) (jP 22 (wB5 0x21255591624304312116010a1c3806a983c1dcfb53fb12d78749011f) (wIm 0xc9d94341e37c6282320e4fc0850d0250ee7d3d51eff929011f))) (jP 17 (jP 38 (jP 41 (wJY 0x13bcf96900418702d5675bde595020f) (jP 37 (wUG 0x2768011f4516d0c71ddf9e93280f7) (jP 40 (wD2 0x225958368a4a03e7c05d281f9daf3e45d13830565011f) (wRD 0x13a5f989014c564ebf9b88381ff)))) (wUC 0x2779f10348080e91ddf94fd011f)) (wMG 0x13aa41e0059c12477fe338d8011f))))))
  (_zz8 (_zz5 a6 I w A b5) (_zz6 r h8 b0 b3 x c7) (_zz5 h Q M y b7) (_zz6 e7 rowX63 b9 N f1 B) (_zz5 d6 p j e4 j0) (_zz6 a4 L a9 b2 a2 a0) (_zz6 old62 ucp ub3 ueY uAj6 ugo) (_zz6 plusbs uds pluspbc113 pluspbc129 pluspbc13 bad62))
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r68pb (r:Cell .pb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .pb k l s a d o i b yy P R H T v):
 0<=11*k+3*a+2*d+1*o-2*(a%2)+51*i-15*b+2*H-1*T+8*v:=by
 have old62:=row_b r pr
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
 refine uDqb (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R+T)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 .clear * - r0;omega
 .clear * - r0;omega
 .clear * - r34;omega
 .clear * - r35;omega
 .clear * - hh;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - r9;omega
 .clear * - r10 r8;omega
 .clear * - r11;omega
 .clear * - r15 r18;omega
 .clear * - r18 r44 r6 r7;omega
 .clear * - r27;omega
 .clear * - r45;omega
 .clear * - r38;omega
 .clear * - r39;omega
 .clear * - r24;omega
 .clear * - r18 r23 r44 r6 r7 r9;omega
 .clear * - r10 r12 r8 r9;omega
 .clear * - ex;omega
 .clear * - ex;omega
 .clear * - ey;omega
 .clear * - tx;omega
 .clear * - tz;omega
 .clear * - ex ey je op we;omega
 .clear * - previous;omega
 .clear * - pc;omega
 .clear * - pe;omega
 .clear * - ;omega
 .clear * - ex ey je op we;omega
 .clear * - ;omega
 .clear * - eu na;omega
 .clear * - ;omega
 .clear * - old62;omega
 .clear * - r29 r44 r18 r0;omega
 .clear * - r0;omega
 .clear * - r11;omega
 .clear * - r32 r30 r18 na;omega
 .clear * - ;omega
 .clear * - r3;omega
 .clear * - r32;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - eu na;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end UnitCompanionPb68
section UnitCompanionPbPlus66
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem uDkW {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (a6:0<= i)
 (u:0<= b)
 (I:0<= -i+e)
 (A:0<= 1-i-H)
 (b5:0<= -H+e)
 (P:0<= a)
 (r:0<= z)
 (b0:0<= m)
 (x:0<= k+2*i-m)
 (c7:0<= 1+2*d-o)
 (h:bZDN a d o i)
 (Q:0<= g)
 (d1:bZAC g yy)
 (M:0<= -l+2*s-o)
 (b6:0<= 1+2*d+i)
 (b7:bZBl R e π₀)
 (rowX63:bZN a i m π₀ e)
 (b1:bZAK a i R m)
 (q:bZD4 k a R H l o g)
 (B:bZl l a o R g yr)
 (a8:bZAs a o R T g uu)
 (h9:bZF3 a o yy R g zz)
 (f2:bZC4 uu zz yr)
 (j:0<= 1-R-T+v)
 (e4:bZBE k s a d o z i b)
 (L:0<= 1-rA)
 (a9:bZQZ R T v rA)
 (D:bZAB d)
 (a2:bZGp a o R rA)
 (a0:bZH H)
 (old62:bZJu k a d o i T v)
 (ucp:bZDV e o d g)
 (ubW:bZBY o d)
 (ub3:0<= 1-i)
 (ueY:bZA1 k i m)
 (upU:bZn s)
 (udd:bZDb k)
 (uds:0<= -k\/0<= k-2):
 0<=1*k+2*o+4*i-2*T+2*v:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (ebX k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA)
   jFAe
  (jP 28 (wQl 0x190ca40f5ffc) (jP 32 (wJv 0x5df0803cdf8fc) (jP 31 (jP 27 (wJ 0x81b301183883e) (jP 34 jGyx (jP 37 (jP 16 (jP 18 (wIO 0xb684173c3e881121c02010f) (jD 935053 0xa9093810c029e2d2023b7e62900b932389012f)) jGyy) jGyz))) (jP 31 (wA 0x83e840) (jP 12 (wA 0x81883e) (jP 34 jGyx (jP 37 (jP 27 (jP 36 (jP 35 (jP 18 (jP 22 (wIW 0x3d265a3065c6812e3bde94d18c2ec) (wIO 0x62aa88228e77be0f3317c)) (wDo 0xbaec0299ceffc7141f0012f)) (jD 796041 0x69406c01510223b9f3a04e757b)) (wBI 0xb568d02793e1d07b)) (jP 22 (wP0 0x1386102012827a7c201424c) (jP 35 (wP0 0x72288a20032773d253465c) (jP 16 (jP 29 (jP 18 (wIQ 0xbaac8ee784e2e5e107c43010f) (wJu 0xd2d08069dda0588a18c20da0048edf921690e10630b1e32dc310b4010f)) (wND 0xaf440aef44210a108680f6263b7ee14f02b491ca010f)) jGyy)))) jGyz)))))))
  (_zz7 (_zz8 a6 u I A b5 P r ⟨b0,x⟩) (_zz5 c7 h Q d1 M) (_zz5 b6 b7 rowX63 b1 q) (_zz5 B a8 h9 f2 j) (_zz5 e4 L a9 D a2) (_zz5 a0 old62 ucp ubW ub3) (_zz5 ueY upU udd uds bad62))
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r66bpb (r:Cell .pb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .pb k l s a d o i b yy P R H T v):
 0<=1*k+2*o+4*i-2*T+2*v:=by
 have old62:=row_b r pr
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
 refine uDkW (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R+T)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 .clear * - r0;omega
 .clear * - r3;omega
 .clear * - r0;omega
 .clear * - r35;omega
 .clear * - hh;omega
 .clear * - r5;omega
 .clear * - ;omega
 .clear * - r9;omega
 .clear * - r11;omega
 .clear * - r15 r18;omega
 .clear * - r18 r44 r6 r7;omega
 .clear * - r27;omega
 .clear * - red;omega
 .clear * - r45;omega
 .clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
 .clear * - r39;omega
 .clear * - r18 r23 r44 r6 r7 r9;omega
 .clear * - r10 r21 r8 r9;omega
 .clear * - r8 tr;omega
 .clear * - ey;omega
 .clear * - eu;omega
 .clear * - ez;omega
 .clear * - tv;omega
 .clear * - ex ey je op we;omega
 .clear * - previous;omega
 .clear * - ;omega
 .clear * - ex ey je op we;omega
 .clear * - ;omega
 .clear * - eu na;omega
 .clear * - ;omega
 .clear * - old62;omega
 .clear * - r29 r44 r18 r0;omega
 .clear * - ;omega
 .clear * - r0;omega
 .clear * - r11;omega
 .clear * - r32 r30 na;omega
 .clear * - r32;omega
 .clear * - r32;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end UnitCompanionPbPlus66
section UnitCompanionFourU66
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem uDka {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA fee:ℤ}
 (w:0<= i)
 (m2:0<= b)
 (g9:0<= 1-e)
 (j:0<= H)
 (c6:0<= 1-i-H)
 (b3:0<= -H+e)
 (y:0<= a-z)
 (t:0<= 1-z)
 (p9:0<= m)
 (f3:bZAT o g m)
 (C:0<= k+2*i-m)
 (d6:0<= -2*d+o)
 (b6:bZDN a d o i)
 (x:0<= g)
 (f:0<= yy)
 (g6:bZAC g yy)
 (J:0<= -l+2*s-o)
 (a8:0<= -d+o-z+i)
 (u:0<= k+3*i+T)
 (h6:bZm l i m)
 (c1:bZAK a i R m)
 (rowX63:bZ7 a d o R g i e m)
 (I:bZq k a R H xr)
 (a0:bZj k a R H xr)
 (A:bZl l a o R g yr)
 (P:bZh l a o R g yr)
 (c0:bZAs a o R T g uu)
 (e4:bZF3 a o yy R g zz)
 (c4:bZC4 uu zz yr)
 (b2:bZGC l o yy R T g)
 (L:0<= 4-R-T+v)
 (a5:bZC7 k l s a d o z i H)
 (b0:0<= 4-rA)
 (b4:bZQZ R T v rA)
 (d0:bZCh k z)
 (d9:bZH i)
 (g0:bZJK R T rA)
 (l1:bZH1 k z rA)
 (old62:bZE1 k l s a d o z i b yy R H v)
 (score62:bZJy k s a d z i v)
 (uCrj:0<= -(g-yy)+(0)\/0<= (g-yy)-(8))
 (udO:bZBm k)
 (plusmiY:bZLL yr)
 (plusplX:bZJL xr)
 (plusplY:0<= -(yr)\/0<= (yr)-8):
 0<=3*k-1*l+1*a-1*d-3*z+12*i+1*H+1*v:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (ebY k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA fee)
   jFAf
  (jP 34 (wZ5 0xa02dd0270783c117) (jP 36 (jP 44 (wEN 0x1b3000ca9d2581023e982e9d3fcf86022f) (jP 29 (jP 43 (jP 40 (wLk 0x27e0b0008f0e5532398274fdadd25e1ed3a7de0574f544c580ef) (jP 15 (wC 0xc1c81e850) (jP 28 (jD 1414 0x401f1f8cfc) (wEd 0x1b3000c5890852531c264942753d361cbb300ff)))) (jD 1074064 0x1780675c070bd8e2805719cc308c20277a8ce6e753bacb8127)) (wI3 0x6cc3902412d30a08519e28ce9fa7c31201df))) (jP 42 (jP 43 (jP 29 (wMG 0x2ba8338447699aca6753e684a901df) (jP 37 (jP 35 (jP 41 (wGT 0x6bce1a34c290b2c763d043c0781601201df) (wCd 0x28327820381675bf4365)) (wAg 0x28b0201e1877ffe3)) (wI6 0x3af8414090c98c251c502242514ea7d01273801df))) (jP 40 (jP 15 (jP 21 (wFy 0x23ed1e262cc2819011f122a35c5c1c29b85853a9f1013d51fce75d780ff) (wKn 0xe01bc076c480071888da50416a2a529d4e6c0afab7c07f)) (jP 21 (wDk 0x9fd8d9107bcd0a7196041f129e8efc62074f9af09bf0d3e753e7809b8e9f341fccfd7bf80ff) (wJt 0x2f60c01fced79180484e2ba1f6ce705827e8930f81ce75397eaaf025ea5b3c07f))) (jP 29 (wKc 0xedc8243c197345db9d4f2cd981df) (wSk 0x17a005c886e07020ac86022a00c90543afeba281df)))) (wKq 0x2fd402f552af06e0c4ac2e38202281413abf672022f))))
  (_zz8 (_zz5 w m2 g9 j c6) (_zz6 b3 y t p9 f3 C) (_zz6 d6 b6 x f g6 J) (_zz6 a8 u h6 c1 rowX63 I) (_zz5 a0 A P c0 e4) (_zz6 c4 b2 L a5 b0 b4) (_zz6 d0 d9 g0 l1 old62 score62) (_zz6 uCrj udO plusmiY plusplX plusplY bad62))
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem uDBY (r:Cell .four o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .four k l s a d o i b yy P R H T v)
 (det0:umA .four false (k+4*H) o l a g yy R T v fee):
 0<=3*k-1*l+1*a-1*d-3*(a%2)+12*i+1*H+1*v:=by
 have old62:=row_k r pr
 simp only[grade] at old62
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
 refine uDka (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%8)) (fee:=fee) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 .clear * - r0;omega
 .clear * - r3;omega
 .clear * - r0;omega
 .clear * - r34;omega
 .clear * - r35;omega
 .clear * - hh;omega
 .clear * - r5;omega
 .clear * - ;omega
 .clear * - r9;omega
 .clear * - r10 r8;omega
 .clear * - r11;omega
 .clear * - r15 r18;omega
 .clear * - r18 r44 r6 r7;omega
 .clear * - r27;omega
 .clear * - r17;omega
 .clear * - red;omega
 .clear * - r45;omega
 .clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
 .clear * - r38;omega
 .clear * - r10 r12 r8 r9;omega
 .clear * - r10 r21 r8 r9;omega
 .clear * - r18 r19 r41 r43 r8;omega
 .clear * - ex;omega
 .clear * - ex;omega
 .clear * - ey;omega
 .clear * - ey;omega
 .clear * - eu;omega
 .clear * - ez;omega
 .clear * - tv;omega
 .clear * - la;omega
 .clear * - ex ey je op we;omega
 .clear * - pa;omega
 .clear * - ex ey je op we;omega
 .clear * - ex ey je op we;omega
 .clear * - ex ey je op we;omega
 .clear * - ;omega
 .clear * - ex ey je op we;omega
 .clear * - ex ey je op we;omega
 .clear * - old62;omega
 .clear * - score62;omega
 .clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 .clear * - r32;omega
 .clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 .clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 .clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end UnitCompanionFourU66
