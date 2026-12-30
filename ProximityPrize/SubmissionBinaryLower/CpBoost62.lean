import ProximityPrize.SubmissionBinaryLower.BoostArithmeticR62
import ProximityPrize.SubmissionBinaryLower.BoostArithmeticK62
import ProximityPrize.SubmissionBinaryLower.CpBonus61
local notation "OB" a:arg => (by clear * - a;omega)
local notation "OE" a:arg b:arg c:arg d:arg => (by clear * - a b c d;omega)
local notation "OA" => (by clear * - ;omega)
local notation "OC" a:arg b:arg => (by clear * - a b;omega)
local notation "OD" a:arg b:arg c:arg => (by clear * - a b c;omega)
local notation "OG" a:arg b:arg c:arg d:arg e:arg f:arg => (by clear * - a b c d e f;omega)
local notation "OF" a:arg b:arg c:arg d:arg e:arg => (by clear * - a b c d e;omega)
set_option Elab.async false
set_option linter.all false
private abbrev ArR {a b c d:Prop} (x:a) (y:b) (z:c) (w:d):=And.intro (And.intro x y) (And.intro z w)
private abbrev TB {a b c d e f:Prop} (x:a) (y:b) (z:c) (w:d) (u:e) (v:f):=And.intro (And.intro x (And.intro y z)) (And.intro w (And.intro u v))
private abbrev QZ {a b c d e f g:Prop} (x:a) (y:b) (z:c) (w:d) (u:e) (v:f) (q:g):=And.intro (And.intro x (And.intro y z)) (And.intro (And.intro w u) (And.intro v q))
private abbrev MC {a b c d e f g h:Prop} (x:a) (y:b) (z:c) (w:d) (u:e) (v:f) (q:g) (r:h):=And.intro (And.intro (And.intro x y) (And.intro z w)) (And.intro (And.intro u v) (And.intro q r))
open ProximityPrize.SubmissionBinaryLower.IntSum67.Hdr74
open ProximityPrize.SubmissionBinaryLower.IntSum67.ubO
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 12500
set_option maxHeartbeats 145000000
private theorem LI {k l s a d o z i b yy R H T w g e m KZ xr yr uu zz rA rB rC:ℤ}
 (A:0<= -g\/0<= -yy) (B:0<= -a-2*d+3*o+i) (C:0<= -1-d\/0<=d)
 (D:0<=yr-uu\/0<=yr-zz) (J:0<= -d+o-z+i) (K:0<=a-o+2*R-T-2*g+uu)
 (L:0<=yy) (M:0<=a) (N:0<=2*o+4*g-m)
 (Q:0<=2+2*w) (V:0<= -4-yy+g\/0<=yy-g) (C9l:0<=l+2*a-o+4*R-2*g+2*yr)
 (a1:0<=1-z) (a2:0<= -2*d+o) (a6:0<=1+2*d-o)
 (a7:0<= -l+2*i\/0<= -l-o+2*i-2*g+2*m) (b0:0<=g) (b2:0<=k-2*a-4*R+4*H\/0<=k+l-o+4*H-2*g)
 (b3:0<= -xr\/0<= -yr) (b5:0<=a-o-yy+R-g+zz) (b6:0<=2*w+rA)
 (c0:0<=2*o+4*g-3*m\/0<=a-o+i+2*R-2*g+m/\0<= -a+o-i-2*R+2*g-m) (c2:0<= -z\/0<= -1+z) (c4:0<=k+2*i-m)
 (c5:0<= -a+o+yy-R+g-zz) (d0:0<=2*a+2*i+4*R+m) (d2:0<= -d\/0<= -1+d)
 (d3:0<=1-i-H) (d6:0<= -i\/0<= -1+i) (d7:0<= -H\/0<= -1+H)
 (e1:0<= -4-yy+g-yr+rA\/0<=yy-g+yr-rA) (e3:0<= -k+l-o-2*g\/0<= -4+k-l+o+2*g) (e5:0<= -4-k+2*a+2*zz\/0<=k-2*a-2*zz)
 (f5:0<=2-rA) (f6:0<=b) (f8:0<=m)
 (CWX:0<=2*k-2*l+a-z+10*i-b+2*w) (h:0<= -l+2*s-o) (j:0<= -l-2*a+o-4*R+2*g-2*yr)
 (n:0<= -k+2*a+4*R-4*H+2*xr) (p:0<=H) (q:0<=a-z)
 (t:0<= -1-R\/0<=R) (u:0<=2+2*w-xr+yr) (v:0<=i)
 (x:0<=15*k-20*s+3*a+6*d+2*o-z+50*i-2*b) (y:0<=k+3*i+T):0<=k-l+2*a+2*d-4*z+7*i+w:=by
 by_contra! KG
 have CCo:k-l+2*a+2*d-4*z+7*i+w<= -1:=OB KG
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.WO
  (bR 12 (bR 6 (bR 3 (bR 1 (lR k) (bR 2 (lR l) (lR s))) (bR 4 (lR a) (bR 5 (lR d) (lR o)))) (bR 9 (bR 7 (lR z) (bR 8 (lR i) (lR b))) (bR 10 (lR yy) (bR 11 (lR R) (lR H))))) (bR 18 (bR 15 (bR 13 (lR T) (bR 14 (lR w) (lR g))) (bR 16 (lR e) (bR 17 (lR m) (lR KZ)))) (bR 21 (bR 19 (lR xr) (bR 20 (lR yr) (lR uu))) (bR 23 (bR 22 (lR zz) (lR rA)) (bR 24 (lR rB) (lR rC))))))
   PqD
  (jP 2 (jD 529799 0x8ad20127761cff7ee2) (jP 22 (wT4 0xbd50220bf813fa) (jP 28 (jP 31 (jP 15 (wP2 0x163561e4f0a546302) (jD 935052 0x14223219381058067c9cfc793cecbdf259e2)) (jP 0 (wP8 0x87b16d20e103d3f5ec0) (jP 10 (jP 15 (jP 3 (wUA 0x8c653a00cf5428403e9c9684a) (jP 18 (jP 42 (wRO 0x78f0d704160e440c56e787f7dcb7be2) (jP 17 (jP 29 (wMx 0x23b93ca025e7908e31d9fbe3da4b4e0b2) (jP 30 (wSn 0x11aeb21ea7baf214e299d9f1ecf792d5c1b2) (wNu 0x399c922403932d84305a45ce353cbe309d2796012))) (wJ3 0x8ee5b5fc8816147cbd0e4ceb2))) (wMx 0x46758ab8ded1057159f1f3b9d9e132))) (jP 21 (wSs 0x28e325c08fd4902e484c7c3c96919df2) (jP 32 (wJ3 0x5aa520c97868c3f3d7fab012fc2f0) (wUO 0x31eb0a1b21c1010097e9d40d3192f1fe4cd00964cb24)))) (wGm 0x87b16d20e103d3f54c9c0)))) (wCM 0x4d10095cf7ffce2))))
  (MC (TB A B C D J K) (TB L M N Q V C9l) (TB a1 a2 a6 a7 b0 b2) (TB b3 b5 b6 c0 c2 c4) (TB c5 d0 d2 d3 d6 d7) (TB e1 e3 e5 f5 f6 f8) (TB CWX h j n p q) (QZ t u v x y KG CCo))
  (by decide+kernel)
section
variable {o g a h y m k Q l R T θ KI f d s KZ zd i e b H yy P v w:ℤ}
theorem O4A (r:Cell .Aap o g a h y m k Q l R T θ KI f d s KZ zd i e b H yy P v w) (pr:AHb .Aap k l s a d o i b yy P R H T v):
 0<=k-l+2*a+2*d-4*(a%2)+7*i+w:=by
 have K2:=Iyd r pr
 have r0:=r.data.site
 have r3:=r.bs
 have r5:=r.data.leading
 have r6:=r.data.middle
 have r7:=r.data.factor
 have r8:=r.data.tX
 have r9:=r.data.Sk
 have NG:=r.data.AD6
 have NZ:=r.data.oA
 have OI:=r.data.ADp
 have OZ:=r.data.source
 have Nu:=r.data.ABq
 have OP:=r.data.Px
 have LQ:=r.data.Zd
 have Oc:=r.data.ADu
 have Ot:=r.data.polar
 have O6:=r.data.AEc
 have PM:=r.data.AJY
 have Oo:=r.data.Uu
 have Pr:=r.data.mX
 have PN:=r.data.AFy
 have VR:=r.data.ALS
 have UW:=r.g0
 have Qo:=r.g1
 have PT:=r.node
 have My:=r.par
 have TS:=r.s0
 have NA:=r.ke
 have Vo:=r.Ov
 have Vg:=r.h0
 have WK:=r.hc
 have Sj:=r.tp
 have XZ:=r.ro
 have Tw:=r.one
 have Rk:=r.WW
 have RC:=r.AIl
 have tr:=r.tr
 have red:=r.red
 have yr0:=r.yr
 have hh:=r.hh
 have la:=r.ZU
 obtain ⟨Sl,PZ,Oe,Rb,TM,dy⟩:=r.ze rfl
 obtain ⟨J,W,je,we,op⟩:=Amr r.raw rfl
 simp only[Tag.kM,AML.jJ] at op
 obtain ⟨previous,Ext,old₁,old₂⟩:=pr.2 rfl
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.AHq
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,ng,nh,ni,nj,nk⟩:=he
 subst zd
 refine LI (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (w:=w) (g:=g) (e:=e) (m:=m) (KZ:=KZ) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((yr)%4)) (rB:=((xr)%4)) (rC:=((uu)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 .exact OB red
 .exact OE LQ PZ r6 r7
 .exact OA
 .exact OB tw
 .clear * - r0 OZ Nu LQ PZ r5 r6 r7;omega
 .exact OB eu
 .exact OB OP
 .exact OB r5
 .exact OC NG r8
 .clear * - na nb nc nd ne nf ni;omega
 .clear * - na nb nc nd ne nf ng;omega
 .exact OB ey
 .exact OA
 .exact OC Nu LQ
 .exact OC Nu LQ
 .exact OC OI r8
 .exact OB UW
 .exact OC r8 tr
 .exact OB tz
 .exact OB ez
 .clear * - na nb nc nd ne nf ni;omega
 .exact OC Ot r8
 .exact OA
 .exact OB NZ
 .exact OB ez
 .exact OE NG O6 r8 r9
 .exact OA
 .exact OB WK
 .exact OA
 .exact OA
 .clear * - na nb nc nd ne nf ng;omega
 .exact OE ex ey nc nd
 .exact OD ex nc nf
 .exact OG na nb nc nd ne nf
 .exact OB r3
 .exact OB r9
 .simp only[ABY] at K2;linarith only[K2]
 .exact OB Oe
 .exact OB ey
 .exact OB ex
 .exact OB Vg
 .exact OB r5
 .exact OA
 .clear * - na nb nc nd ne nf nj;omega
 .exact OB r0
 .exact OB previous
 .exact OB Sj
end
private theorem LC {k l s a d o z i b yy R H T v g e m KZ xr yr uu zz rA:ℤ}
 (G:0<=2*a+2*i+4*R+m) (J:0<=H) (K:0<= -s\/0<=l-2*s+o)
 (N:0<=i) (P:0<=b) (Q:0<=2-rA)
 (V:0<=2*o+4*g-m) (C9l:0<=a+d-o+R+g\/0<=2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m) (a0:0<=1-z)
 (a1:0<= -e\/0<= -g/\0<=2*d-o\/0<= -1+g/\0<= -1-2*d+o) (a3:0<= -4-3*yy-R+T+3*g+rA\/0<=3*yy+R-T-3*g-rA) (a5:0<= -g\/0<= -yy)
 (a7:0<= -i+e) (b1:0<=15*k-20*s+3*a+6*d+2*o-z+50*i-2*b) (b2:0<=6*k-3*s+2*a+d+22*i-4*b+5*v)
 (b4:0<=uu-zz\/0<= -yr+uu) (c2:0<=l+2*a-o+4*R-2*g+2*yr) (d1:0<=27*k-l-6*s+9*a+6*d-3*o-5*z+86*i+28*v)
 (d2:0<= -a+o-2*R+T+2*g-uu) (d3:0<=m) (d5:0<= -2*l+4*i+3*m)
 (d7:0<=1-e) (d8:0<=a) (e0:0<= -2*d+o)
 (e2:0<=a-o-yy+R-g+zz) (K7:0<=z) (Dm4:0<=253*k-254*s+260*a-180*d+234*o+180*z+660*i-240*b+50*yy-100*H+100*v)
 (CWX:0<=2*k-s+a+d-z+7*i+yy+2*v) (h:0<=2-R-T+2*v) (p:0<=yy)
 (r:0<=k+3*i+T) (t:0<= -R-T+2*v+rA) (w:0<=k+2*i-m)
 (y:0<= -a-2*d+3*o+i):0<=2*k-s+a-d+o+6*i+2*v:=by
 by_contra! KG
 have CCo:2*k-s+a-d+o+6*i+2*v<= -1:=OB KG
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.WO
  (bR 11 (bR 5 (bR 2 (bR 1 (lR k) (lR l)) (bR 3 (lR s) (bR 4 (lR a) (lR d)))) (bR 8 (bR 6 (lR o) (bR 7 (lR z) (lR i))) (bR 9 (lR b) (bR 10 (lR yy) (lR R))))) (bR 17 (bR 14 (bR 12 (lR H) (bR 13 (lR T) (lR v))) (bR 15 (lR g) (bR 16 (lR e) (lR m)))) (bR 20 (bR 18 (lR KZ) (bR 19 (lR xr) (lR yr))) (bR 21 (lR uu) (bR 22 (lR zz) (lR rA))))))
   PqE
  (jP 2 (jP 9 (wZU 0x16e3001c3f0fc8a20b2f70f8bdf99c7dbfc5a62) (jP 9 (jP 10 (wUG 0xc9eae344da033818e48fafc3fb2) (jP 15 (jD 918417 0x76a382689b7610806a0076c3807e309f64cf87770986791a) (wNw 0xfd26f24cd61708be3041354da0f87d7fd3a))) (jP 11 (wA 0x812816) LjB))) (jP 11 (jP 7 (wZt 0x85e5635914e5af04384fc1c4798609fdb0471f8edfbad2d2) (jP 15 (jD 2012052 0x4041d0d613a440b036a09d20a2d605c014c9850a33a41f5219b3da382563e847dcf8f9d26b416d3a208f6a) (jD 1475474 0xca7db6485e697c1f587cf09e3b60c60da44611576e051c7d3ed9d77b364952))) (jP 9 (jD 1159 0x388d200f19) (jP 9 (jP 7 (wZt 0x85e5635914e5af04384fc1c4798609fdb0471faedf9ad2d2) (jD 1876882 0x7fff46e89ce72739c8365369c9e27160964a8b26dfe23e50b47f4577cfaf15de6c139e7108a9a)) LjB))))
  (ArR (MC G J K N P Q V ⟨C9l,a0⟩) (MC a1 a3 a5 a7 b1 b2 b4 ⟨c2,d1⟩) (MC d2 d3 d5 d7 d8 e0 e2 ⟨K7,Dm4⟩) (MC CWX h p r t w y ⟨KG,CCo⟩))
  (by decide+kernel)
section
variable {o g a h y m k Q l R T θ KI f d s KZ zd i e b H yy P v w:ℤ}
theorem Imm (r:Cell .eb o g a h y m k Q l R T θ KI f d s KZ zd i e b H yy P v w) (pr:AHb .eb k l s a d o i b yy P R H T v):
 0<=2*k-s+a-d+o+6*i+2*v:=by
 have K2:=Hg0 r pr
 have K3:=G1C r pr
 have r0:=r.data.site
 have r3:=r.bs
 have r5:=r.data.leading
 have r6:=r.data.middle
 have r7:=r.data.factor
 have r8:=r.data.tX
 have r9:=r.data.Sk
 have NG:=r.data.AD6
 have NZ:=r.data.oA
 have OI:=r.data.ADp
 have OZ:=r.data.source
 have Nu:=r.data.ABq
 have OP:=r.data.Px
 have LQ:=r.data.Zd
 have Oc:=r.data.ADu
 have Ot:=r.data.polar
 have O6:=r.data.AEc
 have PM:=r.data.AJY
 have Oo:=r.data.Uu
 have Pr:=r.data.mX
 have PN:=r.data.AFy
 have VR:=r.data.ALS
 have UW:=r.g0
 have Qo:=r.g1
 have PT:=r.node
 have My:=r.par
 have TS:=r.s0
 have NA:=r.ke
 have Vo:=r.Ov
 have Vg:=r.h0
 have WK:=r.hc
 have Sj:=r.tp
 have XZ:=r.ro
 have Tw:=r.one
 have Rk:=r.WW
 have RC:=r.AIl
 have tr:=r.tr
 have red:=r.red
 have yr0:=r.yr
 have hh:=r.hh
 have la:=r.ZU
 obtain ⟨Sl,PZ,Oe,Rb,TM,dy⟩:=r.ze rfl
 obtain ⟨J,W,je,we,op⟩:=Amr r.raw rfl
 simp only[Tag.kM,AML.jJ] at op
 obtain ⟨previous,Ext,old₁,old₂⟩:=pr.2 rfl
 obtain ⟨pa,pc⟩:=old₁ true
 obtain ⟨pb,pd⟩:=old₁ false
 simp only[Tag.kM,score,ufZ,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 have pe:=old₂ (by simp[Tag.kM])
 simp only[Tag.kM,uey] at pe
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.AHq
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,ng,nh,ni⟩:=he
 subst zd
 refine LC (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (KZ:=KZ) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 .exact OE NG O6 r8 r9
 .exact OB Vg
 .exact OB TM
 .exact OB r0
 .exact OB r3
 .exact OG na nb nc nd ne nf
 .exact OC NG r8
 .exact OF LQ Oc Rk Sl r8
 .exact OA
 .clear * - r0 LQ UW PT Sl PZ r7;omega
 .clear * - ex ey je na nb nc nd ne nf ng nh op we;omega
 .exact OB red
 .exact OB r0
 .exact OB previous
 .exact OB pd
 .exact OB tu
 .exact OB ey
 .exact OB pe
 .exact OB eu
 .exact OB r9
 .exact OE NG OI r8 r9
 .exact OB r0
 .exact OB r5
 .exact OC Nu LQ
 .exact OB ez
 .exact OA
 .simp only[ue7] at K3;linarith only[K3]
 .simp only[ABY] at K2;linarith only[K2]
 .exact OF ex ey je op we
 .exact OB OP
 .exact OB Sj
 .exact OF ex ey je op we
 .exact OB NZ
 .exact OE LQ PZ r6 r7
end
section
variable {o g a h y m k Q l R T θ KI f d s KZ zd i e b H yy P v w:ℤ}
theorem EYi (r:Cell .four o g a h y m k Q l R T θ KI f d s KZ zd i e b H yy P v w) (pr:AHb .four k l s a d o i b yy P R H T v):
 0<=3*k-2*s+a+d+(a%2)+8*i+v:=by
 have r0:=r.data.site
 have r3:=r.bs
 have r5:=r.data.leading
 have r6:=r.data.middle
 have r7:=r.data.factor
 have r8:=r.data.tX
 have r9:=r.data.Sk
 have NG:=r.data.AD6
 have NZ:=r.data.oA
 have OI:=r.data.ADp
 have OZ:=r.data.source
 have Nu:=r.data.ABq
 have OP:=r.data.Px
 have LQ:=r.data.Zd
 have Oc:=r.data.ADu
 have Ot:=r.data.polar
 have O6:=r.data.AEc
 have PM:=r.data.AJY
 have Oo:=r.data.Uu
 have Pr:=r.data.mX
 have PN:=r.data.AFy
 have VR:=r.data.ALS
 have UW:=r.g0
 have Qo:=r.g1
 have PT:=r.node
 have My:=r.par
 have TS:=r.s0
 have NA:=r.ke
 have Vo:=r.Ov
 have Vg:=r.h0
 have WK:=r.hc
 have Sj:=r.tp
 have XZ:=r.ro
 have Tw:=r.one
 have Rk:=r.WW
 have RC:=r.AIl
 have tr:=r.tr
 have red:=r.red
 have yr0:=r.yr
 have hh:=r.hh
 have la:=r.ZU
 obtain ⟨Sl,PZ,Oe,Rb,TM,dy⟩:=r.ze rfl
 obtain ⟨J,W,je,we,op⟩:=Amr r.raw rfl
 simp only[Tag.kM,AML.jJ] at op
 obtain ⟨previous,Ext,old₁,old₂⟩:=pr.2 rfl
 obtain ⟨pa,pc⟩:=old₁ true
 obtain ⟨pb,pd⟩:=old₁ false
 simp only[Tag.kM,score,ufZ,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 have pe:=old₂ (by simp[Tag.kM])
 simp only[Tag.kM,uey] at pe
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.AHq
 have he:=spec.new
 simp only[Tag.extra] at he
 have na:=he
 subst zd
 refine S3B (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (KZ:=KZ) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%8)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 .exact OB ey
 .exact OB NZ
 .exact OB r0
 .exact OE LQ Oo PZ r7
 .exact OB ex
 .exact OB Oe
 .exact OF ex ey je op we
 .exact OB eu
 .exact OB ey
 .exact OB tz
 .exact OG LQ Oo PZ r6 r7 r9
 .exact OF LQ Oc Rk Sl r8
 .exact OB ex
 .exact OC OI r8
 .exact OF ex ey je op we
 .exact OB NA
 .exact OA
 .exact OB pa
 .exact OF ex ey je op we
 .exact OC Ot r8
 .exact OF ex ey je op we
 .exact OB Pr
 .exact OB la
 .exact OB hh
 .exact OF ex ey je op we
 .exact OE LQ PZ r6 r7
 .exact OB XZ
 .exact OE NG O6 r8 r9
 .exact OA
 .exact OF ex ey je op we
 .exact OB WK
 .exact OB tu
 .exact OF ex ey je op we
 .exact OB pb
 .exact OB pc
 .exact OF ex ey je op we
 .exact OC Nu LQ
 .exact OA
 .exact OB r5
 .exact OF ex ey je op we
 .exact OF ex ey je op we
 .exact OB OP
 .exact OC NG r8
 .exact OB pd
 .exact OA
 .exact OF ex ey je op we
 .exact OB red
 .exact OB r0
 .exact OB pe
 .exact OE NG OI r8 r9
 .exact OB tx
 .exact OF ex ey je op we
 .exact OB Vg
 .exact OB ez
 .exact OB r3
 .exact OF ex ey je op we
 .exact OB TM
 .exact OB previous
 .clear * - r0 OZ Nu LQ PZ r5 r6 r7;omega
 .exact OB r9
 .clear * - r0 LQ UW PT Sl PZ r7;omega
 .exact OB TS
 .exact OC Nu LQ
 .exact OA
 .exact OB Sj
 .exact OB r0
 .exact OB UW
 .exact OB r5
end
private theorem LP {k l s a d o z i b yy R H T g e m KZ xr yr uu zz:ℤ}
 (A:0<= -2*d+o) (B:0<=1-z) (C:0<= -b\/0<= -1+b)
 (D:0<=2*a+2*i+4*R+m) (E:0<=k-2*a-4*R+4*H-2*xr) (G:0<=a-z)
 (I:0<= -R+T\/0<= -8+R-T) (L:0<=1+4*R-e+KZ) (P:0<=k-2*a-4*R+4*H\/0<=k+l-o+4*H-2*g)
 (S:0<= -s\/0<= -s-yy-R\/0<= -s-T-g) (U:0<= -l+2*i\/0<= -l-o+2*i-2*g+2*m) (W:0<=k+3*i+T)
 (C9l:0<=7*k-2*l-5*s+2*a-2*z+24*i-8*b+R) (a0:0<=1-e) (a1:0<=a)
 (a2:0<= -g\/0<= -yy) (a3:0<= -b\/0<= -a\/0<= -2+a\/0<=1+k\/0<=R) (a4:0<= -k+2*a+4*R-4*H+2*xr)
 (a5:0<= -d\/0<= -1+d) (a6:0<=yy-g\/0<= -4-yy+g) (a7:0<= -a-2*d+3*o+i)
 (a9:0<=yy) (b1:0<= -2*l+4*i+3*m) (b2:0<=9*k-l-10*s+2*a+4*d-o-3*z+31*i+3*H)
 (b4:0<=g) (b5:0<= -1-d\/0<=d) (b6:0<=2*o+4*g-m)
 (b8:0<=1+2*d-o) (c:0<= -b\/0<= -m\/0<= -1+k+2*i-m) (c1:0<= -H+e)
 (c4:0<=l+o+2*T+2*g\/0<= -2*yy-2*R+2*T+2*g) (c5:0<= -4+k+2*z-xr\/0<= -k-2*z+xr) (d0:0<=l+2*a-o+4*R-2*g+2*yr)
 (d2:0<=m) (d4:0<=b) (d7:0<=17*k-22*s+5*a+6*d-5*z+58*i-8*b+yy+2*R+5*H)
 (BK8:0<=i) (K4:0<=s) (CWX:0<=7*k-l-7*s+2*a+3*d-o-z+23*i-8*b+R+H)
 (h:0<=i-b) (j:0<= -e\/0<= -g/\0<=2*d-o\/0<= -1+g/\0<= -1-2*d+o) (n:0<= -i+e)
 (K8:0<= -s\/0<= -1+s) (K9:0<= -z\/0<= -1+z) (Kj:0<= -o\/0<= -1+o)
 (L8:0<= -xr\/0<= -yr) (r:0<=1-i-H) (u:0<=a+3*i-KZ\/0<=4*i-e+4*m-KZ\/0<=2*a+2*d-3*o+2*i+2*m-KZ)
 (v:0<= -l+2*s-o) (w:0<=H) (x:0<= -4-xr\/0<=xr)
 (y:0<=k+2*i-m):0<=10*k-6*l+3*a+4*d-6*o-11*z+49*i-21*b+2*R+9*H:=by
 by_contra! KG
 have CCo:10*k-6*l+3*a+4*d-6*o-11*z+49*i-21*b+2*R+9*H<= -1:=OB KG
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.WO
  (bR 10 (bR 5 (bR 2 (bR 1 (lR k) (lR l)) (bR 3 (lR s) (bR 4 (lR a) (lR d)))) (bR 7 (bR 6 (lR o) (lR z)) (bR 8 (lR i) (bR 9 (lR b) (lR yy))))) (bR 15 (bR 12 (bR 11 (lR R) (lR H)) (bR 13 (lR T) (bR 14 (lR g) (lR e)))) (bR 18 (bR 16 (lR m) (bR 17 (lR KZ) (lR xr))) (bR 19 (lR yr) (bR 20 (lR uu) (lR zz))))))
   PqF
  (jP 43 (jD 1468042 0x24c1f409f780596449181784904ca4d81d7fd45eb) (jP 31 (jP 9 (jP 25 F2C (jP 8 (jD 1070476 0x30cae0b9187237e1408e63fcf0fca6579e5f0488) (jP 44 (wZu 0x24783a9a974a336c8059c6763e4702bec12b8e03ffd0248) (jP 50 (wGq 0x60f8245453898c5e22a304b3868e73be316a93cf8b0288) (jD 939404 0x10ea02c8c3237c0010cc7f39df925414e7dc9))))) (jP 25 F2C (jP 9 (jP 8 (jP 18 (jD 1074318 0xc6b705d16745fb5e5bc0789a00ff979e1fd597a2f0188) (jP 10 (jP 47 (wI8 0x30d5c03e6e0d38a7d1c53f194a78bfe747fcf53a700fc04a8) (jP 47 (wBB 0xc1f05dc1e33834e26f438a7e3e24c5cf3a3f33cee8e01f8208) (wGa 0x2c2f84e705cc7873744ff2f1d893cb379d1f3c03fcb353dd782f0548))) (wND 0x309f8bb83a31d3d27e5e3600ff8f3c3facf3f83c008))) (jP 42 (wIq 0xe2620478d75919b4e50b180842387b2e75bf84a722e33f180c88) (jP 18 (jD 787598 0x3c00587d0a6c9650408901ff91d6f6693cfe259) (jP 10 (jP 50 (jD 787343 0x1142f6c2379454aa4248a01fca39dd504fc514850047) (jD 1340814 0xc86c488862c241f0bf802451859f0dcd9cefdc4bb284fc2fc8)) (wFx 0x5098c5560b447d2293395c6800ff65804783e2cd9f00b8008))))) (jP 6 (jP 8 (jP 18 (jD 1074319 0x635b82e8b3a2fdaf15e33c4d007fcbcf0feacbd1780c0de6) (wKt 0xc6ee05f18e9e95f6629fcc79e1fd67a17c003e6)) (jP 44 (wLe 0x36102a281cb12cf624ad434f3a9f4f932bb80ff4b24b6) (jP 18 (jP 42 (wB6 0x3064113513b224c1220b6629e873a9fe827b52c579ef01c0bc6) (wY5 0xf00161f429b2294d022407fe475bd9a4f3f894a56)) (wZv 0x58d57025624749d29b982248a61cb3e787e566684ac020e66)))) (jP 2 (jP 45 (jD 930700 0x86860c40478f01fe285aa8d24e9f204de9a0a) (jP 30 (jP 15 (wRo 0x3434c412b8c258c510ba000087986c781474bdae63ae8c8d632) (jP 19 (jD 795790 0xc6cc16c790440050023e0e09e2f558c4c66) (wFx 0x286ab041b1c37d32360310820386a96b9e1f295a5aa6a9))) (wZa 0x386ad04fc6e5951e1b4a9406e70b1d2fb72904e04bc466bb2))) (jD 796042 0x41ad01b46106d2281b73f5f43462)))))) (jP 16 (jP 45 (jD 787851 0x143b07103691c9b3c03c7fcc34af177b0) (jP 28 (jP 47 LjY (jP 25 F2C (jP 47 LjZ Lja))) (jP 25 F2C (jP 28 Ljb Ljc)))) (jP 16 (wC 0xc0a820856) (jP 28 (jP 47 LjY (jP 25 F2C (jP 47 (jP 45 (jD 529035 0x7574c027021c603a9895b80bd207f) LjZ) Lja))) (jP 28 (jP 25 F2C (jP 45 (jP 16 (jP 47 (wA7 0x1320732083a9f07ad710) (jP 47 (wAu 0x26230810753f03cb428b50) (wBn 0x990a0c041d4f83d688590))) (jP 16 (jD 132484 0x6b390) (wGQ 0x223b2dc00eb7c0fad5cf0))) Ljb)) Ljc))))))
  (MC (TB A B C D E G) (QZ I L P S U W C9l) (QZ a0 a1 a2 a3 a4 a5 a6) (QZ a7 a9 b1 b2 b4 b5 b6) (TB b8 c c1 c4 c5 d0) (QZ d2 d4 d7 BK8 K4 CWX h) (QZ j n K8 K9 Kj L8 r) (QZ u v w x y KG CCo))
  (by decide+kernel)
section
variable {o g a h y m k Q l R T θ KI f d s KZ zd i e b H yy P v w:ℤ}
theorem EsF (r:Cell .eight o g a h y m k Q l R T θ KI f d s KZ zd i e b H yy P v w) (pr:AHb .eight k l s a d o i b yy P R H T v):
 0<=10*k-6*l+3*a+4*d-6*o-11*(a%2)+49*i-21*b+2*R+9*H:=by
 have K2:=Dov r pr
 have r0:=r.data.site
 have r3:=r.bs
 have r5:=r.data.leading
 have r6:=r.data.middle
 have r7:=r.data.factor
 have r8:=r.data.tX
 have r9:=r.data.Sk
 have NG:=r.data.AD6
 have NZ:=r.data.oA
 have OI:=r.data.ADp
 have OZ:=r.data.source
 have Nu:=r.data.ABq
 have OP:=r.data.Px
 have LQ:=r.data.Zd
 have Oc:=r.data.ADu
 have Ot:=r.data.polar
 have O6:=r.data.AEc
 have PM:=r.data.AJY
 have Oo:=r.data.Uu
 have Pr:=r.data.mX
 have PN:=r.data.AFy
 have VR:=r.data.ALS
 have UW:=r.g0
 have Qo:=r.g1
 have PT:=r.node
 have My:=r.par
 have TS:=r.s0
 have NA:=r.ke
 have Vo:=r.Ov
 have Vg:=r.h0
 have WK:=r.hc
 have Sj:=r.tp
 have XZ:=r.ro
 have Tw:=r.one
 have Rk:=r.WW
 have RC:=r.AIl
 have tr:=r.tr
 have red:=r.red
 have yr0:=r.yr
 have hh:=r.hh
 have la:=r.ZU
 obtain ⟨Sl,PZ,Oe,Rb,TM,dy⟩:=r.ze rfl
 obtain ⟨J,W,je,we,op⟩:=Amr r.raw rfl
 simp only[Tag.kM,AML.jJ] at op
 obtain ⟨previous,Ext,old₁,old₂⟩:=pr.2 rfl
 obtain ⟨pa,pc⟩:=old₁ true
 obtain ⟨pb,pd⟩:=old₁ false
 simp only[Tag.kM,score,ufZ,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 have pe:=old₂ (by simp[Tag.kM])
 simp only[Tag.kM,uey] at pe
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.AHq
 have he:=spec.new
 simp only[Tag.extra] at he
 have na:=he
 subst zd
 refine LP (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (g:=g) (e:=e) (m:=m) (KZ:=KZ) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 .exact OC Nu LQ
 .exact OA
 .exact OA
 .exact OE NG O6 r8 r9
 .exact OB ex
 .exact OB r5
 .exact OF ex ey je op we
 .exact OB XZ
 .exact OC r8 tr
 .exact OD LQ PN Sl
 .exact OC OI r8
 .exact OB Sj
 .exact OB pc
 .exact OB r0
 .exact OB r5
 .exact OB red
 .exact OF r0 NZ r3 Tw r9
 .exact OB ex
 .exact OA
 .exact OF ex ey je op we
 .exact OE LQ PZ r6 r7
 .exact OB OP
 .exact OE NG OI r8 r9
 .exact OB pa
 .exact OB UW
 .exact OA
 .exact OC NG r8
 .exact OC Nu LQ
 .exact OD r0 r3 Vo
 .exact OB hh
 .exact OB la
 .exact OF ex ey je op we
 .exact OB ey
 .exact OB r9
 .exact OB r3
 .exact OB pd
 .exact OB r0
 .exact OB TS
 .simp only[ABY] at K2;linarith only[K2]
 .exact OB r3
 .clear * - r0 LQ UW PT Sl PZ r7;omega
 .exact OB r0
 .exact OA
 .exact OA
 .exact OA
 .exact OD tx ty tz
 .exact OB WK
 .exact OE LQ Oo PZ r7
 .exact OB Oe
 .exact OB Vg
 .exact OF ex ey je op we
 .exact OB NZ
end
section
variable {o g a h y m k Q l R T θ KI f d s KZ zd i e b H yy P v w:ℤ}
theorem LYV (r:Cell .ha o g a h y m k Q l R T θ KI f d s KZ zd i e b H yy P v w) (pr:AHb .ha k l s a d o i b yy P R H T v):
 0<=12*k-17*s+6*a-d+7*o-11*(a%2)+49*i-2*b+22*yy-R+2*H+2*T+11*v+2*w:=by
 have K2:=Iye r pr
 have K3:=G1C r pr
 have r0:=r.data.site
 have r3:=r.bs
 have r5:=r.data.leading
 have r6:=r.data.middle
 have r7:=r.data.factor
 have r8:=r.data.tX
 have r9:=r.data.Sk
 have NG:=r.data.AD6
 have NZ:=r.data.oA
 have OI:=r.data.ADp
 have OZ:=r.data.source
 have Nu:=r.data.ABq
 have OP:=r.data.Px
 have LQ:=r.data.Zd
 have Oc:=r.data.ADu
 have Ot:=r.data.polar
 have O6:=r.data.AEc
 have PM:=r.data.AJY
 have Oo:=r.data.Uu
 have Pr:=r.data.mX
 have PN:=r.data.AFy
 have VR:=r.data.ALS
 have UW:=r.g0
 have Qo:=r.g1
 have PT:=r.node
 have My:=r.par
 have TS:=r.s0
 have NA:=r.ke
 have Vo:=r.Ov
 have Vg:=r.h0
 have WK:=r.hc
 have Sj:=r.tp
 have XZ:=r.ro
 have Tw:=r.one
 have Rk:=r.WW
 have RC:=r.AIl
 have tr:=r.tr
 have red:=r.red
 have yr0:=r.yr
 have hh:=r.hh
 have la:=r.ZU
 obtain ⟨Sl,PZ,Oe,Rb,TM,dy⟩:=r.ze rfl
 obtain ⟨J,W,je,we,op⟩:=Amr r.raw rfl
 simp only[Tag.kM,AML.jJ] at op
 obtain ⟨previous,Ext,old₁,old₂⟩:=pr.2 rfl
 obtain ⟨pa,pc⟩:=old₁ true
 obtain ⟨pb,pd⟩:=old₁ false
 simp only[Tag.kM,score,ufZ,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 have pe:=old₂ (by simp[Tag.kM])
 simp only[Tag.kM,uey] at pe
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.AHq
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,⟨ng,nh,ni,nj,nk⟩,nl⟩:=he
 subst zd
 refine S3A (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (KZ:=KZ) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%4)) (rB:=((xr+uu)%4)) (rD:=((R-T+xr+uu)%4)) (rE:=((xr)%4)) (rF:=((yr)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 .exact OA
 .exact OB Vg
 .exact OA
 .exact OB NZ
 .exact OC ex nc
 .clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 .exact OB UW
 .exact OB ez
 .exact OB r3
 .exact OB pc
 .exact OB r5
 .exact OF ex ey je op we
 .exact OB Sj
 .exact OB ex
 .exact OB WK
 .exact OA
 .exact OB eu
 .exact OG na nb nc nd ne nf
 .exact OF ex ey je op we
 .exact OF LQ Oc Rk Sl r8
 .exact OD LQ PN Sl
 .exact OC OI r8
 .exact OE LQ PZ r6 r7
 .exact OG na nb nc nd ne nf
 .exact OB eu
 .exact OB pe
 .exact OG na nb nc nd ne nf
 .clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 .exact OB NA
 .exact OA
 .exact OB r0
 .exact OB red
 .exact OB r5
 .exact OA
 .exact OB la
 .clear * - na nb nc nd ne nf nl;omega
 .exact OB ex
 .exact OB tz
 .exact OB ey
 .exact OG na nb nc nd ne nf
 .exact OB ez
 .exact OB TM
 .clear * - na nb nc nd ne nf nl;omega
 .exact OB tu
 .exact OA
 .exact OB nd
 .exact OB r0
 .exact OB ty
 .exact OC NG r8
 .exact OA
 .exact OB hh
 .exact OB nf
 .exact OA
 .exact OB TS
 .exact OB r9
 .exact OE NG OI r8 r9
 .exact OA
 .clear * - r0 LQ UW PT Sl PZ r7;omega
 .exact OG na nb nc nd ne nf
 .exact OB tx
 .exact OE NG O6 r8 r9
 .exact OF ex ey je op we
 .clear * - r0 OZ Nu LQ PZ r5 r6 r7;omega
 .exact OB pa
 .exact OA
 .exact OB pb
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .exact OC Nu LQ
 .exact OB previous
 .exact OA
 .simp only[ue7] at K3;linarith only[K3]
 .simp only[ABY] at K2;linarith only[K2]
 .exact OB ey
 .clear * - r0 OZ Nu LQ PZ r5 r6 r7;omega
 .exact OA
 .exact OG na nb nc nd ne nf
 .exact OB r3
 .exact OB pd
 .exact OG na nb nc nd ne nf
 .exact OG na nb nc nd ne nf
 .exact OA
 .exact OA
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 .exact OA
 .exact OF ex ey je op we
 .exact OG na nb nc nd ne nf
 .exact OG na nb nc nd ne nf
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .exact OA
 .exact OC Nu LQ
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .exact OB Oe
 .clear * - na nb nc nd ne nf nh;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .exact OG na nb nc nd ne nf
 .exact OB OP
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 .exact OB r0
 .exact OB tw
end
private theorem LL {k l s a d o z i b yy R H T v g e m KZ xr yr uu zz rA rB rC:ℤ}
 (F:0<=3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v) (J:0<=1-z) (d4:0<= -2*d+o)
 (f9:0<=15*k-20*s+3*a+6*d+2*o-z+50*i-2*b) (CWX:0<=2*k-l-s+a+2*d-o-z+7*i-3*b+2*yy+v) (h:0<=i-b)
 (p:0<=a-z) (t:0<= -l+2*s-o):0<=2*k-l-s+a-2*z+8*i-2*b+2*yy+v:=by
 by_contra! KG
 have CCo:2*k-l-s+a-2*z+8*i-2*b+2*yy+v<= -1:=OB KG
 linarith only[F,J,d4,f9,CWX,h,p,t,CCo]
section
variable {o g a h y m k Q l R T θ KI f d s KZ zd i e b H yy P v w:ℤ}
theorem Imn (r:Cell .hb o g a h y m k Q l R T θ KI f d s KZ zd i e b H yy P v w) (pr:AHb .hb k l s a d o i b yy P R H T v):
 0<=2*k-l-s+a-2*(a%2)+8*i-2*b+2*yy+v:=by
 have K2:=Hg1 r pr
 have r0:=r.data.site
 have r3:=r.bs
 have r5:=r.data.leading
 have r6:=r.data.middle
 have r7:=r.data.factor
 have r8:=r.data.tX
 have r9:=r.data.Sk
 have NG:=r.data.AD6
 have NZ:=r.data.oA
 have OI:=r.data.ADp
 have OZ:=r.data.source
 have Nu:=r.data.ABq
 have OP:=r.data.Px
 have LQ:=r.data.Zd
 have Oc:=r.data.ADu
 have Ot:=r.data.polar
 have O6:=r.data.AEc
 have PM:=r.data.AJY
 have Oo:=r.data.Uu
 have Pr:=r.data.mX
 have PN:=r.data.AFy
 have VR:=r.data.ALS
 have UW:=r.g0
 have Qo:=r.g1
 have PT:=r.node
 have My:=r.par
 have TS:=r.s0
 have NA:=r.ke
 have Vo:=r.Ov
 have Vg:=r.h0
 have WK:=r.hc
 have Sj:=r.tp
 have XZ:=r.ro
 have Tw:=r.one
 have Rk:=r.WW
 have RC:=r.AIl
 have tr:=r.tr
 have red:=r.red
 have yr0:=r.yr
 have hh:=r.hh
 have la:=r.ZU
 obtain ⟨Sl,PZ,Oe,Rb,TM,dy⟩:=r.ze rfl
 obtain ⟨J,W,je,we,op⟩:=Amr r.raw rfl
 simp only[Tag.kM,AML.jJ] at op
 obtain ⟨previous,Ext,old₁,old₂⟩:=pr.2 rfl
 obtain ⟨pa,pc⟩:=old₁ true
 obtain ⟨pb,pd⟩:=old₁ false
 simp only[Tag.kM,score,ufZ,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 have pe:=old₂ (by simp[Tag.kM])
 simp only[Tag.kM,uey] at pe
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.AHq
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,ng,⟨nh,ni⟩⟩:=he
 subst zd
 refine LL (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (KZ:=KZ) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%4)) (rB:=((xr)%4)) (rC:=((yr)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 .exact OB pc
 .exact OA
 .exact OC Nu LQ
 .exact OB previous
 .simp only[ABY] at K2;linarith only[K2]
 .exact OB r3
 .exact OB r5
 .exact OB Oe
end
private theorem L9 {k l s a d o z i b yy R H T w g e m KZ xr yr uu zz rA rB rC rD:ℤ}
 (F:0<=k+3*i+T) (I:0<= -i+e) (S:0<=1+4*R-e+KZ)
 (a0:0<=1+2*d-o) (a5:0<=a+3*i-KZ\/0<=4*i-e+4*m-KZ\/0<=2*a+2*d-3*o+2*i+2*m-KZ) (a9:0<= -2*l+4*i+3*m)
 (c5:0<=1-i-H) (c6:0<=z) (d6:0<=a)
 (d7:0<=1+2*d+i) (e3:0<= -i\/0<= -1+i) (K6:0<=i-b)
 (K5:0<=KZ+4*T+1) (f0:0<=2*o+4*g-m) (f2:0<= -2-k\/0<=k)
 (g9:0<=1-e) (h:0<= -a-2*d+3*o+i) (h0:0<=m)
 (n:0<= -e\/0<= -g/\0<=2*d-o\/0<= -1+g/\0<= -1-2*d+o) (L5:0<= -b\/0<=a-1\/0<=k+2*i-1) (L6:0<= -b\/0<= -m\/0<=k+2*i-m-1)
 (L7:0<=a-z-2\/0<=z-a) (p:0<=k-2*a-4*R+4*H\/0<=k+l-o+4*H-2*g) (r:0<=k+2*i-m)
 (v:0<=i):0<=2*k+d+z+7*i-2*b+2*T:=by
 by_contra! KG
 have CCo:2*k+d+z+7*i-2*b+2*T<= -1:=OB KG
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.WO
  (bR 13 (bR 6 (bR 3 (bR 1 (lR k) (bR 2 (lR l) (lR s))) (bR 4 (lR a) (bR 5 (lR d) (lR o)))) (bR 9 (bR 7 (lR z) (bR 8 (lR i) (lR b))) (bR 11 (bR 10 (lR yy) (lR R)) (bR 12 (lR H) (lR T))))) (bR 19 (bR 16 (bR 14 (lR w) (bR 15 (lR g) (lR e))) (bR 17 (lR m) (bR 18 (lR KZ) (lR xr)))) (bR 22 (bR 20 (lR yr) (bR 21 (lR uu) (lR zz))) (bR 24 (bR 23 (lR rA) (lR rB)) (bR 25 (lR rC) (lR rD))))))
   PqG
  (jP 19 (wE1 0xb40814d9ecfd3) (jP 20 (wE1 0xb80814d9ebfd4) (jP 18 (wCM 0x5b840a5819edfd2) (jP 19 (jP 21 (jP 10 (wVx 0x3909cd9a2e7b3c44a) (jP 18 (jD 394761 0x698060fc785c07bd5fc08a5) (jP 4 (jP 22 (wQE 0x34819071aa1f9207071eafe0cae5534) (jD 787342 0x4d2f8c6489dac3f03958f673c049f00fe8a4c)) (jP 4 (jP 20 (jP 22 (wQJ 0x690320e3520fc9038119eafe04213e5ca934) (wIX 0xd30641c6887e0c38247abf8202717df1524)) Ljd) (jP 20 (jP 22 (wMO 0x34aa641c6a87e481c1c7abf830279e5534) (wMO 0x34e19071e07e0c387b3f8101f17df1524)) (jP 22 (wWJ 0xb961942e6c0792006033d5e30004e4ca94) (wWJ 0xb949902e6b0780454433d3e31789dc6a44))))))) (wHL 0x348041f3a0c073d5f6193)) (jP 14 (wJ 0xa01207283c826) (jP 4 (jD 930954 0x23c889c0479302399a9339f1f27984) (jP 4 (jP 20 (wRB 0x3a0620aa1ecfc24244) Ljd) (jP 20 (wDo 0x3cc6079b9a939ebf824a44) (wVy 0xe4980e6cd133d7e54c84)))))))))
  (ArR (TB F I S a0 a5 a9) (QZ c5 c6 d6 d7 e3 K6 K5) (QZ f0 f2 g9 h h0 n L5) (QZ L6 L7 p r v KG CCo))
  (by decide+kernel)
section
variable {o g a h y m k Q l R T θ KI f d s KZ zd i e b H yy P v w:ℤ}
theorem Haw (r:Cell .qa o g a h y m k Q l R T θ KI f d s KZ zd i e b H yy P v w) (pr:AHb .qa k l s a d o i b yy P R H T v):
 0<=2*k+d+(a%2)+7*i-2*b+2*T:=by
 have r0:=r.data.site
 have r3:=r.bs
 have r5:=r.data.leading
 have r6:=r.data.middle
 have r7:=r.data.factor
 have r8:=r.data.tX
 have r9:=r.data.Sk
 have NG:=r.data.AD6
 have NZ:=r.data.oA
 have OI:=r.data.ADp
 have OZ:=r.data.source
 have Nu:=r.data.ABq
 have OP:=r.data.Px
 have LQ:=r.data.Zd
 have Oc:=r.data.ADu
 have Ot:=r.data.polar
 have O6:=r.data.AEc
 have PM:=r.data.AJY
 have Oo:=r.data.Uu
 have Pr:=r.data.mX
 have PN:=r.data.AFy
 have VR:=r.data.ALS
 have UW:=r.g0
 have Qo:=r.g1
 have PT:=r.node
 have My:=r.par
 have TS:=r.s0
 have NA:=r.ke
 have Vo:=r.Ov
 have Vg:=r.h0
 have WK:=r.hc
 have Sj:=r.tp
 have XZ:=r.ro
 have Tw:=r.one
 have Rk:=r.WW
 have RC:=r.AIl
 have tr:=r.tr
 have red:=r.red
 have yr0:=r.yr
 have hh:=r.hh
 have la:=r.ZU
 obtain ⟨Sl,PZ,Oe,Rb,TM,dy⟩:=r.ze rfl
 obtain ⟨J,W,je,we,op⟩:=Amr r.raw rfl
 simp only[Tag.kM,AML.jJ] at op
 obtain ⟨previous,Ext,old₁,old₂⟩:=pr.2 rfl
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.AHq
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨na,nb,⟨nc,nd,ne,nf,ng⟩⟩:=he
 subst zd
 refine L9 (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (w:=w) (g:=g) (e:=e) (m:=m) (KZ:=KZ) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%2)) (rB:=((xr+uu)%2)) (rC:=((xr)%2)) (rD:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 .exact OB Sj
 .exact OB r0
 .exact OB XZ
 .exact OC Nu LQ
 .exact OE LQ Oo PZ r7
 .exact OE NG OI r8 r9
 .exact OB WK
 .exact OA
 .exact OB r5
 .clear * - r0 OZ Nu LQ PZ r5 r6 r7;omega
 .exact OA
 .exact OB r3
 .exact OB Pr
 .exact OC NG r8
 .exact OB NA
 .exact OB r0
 .exact OE LQ PZ r6 r7
 .exact OB r9
 .clear * - r0 LQ UW PT Sl PZ r7;omega
 .exact OF Vo r9 r3 r0 r5
 .exact OF Vo r9 r3 r0 r5
 .exact OA
 .exact OC r8 tr
 .exact OB NZ
 .exact OB r0
end
section
variable {o g a h y m k Q l R T θ KI f d s KZ zd i e b H yy P v w:ℤ}
theorem CqM (r:Cell .nq o g a h y m k Q l R T θ KI f d s KZ zd i e b H yy P v w) (pr:AHb .nq k l s a d o i b yy P R H T v):
 0<=12*k-4*l-10*s+a+4*d-(a%2)+49*i-8*b+4*P-2*R+T+2*w:=by
 have K2:=CdV r pr
 have r0:=r.data.site
 have r3:=r.bs
 have r5:=r.data.leading
 have r6:=r.data.middle
 have r7:=r.data.factor
 have r8:=r.data.tX
 have r9:=r.data.Sk
 have NG:=r.data.AD6
 have NZ:=r.data.oA
 have OI:=r.data.ADp
 have OZ:=r.data.source
 have Nu:=r.data.ABq
 have OP:=r.data.Px
 have LQ:=r.data.Zd
 have Oc:=r.data.ADu
 have Ot:=r.data.polar
 have O6:=r.data.AEc
 have PM:=r.data.AJY
 have Oo:=r.data.Uu
 have Pr:=r.data.mX
 have PN:=r.data.AFy
 have VR:=r.data.ALS
 have UW:=r.g0
 have Qo:=r.g1
 have PT:=r.node
 have My:=r.par
 have TS:=r.s0
 have NA:=r.ke
 have Vo:=r.Ov
 have Vg:=r.h0
 have WK:=r.hc
 have Sj:=r.tp
 have XZ:=r.ro
 have Tw:=r.one
 have Rk:=r.WW
 have RC:=r.AIl
 have tr:=r.tr
 have red:=r.red
 have yr0:=r.yr
 have hh:=r.hh
 have la:=r.ZU
 obtain ⟨Sl,PZ,Oe,Rb⟩:=r.nz rfl
 have nonzero:=pr.1 rfl
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.AHq
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨na,nb,⟨nc,nd,ne,nf,ng⟩⟩:=he
 refine S3C (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (w:=w) (g:=g) (e:=e) (m:=m) (KZ:=KZ) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (y:=y) (KI:=KI) (zd:=zd) (P:=P) (rA:=((xr+uu)%2)) (rB:=((xr)%2)) (rC:=((-yy+g)%2)) (rD:=((yr)%2)) (rE:=((-yy+g+xr+yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 .exact OC r6 r7
 .exact OD LQ My Oe
 .exact OE r0 LQ Qo PT
 .exact OB tw
 .exact OD LQ Oc RC
 .exact OB ez
 .exact OB r3
 .exact OB r0
 .exact OB yr0
 .exact OB OZ
 .exact OB NA
 .exact OC OI r8
 .exact OC LQ My
 .exact OB r0
 .exact OA
 .exact OB nb
 .exact OC LQ PN
 .exact OC na NA
 .exact OA
 .exact OC ex Oe
 .exact OC Ot r8
 .exact OA
 .exact OA
 .exact OB nonzero
 .exact OA
 .exact OB OP
 .exact OC r8 tr
 .exact OB Qo
 .exact OB ex
 .exact OE Oo r6 r7 r9
 .exact OC NG r8
 .exact OD Rb r7 r8
 .exact OB ex
 .exact OB r5
 .exact OB eu
 .exact OB Pr
 .exact OB ty
 .exact OC LQ PN
 .exact OE LQ Oc Rk r8
 .exact OE NG O6 r8 r9
 .exact OB r0
 .exact OB WK
 .exact OB nb
 .exact OA
 .exact OB UW
 .exact OA
 .exact OA
 .exact OB XZ
 .exact OB hh
 .exact OA
 .exact OB r5
 .exact OB r9
 .exact OA
 .exact OC Nu LQ
 .exact OA
 .exact OB Oe
 .exact OA
 .exact OA
 .simp only[ABY] at K2;linarith only[K2]
 .exact OB NZ
 .exact OA
 .exact OB OZ
 .exact OA
 .exact OA
 .exact OB NA
 .exact OA
 .exact OA
 .exact OC na NA
 .exact OD eu ex na
 .exact OB ey
 .exact OC Nu LQ
 .exact OA
 .exact OA
 .exact OA
 .exact OB Sl
 .exact OA
 .exact OB Sj
 .exact OE NG OI r8 r9
 .exact OA
 .exact OE r0 LQ UW PT
 .exact OB Oe
 .exact OB nd
 .exact OB Oe
 .exact OB PZ
end
section
variable {o g a h y m k Q l R T θ KI f d s KZ zd i e b H yy P v w:ℤ}
theorem EYj (r:Cell .nr o g a h y m k Q l R T θ KI f d s KZ zd i e b H yy P v w) (pr:AHb .nr k l s a d o i b yy P R H T v):
 0<=83*k-15*l-93*s+22*a+27*d+13*o-22*(a%2)+299*i-48*b+48*yy+5*P-8*R+T+24*v:=by
 have K2:=D3X r pr
 have K3:=G1C r pr
 have r0:=r.data.site
 have r3:=r.bs
 have r5:=r.data.leading
 have r6:=r.data.middle
 have r7:=r.data.factor
 have r8:=r.data.tX
 have r9:=r.data.Sk
 have NG:=r.data.AD6
 have NZ:=r.data.oA
 have OI:=r.data.ADp
 have OZ:=r.data.source
 have Nu:=r.data.ABq
 have OP:=r.data.Px
 have LQ:=r.data.Zd
 have Oc:=r.data.ADu
 have Ot:=r.data.polar
 have O6:=r.data.AEc
 have PM:=r.data.AJY
 have Oo:=r.data.Uu
 have Pr:=r.data.mX
 have PN:=r.data.AFy
 have VR:=r.data.ALS
 have UW:=r.g0
 have Qo:=r.g1
 have PT:=r.node
 have My:=r.par
 have TS:=r.s0
 have NA:=r.ke
 have Vo:=r.Ov
 have Vg:=r.h0
 have WK:=r.hc
 have Sj:=r.tp
 have XZ:=r.ro
 have Tw:=r.one
 have Rk:=r.WW
 have RC:=r.AIl
 have tr:=r.tr
 have red:=r.red
 have yr0:=r.yr
 have hh:=r.hh
 have la:=r.ZU
 obtain ⟨Sl,PZ,Oe,Rb⟩:=r.nz rfl
 have nonzero:=pr.1 rfl
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.AHq
 have A4I:=spec.quo rfl
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨na,nb,⟨nc,nd⟩⟩:=he
 refine S3D (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (KZ:=KZ) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (y:=y) (KI:=KI) (zd:=zd) (P:=P) (rA:=((-yy+g)%2)) (rB:=((xr)%2)) (rC:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 .exact OD LQ Oc RC
 .exact OB ey
 .exact OB tw
 .exact OE r0 LQ Qo PT
 .exact OB nonzero
 .exact OD r0 r3 Vo
 .exact OB eu
 .exact OB nc
 .exact OB Pr
 .exact OB r0
 .exact OA
 .exact OB NZ
 .exact OE r0 LQ UW PT
 .exact OB r0
 .exact OC OI r8
 .exact OB WK
 .exact OB PZ
 .exact OB r5
 .exact OB OP
 .exact OB tu
 .exact OE NG OI r8 r9
 .exact OB Vg
 .exact OF r0 NZ r3 Tw r9
 .exact OC NZ r9
 .exact OB eu
 .exact OC NG r8
 .exact OB Qo
 .exact OC r6 r7
 .exact OB ey
 .exact OB UW
 .exact OE LQ Oc Rk r8
 .exact OB ex
 .exact OE NG O6 r8 r9
 .exact OB OZ
 .exact OC LQ PN
 .exact OB nd
 .exact OE r0 r3 Vo r5
 .exact OA
 .exact OB red
 .exact OB ty
 .exact OD Rb r7 r8
 .exact OB tz
 .exact OB ex
 .exact OB ez
 .exact OB nc
 .exact OB r0
 .exact OA
 .exact OB A4I
 .exact OB r9
 .exact OB Oe
 .exact OE Oo r6 r7 r9
 .exact OA
 .exact OB hh
 .exact OA
 .exact OA
 .exact OC Nu LQ
 .exact OA
 .exact OB NA
 .exact OA
 .exact OA
 .exact OB OZ
 .exact OB nb
 .exact OA
 .exact OB NA
 .exact OA
 .exact OB tv
 .exact OE eu ex na nb
 .simp only[ue7] at K3;linarith only[K3]
 .simp only[ABY] at K2;linarith only[K2]
 .exact OB r3
 .exact OB nd
 .exact OA
 .exact OE eu ex na nb
 .exact OA
 .exact OA
 .exact OB r5
 .exact OA
 .exact OB r3
 .exact OA
 .exact OB ex
 .exact OA
 .exact OA
 .exact OC r8 tr
 .exact OD eu ex nb
 .exact OB ex
 .exact OB yr0
 .exact OE eu ex na nb
 .exact OB tx
 .exact OB ex
 .exact OA
 .exact OA
 .exact OB Sj
 .exact OA
 .exact OA
 .exact OB A4I
 .exact OE eu ex na nb
 .exact OA
 .exact OA
 .exact OB ez
 .exact OD eu ex nb
 .exact OD na nb Oe
 .exact OB Oe
 .exact OB TS
 .exact OB XZ
 .exact OA
 .exact OE eu ex na nb
 .exact OC Ot r8
 .exact OC Nu LQ
 .exact OB Sl
end
