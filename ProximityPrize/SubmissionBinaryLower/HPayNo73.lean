import ProximityPrize.SubmissionBinaryLower.IntSum73
import ProximityPrize.SubmissionBinaryLower.F3Parity73
import ProximityPrize.SubmissionBinaryLower.F3Contact73
set_option Elab.async false
set_option linter.all false
section ProofsHPayNo73
set_option maxHeartbeats 18500000
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
open ProximityPrize.SubmissionBinaryLower.tW
namespace fMo
abbrev WD:=Proof.step
end fMo
open fMo
set_option maxRecDepth 22000
set_option maxHeartbeats 125000000 in
private lemma mZy{i b v k r e w g a z u n D m t xx0 yn remG remU:ℤ}
 (B:0<=i)
 (C:0<=b)
 (E:0<=1-i-v)
 (G:0<=1-e)
 (H:0<=r)
 (I:0<=k+i)
 (J:0<=2*k-w-4*v+3*i-b)
 (d:0<=a)
 (f:u<=z+k-r+w/\z+k-r+w<=u)
 (h:0<=D+remU)
 (j:0<=1-remU)
 (l:0<=k-a-2*g+2*w\/0<=2*k-r+2*w)
 (o:g<=0/\0<=g)
 (p:0<=r+i-w)
 (q:0 <=-v\/0<=r-2)
 (s:0 <=-v\/0<=w\/0<=k+w-1)
 (x:0<=D+k-r+w\/0<=D-k+r-w)
 (y:0<=D+u-z-a-2*g+w+r+e+1)
 (A:0 <=-1-(800*i-1452*v+400*k+800*r-400*e-775*g+400*D))
 (c:0<=(-2)-(r-e)\/0<=(r-e)-(0)):False:=by
 exact tW.Ci
  (jYH i b v k r e w g a z u n D m t xx0 yn remG remU)
  jNU
  (WD 19 (nN 0x3df027) (WD 14 (WD 16 (jI 1479816 0x98f0306be3c78f1ecfc78b1e1b57e) (WD 11 (jI 1479817 0x2dd88c70a57a31c7b3f1e2c786d5c98eb) (jI 1479817 0x2b06b63c0c71e3c7b3f1e2c786d5c98eb))) (WD 15 (jI 1311373 0x27804e6653f13f04f04f09f9df49f13f3e1e5663e03b) (WD 15 (jI 1311371 0x5f0658f18f8c798f28b0c73533e198e63e03b) (jI 1610379 0x400bc8a54af895fb1e92be561cc78f739f0f1e257e03b)))))
  ⟨⟨⟨⟨B,C⟩,⟨E,⟨G,H⟩⟩⟩,⟨⟨I,J⟩,⟨d,⟨f,h⟩⟩⟩⟩,⟨⟨⟨j,l⟩,⟨o,⟨p,q⟩⟩⟩,⟨⟨s,x⟩,⟨y,⟨A,c⟩⟩⟩⟩⟩
  (by decide+kernel)
set_option maxHeartbeats 125000000 in
private lemma mZz{i b v k r e w g a z u n D m t xx0 yn remG remU:ℤ}
 (q:0<=i)
 (s:0<=b)
 (x:0<=1-i-v)
 (y:0<=1-e)
 (A:0<=2*k-w-4*v+3*i-b)
 (c:0<=a)
 (d:u<=z+k-r+w/\z+k-r+w<=u)
 (f:0<=D+remU)
 (h:0<=1-remU)
 (j:0<=g-16)
 (l:0<=r-g)
 (o:0<=D+u-z-a-2*g+w+r+e+1)
 (p:0 <=-1-(800*i-1452*v+400*k+800*r-400*e-775*g+400*D)):False:=by
 exact tW.Ci
  (jYH i b v k r e w g a z u n D m t xx0 yn remG remU)
  jNV
  (jI 1474957 0x9e31fae027f13f93c4f27c3bf32ba7c8d7401)
  ⟨⟨⟨q,⟨s,x⟩⟩,⟨y,⟨A,c⟩⟩⟩,⟨⟨d,⟨f,h⟩⟩,⟨⟨j,l⟩,⟨o,p⟩⟩⟩⟩
  (by decide+kernel)
set_option maxHeartbeats 125000000 in
private lemma mZA{i b v k r e w g a z u n D m t xx0 yn remG remU:ℤ}
 (V:0<=i)
 (W:0<=i-b)
 (F:0<=b)
 (q3:0<=v)
 (q4:0<=1-i-v)
 (q6:0<=1-e)
 (q7:0<=r)
 (q9:0<=2*k-w-4*v+3*i-b)
 (E:0<=a)
 (G:0<=z)
 (H:0<=m+i)
 (I:0<=t+i)
 (J:0<=xx0)
 (K:0<=yn)
 (L:0<=1-yn)
 (M:r<=t+2*xx0/\t+2*xx0<=r)
 (N:a+m<=2*t+yn/\2*t+yn<=a+m)
 (O:u<=z+k-r+w/\z+k-r+w<=u)
 (P:0<=g-16)
 (Q:k<=r-w/\r-w<=k)
 (R:u<=0/\0<=u)
 (S:0 <=-v\/0<=r-2)
 (T:0<=D+u-z-a-2*g+w+r+e+1)
 (U:0 <=-1-(800*i-1452*v+400*k+800*r-400*e-775*g+400*D))
 (c:0<=(0)-(r-e)\/0<=(r-e)-(2))
 (d:0<=(-2)-(m-w)\/0<=(m-w)-(0))
 (f:0<=(0)-(xx0)\/0<=(xx0)-(1))
 (h:0<=(-2)-(r-e)\/0<=(r-e)-(0))
 (j:0<=(-4)-(m-w)\/0<=(m-w)-(-2))
 (l:0<=(0)-(m)\/0<=(m)-(1))
 (o:0<=(0)-(t)\/0<=(t)-(1))
 (p:0<=(0)-(m-w)\/0<=(m-w)-(2))
 (q:0<=(-1)-(k)\/0<=(k)-(0))
 (s:0<=(0)-(i)\/0<=(i)-(1))
 (x:0<=(0)-(w)\/0<=(w)-(1))
 (y:0<=(0)-(2*k-w)\/0<=(2*k-w)-(1))
 (A:0<=(-1)-(k-w)\/0<=(k-w)-(0))
 (B:0<=(0)-(v)\/0<=(v)-(1))
 (C:0<=(2)-(r-e)\/0<=(r-e)-(4)):False:=by
 exact tW.Ci
  (jYH i b v k r e w g a z u n D m t xx0 yn remG remU)
  jNW
  (WD 24 (WD 25 (WD 26 (WD 27 (nN 0x3d3037) (jI 1479439 0x38f563f2181c7863c98fde3c02fe3d71e288e71e79bd8fce3f9c78197)) (WD 28 (jI 529801 0x241440602c1300797e51d8) (jI 1745678 0x163c01f8302c78e3e0f0bac7d5197a4afd785c96aef3fe3e7e17b5f5c187))) (WD 29 (WD 27 (nN 0x3d3037) (WD 21 (jI 1463690 0xc7c7800c7d063e763f3c5f63f0b1f858fc76af5) (nI 0x83082ac0a))) (WD 30 (WD 26 (WD 31 (WD 27 (nN 0x3d3037) (jI 1884944 0xc35de68cbd8570353a232f017d1979aef18cb548338cb3c5e90628cbca419abbf3197c1a7)) (WD 21 (jI 1442701 0x63d818063c31f2c7ecaf2c7c31f8c7cf0763e31f808f6ac0af) (nAg 0x81a20a9078c1e))) (nHt 0x48b1579fe2e6830f)) (WD 31 (WD 32 (jI 398345 0x71a9154744787ea603cf) (WD 33 (jI 1311503 0xb1ef1f60c063cb1f98f00ff1f6c7bc7d92658f783d8f6c79c7c1e7) (jI 1610767 0x71e34af9860063f1c79b1e74afba57c56aef17e32e295f1c784c7f78f030f))) (WD 34 (WD 21 (jI 1442828 0x4c7b818131e4c7db1fb98f563f2c7dddfb1f763e047ed582af) (nI 0x82ac0a830)) (WD 33 (nCq 0x2b02870077ff02438) (jI 1614862 0x2c79c180b1e1c7c0c7f2c7c78ff74afab1fc56aef17e32e78fb71f030f))))))) (WD 33 (WD 35 (jI 1442444 0x44afb1f812895e02395e44071fd100ef64816c402363e063) (WD 36 (jI 1704588 0x615df577c0570aef011abbc465b5df0906a32ceef5df1a2608f) (WD 37 (jI 1479819 0x31e2c780300c7a31e2c7918fced7dab863d78f018f) (WD 38 (WD 34 (jI 1611019 0x1c7878f031e10611c7838f1d6ae78cbbbbf98fe663f061f) (jI 398090 0x14808798e2ac76fe3b54227)) (jI 1442444 0x895f63f02512bc0472bc63ee3f241be8c90676b63e09b))))) (jI 1442444 0x44afb1f812895e02395e31f71f920d63e78390602363e063)))
  ⟨⟨⟨⟨⟨V,W⟩,⟨F,q3⟩⟩,⟨⟨q4,q6⟩,⟨q7,⟨q9,E⟩⟩⟩⟩,⟨⟨⟨G,H⟩,⟨I,⟨J,K⟩⟩⟩,⟨⟨L,M⟩,⟨N,⟨O,P⟩⟩⟩⟩⟩,⟨⟨⟨⟨Q,R⟩,⟨S,⟨T,U⟩⟩⟩,⟨⟨c,d⟩,⟨f,⟨h,j⟩⟩⟩⟩,⟨⟨⟨l,o⟩,⟨p,⟨q,s⟩⟩⟩,⟨⟨x,y⟩,⟨A,⟨B,C⟩⟩⟩⟩⟩⟩
  (by decide+kernel)
set_option maxHeartbeats 125000000 in
private lemma mZB{i b v k r e w g a z u n D m t xx0 yn remG remU:ℤ}
 (I:0<=i)
 (J:0<=b)
 (K:0<=v)
 (L:0<=1-i-v)
 (M:0<=1-e)
 (N:0<=2*k-w-4*v+3*i-b)
 (s:0<=a)
 (x:0<=D+remU)
 (y:0<=1-remU)
 (A:0<=g-16)
 (B:w<=2*g+a-r/\2*g+a-r<=w)
 (C:0<=2*r+i-4*v-w)
 (E:0<=4*g+4*r-2*e+5*i+2-5*w)
 (G:0 <=-v\/0<=a-1)
 (H:0 <=-1-(800*i-1452*v+400*k+800*r-400*e-775*g+400*D))
 (c:0<=(1)-(r-k)\/0<=(r-k)-(2))
 (d:0<=(0)-(e)\/0<=(e)-(1))
 (f:0<=(-1)-(2*k-w)\/0<=(2*k-w)-(0))
 (h:0<=(0)-(i)\/0<=(i)-(1))
 (j:0<=(8)-(r-e)\/0<=(r-e)-(10))
 (l:0<=(16)-(g)\/0<=(g)-(32))
 (o:0<=(0)-(r-k)\/0<=(r-k)-(1))
 (p:0<=(0)-(2*k-w)\/0<=(2*k-w)-(1))
 (q:0<=(-1)-(r-k)\/0<=(r-k)-(0)):False:=by
 exact tW.Ci
  (jYH i b v k r e w g a z u n D m t xx0 yn remG remU)
  jNX
  (WD 15 (WD 16 (jI 1180427 0x158e31e83071e71e71e58f52658ef87e3c107) (WD 17 (WD 18 (jI 262789 0xb03ddc0047) (WD 19 (jI 1880843 0x43232eabfba96927e78fcf1afeeedf39716ef7fef7700ffe780f7) (WD 20 (jI 1610633 0xb8f0c79ad5cf7730684af88cb931f8c7807f) (jI 1180427 0x171e31f31e71e71ef1ed26f6f861e3ee3c0f7)))) (WD 21 (WD 19 (jI 1749771 0x10cda0f1609c3d44627e78fcf19c3df53ef87e3a6df38117) (WD 13 (WD 22 (WD 20 (jI 1880714 0x109b41c597cf1f3c7c33e7e4e1f15f690d6e751e043) (jI 1471244 0x11a4141b13e7257ccaf99f328ca632ea32bd7f24650147)) (WD 23 (jI 1877003 0xa3c1847915095f892bf13c8a7381f9c3d1f257ee702e20781af) (jI 1614859 0x26c1898f871f0e0c3b50ec7f7a3f7687062894bb5781af))) (jI 1471755 0x10690188104f98a5032be195f2c659e32deafe57df3e7a))) (WD 13 (jI 1442828 0x134af209432bc6578caf163e32bd58fbd7f95ee63de4181af) (jI 1573900 0x19abbc82b86bbc6bbce32c6bbc520ce32debfd77b911bd7781af))))) (jI 1311244 0x6d8f81858f58f58f58f58f58f62358f7c7b1e07b))
  ⟨⟨⟨⟨I,⟨J,K⟩⟩,⟨L,⟨M,N⟩⟩⟩,⟨⟨s,⟨x,y⟩⟩,⟨A,⟨B,C⟩⟩⟩⟩,⟨⟨⟨E,⟨G,H⟩⟩,⟨c,⟨d,f⟩⟩⟩,⟨⟨h,⟨j,l⟩⟩,⟨o,⟨p,q⟩⟩⟩⟩⟩
  (by decide+kernel)
lemma lf0{j:ℕ}{i b v k r e w g a z u n D m t xx0 yn:ℤ}
 (E:Frame j 0 i b v k r e w g a z u n D)
 (H:4<=j)(B:ads i v k r e w g a)
 (I: -i<=m)(K: -i<=t)(J:t+2*xx0=r)(M:0<=xx0)
 (q:0<=yn)(s:yn<=1)(p:a+m=2*t+yn)
 (x:0<g->e=0->a=0->r<2*g->k<r->(r-k)%2=1->2<=m)
 (c:(m-w)%2=0)(pay:z+a+2*g-w-r-e-1<=D+u):
 0<=800*i-1452*v+400*k+800*r-400*e-775*g+400*D:=by
 obtain⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,d,f,ord,lo,cs⟩:=E
 have d:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ H) d
 have f:8∣z:=dvd_trans (show (2:ℤ)^3∣2^j from pow_dvd_pow _ (by omega)) f
 obtain⟨ms,mt,mz,ma⟩:=B
 norm_num at ord cs
 by_contra! h
 rcases cs with ⟨G,L,zero,C,N⟩|⟨A,P,O,y|o|l⟩
 ·refine mZy (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear*-ii;omega
  ·clear*-bn;omega
  ·clear*-iv;omega
  ·clear*-eu;omega
  ·clear*-rn;omega
  ·clear*-ki;omega
  ·clear*-so;omega
  ·clear*-an;omega
  ·clear*-ord;omega
  ·clear*-lo;omega
  ·clear*-;omega
  ·clear*-ms;omega
  ·clear*-G;omega
  ·clear*-L;omega
  ·clear*-C vn iv ii;omega
  ·clear*-C vn iv ii;omega
  ·clear*-N;omega
  ·clear*-pay;omega
  ·clear*-h;omega
  ·clear*-er d f c;omega
 ·refine mZz (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear*-ii;omega
  ·clear*-bn;omega
  ·clear*-iv;omega
  ·clear*-eu;omega
  ·clear*-so;omega
  ·clear*-an;omega
  ·clear*-ord;omega
  ·clear*-lo;omega
  ·clear*-;omega
  ·clear*-A d;omega
  ·clear*-y;omega
  ·clear*-pay;omega
  ·clear*-h;omega
 ·refine mZA (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear*-ii;omega
  ·clear*-bi;omega
  ·clear*-bn;omega
  ·clear*-vn;omega
  ·clear*-iv;omega
  ·clear*-eu;omega
  ·clear*-rn;omega
  ·clear*-so;omega
  ·clear*-an;omega
  ·clear*-zn;omega
  ·clear*-I;omega
  ·clear*-K;omega
  ·clear*-M;omega
  ·clear*-q;omega
  ·clear*-s;omega
  ·clear*-J;omega
  ·clear*-p;omega
  ·clear*-ord;omega
  ·clear*-A d;omega
  ·clear*-o;omega
  ·clear*-o;omega
  ·clear*-o iv ii;omega
  ·clear*-pay;omega
  ·clear*-h;omega
  ·clear*-er d f c;omega
  ·clear*-er d f c;omega
  ·clear*-er d f c;omega
  ·clear*-er d f c;omega
  ·clear*-er d f c;omega
  ·clear*-er d f c;omega
  ·clear*-er d f c;omega
  ·clear*-er d f c;omega
  ·clear*-er d f c;omega
  ·clear*-er d f c;omega
  ·clear*-er d f c;omega
  ·clear*-er d f c;omega
  ·clear*-er d f c;omega
  ·clear*-er d f c;omega
  ·clear*-er d f c;omega
 ·refine mZB (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear*-ii;omega
  ·clear*-bn;omega
  ·clear*-vn;omega
  ·clear*-iv;omega
  ·clear*-eu;omega
  ·clear*-so;omega
  ·clear*-an;omega
  ·clear*-lo;omega
  ·clear*-;omega
  ·clear*-A d;omega
  ·clear*-l;omega
  ·clear*-l;omega
  ·clear*-l;omega
  ·clear*-l iv ii;omega
  ·clear*-h;omega
  ·clear*-er d f c;omega
  ·clear*-er d f c;omega
  ·clear*-er d f c;omega
  ·clear*-er d f c;omega
  ·clear*-er d f c;omega
  ·clear*-er d f c;omega
  ·clear*-er d f c;omega
  ·clear*-er d f c;omega
  ·clear*-er d f c;omega
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsHPayNo73
section ProofsZ5PayYes73
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 1500000 in
lemma iPT{i b v k r e w g a z u n D m t xx0 yn H f:ℤ}
 (ft:Frame 5 0 i b v k r e w g a z u n D)
 (wB:ads i v k r e w g a)
 (ml: -i<=m)(tl: -i<=t)(rt:t+2*xx0=r)(xx:0<=xx0)
 (U:0<=yn)(x:yn<=1)(K:a+m=2*t+yn)
 (ww:0<g->e=0->a=0->r<2*g->k<r->(r-k)%2=1->2<=m)
 (wu:(m-w)%2=0)
 (pay:u55 i r e w g a z u D H xx0 yn)
 (tw:(e+u)%4<=1)(yl:(if 8<=(e+u)%16 then (-8:ℤ) else if 4<=(e+u)%16 then -4 else 0)<=f)
 (wF:u=0->n%2=1->D=n-1)(ws:u=0->n-n%2<=D)
 (ny:u=0->0<n->0<g->(D+2*e)%16=0/\max (n+e-(n+e)%16) (n+e+2-(n+e+2)%16-4)<=f)
 (c:-4<=f):
 0<=28*i-54*v+14*k+32*r-16*e-28*g+14*D-m+14*f:=by
 obtain⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain⟨ms,_,mz,_⟩:=wB
 norm_num at gd zd ord cs
 unfold u55 at pay
 obtain⟨_,_,_,_,_,qlo,qodd,qrel⟩:=pay
 dsimp only at qrel
 have l:-1<=D:=by clear*-lo;omega
 have p:m<=2*r+1:=by clear*-an rt K xx x;omega
 have s:a+4*xx0-yn=2*r-m:=by clear*-rt K;omega
 have A:
    (D+u=z+2*g+r-w-e-m/\D+u<=H+g) \/
    (H+g=D+u/\D+u<=z+2*g+r-w-e-m) \/
    (H+g=z+2*g+r-w-e-m/\z+2*g+r-w-e-m<=D+u):=by
  rwa[show z+a+2*g-w-r+4*xx0-e-yn=z+2*g+r-w-e-m by linarith only[s]] at qrel
 have wq:(e+u)%16<4->0<=f:=by
  intro h
  have wD: ¬8<=(e+u)%16:=by clear*-h;omega
  simpa only[ite_eq_right wD,ite_eq_right (not_le_of_gt h)] using yl
 by_contra! d
 rcases cs with ⟨g0,wi,_,z3,_⟩|⟨ge,zz,ve,wy|wt|wr⟩
 ·have wk:0<=k+w:=by clear*-ms g0 so iv rn vn bn an;omega
  let B:=e+k-r+w
  have T:B%4<=1:=by
   clear*-tw zd ord B
   unfold B at *
   omega
  have M:B%16<4->0<=f:=by
   intro h
   apply wq
   clear*-h zd ord B
   unfold B at *
   omega
  have P:-((B-e)%2)<=D:=by
   clear*-lo zd ord B
   unfold B at *
   omega
  by_cases Q:v=0
  ·have r2:r<=2:=by clear*-Q g0 ii ki en eu l p c d;omega
   have k5:k<=5:=by clear*-Q g0 ii rn en eu er l p c d;omega
   have y:-2<=B/\B<=7:=by
    clear*-Q iv en eu wi wk r2 k5 B
    unfold B
    omega
   have wn:B=0\/B=1\/B=4\/B=5:=by clear*-T y;omega
   have rf:r=0\/r=1\/r=2:=by clear*-rn r2;omega
   have wE:r≠1\/w≠1:=by
    by_cases hr:r=1
    ·exact Or.inr (mz g0 hr)
    ·exact Or.inl hr
   have we:B<=1->0<=f:=by
    intro h
    exact M (by clear*-h y T;omega)
   clear*-B g0 Q ii iv er en eu ki wi wu p d P l c we wE rf wn
   have ed:e=r%2:=by clear*-er en eu;omega
   rcases rf with rr|rr|rr<;>rcases wn with bb|bb|bb|bb<;>
     rw[rr] at ed<;>norm_num at ed<;>
     rw[bb,ed] at P<;>norm_num at P
   all_goals
    try have f0:=we (by clear*-bb;omega)
    omega
  have h1:v=1:=by clear*-Q vn ii iv;omega
  obtain⟨rv,wv,_⟩:=z3 h1
  have i0:i=0:=by clear*-ii iv h1;omega
  have k2:2<=k:=by clear*-h1 i0 wk so bn;omega
  have rb:r<=3:=by clear*-g0 h1 i0 rv k2 eu l p c d;omega
  have kb:k<=4:=by clear*-g0 h1 i0 rv rb er en eu l p c d;omega
  have y:-2<=B/\B<=2:=by
   clear*-rv rb er en eu wk wv kb B
   unfold B
   omega
  have f0:=M (by clear*-y T;omega)
  clear*-g0 h1 i0 rv rb k2 en eu l p d f0
  omega
 ·obtain⟨rg,wb,_,_,_⟩:=wy
  have wa:32<=g:=by clear*-gd ge;omega
  rcases wb with gw|gr
  ·clear*-ii bn vn iv eu so l p c d rg gw wa
   omega
  ·clear*-ii vn iv eu ki l p c d gr wa
   omega
 ·obtain⟨kr,lg,vr,uz,np,opts⟩:=wt
  have o:32<=g:=by clear*-ge gd;omega
  obtain⟨nc,nf⟩:=ny uz np (by clear*-ge;omega)
  have fl:=le_trans (le_max_left _ _) nf
  have fr:=le_trans (le_max_right _ _) nf
  have G:n+e-13<=f:=by clear*-fl fr;omega
  have dn:n<=D+1:=by have h:=ws uz;clear*-h;omega
  have L:3*k>=r+4*v-3*i+b:=by clear*-kr so;omega
  have me:m<=2*r+1-a:=by clear*-s xx x;omega
  have F:28*i-54*v+14*k+30*r-16*e-28*g+14*D+14*f+a-1<0:=by
   clear*-me d;omega
  have rg:r<=11/\2*g-r-i<=2*n:=by
   rcases opts with na|na
   ·have wC:a+2*g+k-2*r<=n:=by clear*-na kr;omega
    exfalso
    by_cases hr:r<=g
    ·linarith only[ii,iv,vn,eu,en,an,bn,o,F,L,G,dn,wC,hr]
    ·linarith only[ii,iv,vn,eu,en,an,bn,o,F,L,G,dn,np,hr]
   refine⟨?_,by clear*-na;omega⟩
   by_contra! hr
   linarith only[ii,iv,vn,eu,en,an,bn,F,L,G,dn,na,
     show 12<=r by omega]
  have gg:g<=D+2*e:=by clear*-gd nc dn rg ii iv vn en;omega
  have gf:g-16<=f:=by clear*-gd fl rg ii iv vn en;omega
  have f0:g<=n+e->g<=f:=by
   intro h
   clear*-h gd fl
   omega
  have f4:g-2<=n+e->g-4<=f:=by
   intro h
   clear*-h gd fr
   omega
  have ev:v<=e:=by
   by_cases Q:v=1
   ·have he:=ve Q
    clear*-Q he;omega
   clear*-Q ii iv vn en
   omega
  by_cases first:r<=1
  ·have fp:=f0 (by clear*-first rg ii iv vn er en eu rn;omega)
   have vv:v=0:=by
    by_contra! Q
    have h1:v=1:=by clear*-Q ii iv vn;omega
    have wA:=vr h1
    clear*-wA first
    omega
   by_cases hh:D>=g
   ·clear*-first fp hh L kr ii bn vv iv rn en eu er p wu d
    omega
   have O:D=g-2*e:=by clear*-hh gg nc gd en eu;omega
   have E:r=0\/r=1:=by clear*-first rn;omega
   rcases E with E|E
   ·clear*-E O hh en eu er
    omega
   have C:D+u<z+2*g+r-w-e-m:=by clear*-E O o zz uz kr L ii iv vn en eu bn p;omega
   have wx:1<=xx0:=by
    clear*-A C qlo gg O uz E er eu en
    omega
   have I:m<=-1:=by clear*-wx E s an x;omega
   clear*-E I O fp L ii bn vn iv vr rn en eu ev er d
   omega
  by_cases wj:r<=5
  ·have fp:=f4 (by clear*-wj rg ii iv vn er en eu;omega)
   by_cases wh:r=3/\v=1
   ·have wz:=f0 (by clear*-wh rg ii iv vn ev eu;omega)
    clear*-wh wz gg L ii bn vn iv ev en eu an F
    omega
   clear*-wj first wh fp gg L ii bn iv vn ev en eu er an F
   omega
  by_cases wd:r=6
  ·have e0:e=0:=by clear*-wd er en eu;omega
   have ne:g-2<=n:=by
    by_contra! h
    have nn:n=g-3:=by clear*-h wd rg ii iv vn;omega
    have dv:=wF uz (by clear*-nn gd;omega)
    clear*-dv nn gg e0
    omega
   have f6:=f4 (by clear*-ne e0;omega)
   clear*-wd e0 f6 gg L ii bn vn ev an F
   omega
  by_cases j:r=7
  ·by_cases i0:i=0
   ·have f7:=f4 (by clear*-i0 j rg er en eu;omega)
    clear*-j i0 f7 gg L ii bn vn iv ev en eu an F
    omega
   have N:i=1/\v=0/\e=1:=by clear*-i0 j ii iv vn er en eu;omega
   by_cases O:D=g-2
   ·have C:D+u<z+2*g+r-w-e-m:=by clear*-j O N o zz uz kr L bn p;omega
    have qx:1<=xx0:=by clear*-A C qlo O uz;omega
    have I:m<=11:=by clear*-qx j s an x;omega
    clear*-j O I N gf L bn d
    omega
   have V:g+14<=D:=by clear*-O gg nc gd N;omega
   clear*-j gf V N L bn an F
   omega
  clear*-j wd wj gf gg L ii bn vn iv ev en eu er an F
  omega
 ·obtain⟨wm,wv,wp,va⟩:=wr
  have wa:32<=g:=by clear*-ge gd;omega
  by_cases wf:64<=g
  ·by_cases R:96<=g
   ·clear*-R wm wv wp so an bn ii vn iv eu l p c d
    omega
   have wc:g=64:=by clear*-wf R gd;omega
   have wH:43<=r:=by clear*-wc wm wv an ii iv vn;omega
   by_cases wl:r=43
   ·have v0:v=0:=by clear*-wl wc wm wv an ii iv vn;omega
    clear*-wl wc wm wv so an bn ii iv v0 eu l p c d
    omega
   have wG:44<=r:=by clear*-wH wl;omega
   linarith only[wc,wm,wv,so,an,bn,ii,vn,iv,eu,l,p,c,d,wG]
  have o:g=32:=by clear*-wa wf gd;omega
  have rb:r<=24:=by clear*-o wm wv so an bn ii vn iv eu l p c d;omega
  have rl:21<=r:=by clear*-wm wv o an ii iv vn;omega
  have wI:35<=u:=by
   clear*-o wm ord zz rb so bn ii vn iv an
   omega
  have S:D+u<=z+2*g+r-w-e-m->8<=xx0:=by
   intro h
   have O:D+u<=4*xx0-yn-e:=by clear*-h wm s zz;omega
   clear*-O wI l U en
   omega
  have xc:8<=xx0:=by
   rcases A with ⟨wg,_⟩|⟨_,hb⟩|⟨wg,_⟩
   ·exact S wg.le
   ·exact S hb
   have hh:H=4*xx0-yn-e-32:=by clear*-wg o wm s zz;omega
   have x7:7<=xx0:=by clear*-hh qlo U en;omega
   by_contra! h
   have J:xx0=7:=by clear*-x7 h;omega
   have q:=qodd (by rw[J];decide) (by rw[J,o];decide) (by rw[J];decide)
   clear*-q hh x7 h x eu
   omega
  have mm:m<=2*r-31:=by clear*-s xc an x;omega
  by_cases W:r=21
  ·have z1:i=1/\v=0/\e=1/\a=0/\w=43:=by clear*-W o wm wv ii iv vn en eu er an;omega
   have kl:21<=k:=by clear*-z1 o zz W ord so bn tw;omega
   clear*-W o z1 kl mm l c d
   omega
  by_cases wo:r=22
  ·clear*-wo o wm wv ii iv vn en eu er ve an so bn mm l c d
   omega
  clear*-W wo rl rb o wm wv ii iv vn en eu er an so bn mm l c d
  omega
set_option maxRecDepth 6600 in
set_option maxHeartbeats 4000000 in
lemma iIZ{i b v k r e w g a z u n D m t xx0 yn H c:ℤ}
 (I:Frame 5 0 i b v k r e w g a z u n D)
 (wd:ads i v k r e w g a)
 (ml: -i<=m)(tl: -i<=t)(rt:t+2*xx0=r)(xx:0<=xx0)
 (s:0<=yn)(j:yn<=1)(l:a+m=2*t+yn)
 (Q:0<g->e=0->a=0->r<2*g->k<r->(r-k)%2=1->2<=m)
 (O:(m-w)%2=0)
 (pay:u55 i r e w g a z u D H xx0 yn)
 (tw:(e+u)%4<=1)(yl:(if 8<=(e+u)%16 then (-8:ℤ) else if 4<=(e+u)%16 then -4 else 0)<=c)
 (wk:u=0->n%2=1->D=n-1)(M:u=0->n-n%2<=D)
 (ny:u=0->0<n->0<g->(D+2*e)%16=0/\max (n+e-(n+e)%16) (n+e+2-(n+e+2)%16-4)<=c)(d:(e+u)%8<=1):
 0<=14*i-33*v+7*k+24*r-11*e-4*w-13*g+7*D-3*m+6*c:=by
 obtain⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=I
 obtain⟨ms,mt,mz,ma⟩:=wd
 norm_num at gd zd ord cs
 unfold u55 at pay
 obtain⟨_,_,_,_,qh,qlo,qodd,qrel⟩:=pay
 dsimp only at qrel
 have fy:-8<=c:=by clear*-yl;split_ifs at yl<;>omega
 have B:-1<=D:=by clear*-lo;omega
 have U:m<=2*r+1-a:=by clear*-l rt j xx;omega
 have o:g=0\/32<=g:=by clear*-gd cs;rcases cs with h|h<;>omega
 by_contra! f
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨S,zz,V,wa|N|K⟩
 ·have mx:=mz g0
  have L:(e+k-r+w<=-7\/8<=e+k-r+w)\/(0<=e+k-r+w/\e+k-r+w<=1/\0<=c):=by
   clear*-d yl zd ord
   split_ifs at yl<;>omega
  have wf:0<=k+w:=by clear*-ms g0 so iv rn vn bn an;omega
  have C:v=0\/(v=1/\2<=r/\w<=0):=by
   clear*-ii iv vn z3
   by_cases h:v=1
   ·exact .inr ⟨h,(z3 h).1,(z3 h).2.1⟩
   left;omega
  have d0:k+w=0->r=0->0<=D:=by clear*-lo ord zd;omega
  clear*-d0 ii vn iv en eu er rn so bn an O g0 wi C mx U B fy L wf f
  have ep:e<=r/\(2<=r->e<=r-2):=by omega
  have W:w<=i->11*w+3*m<=6*r+14*i:=by
   intro A
   by_cases h:w=0
   ·have ht:m<=2*r:=by omega
    omega
   omega
  rcases L with (neg|EV)|⟨d00,d1,yp⟩
  ·omega
  ·by_cases hr:r=0
   ·have h:=W (by omega)
    omega
   by_cases ho:r=1
   ·by_cases hi:w<=i
    ·omega
    have we:w=2:=by have h:w≠1:=mx ho;omega
    have wj:m<=2:=by omega
    omega
   rcases C with v0|vv<;>omega
  ·rcases C with v0|vv
   ·by_cases hr:2<=r
    ·omega
    by_cases wc:r=1
    ·have h:w≠1:=mx wc
     have A:=W (by omega)
     omega
    have wb:r=0:=by omega
    have A:=W (by omega)
    have dx:k+w=0->0<=D:=fun q=>d0 q wb
    by_cases h0:k+w=0
    ·have:=dx h0;omega
    omega
   ·omega
 ·obtain⟨gr,_,_,_,wr⟩:=wa
  clear*-S o gr wr ii bn iv so eu an U B fy f
  omega
 ·obtain⟨kw,gd0,vr,uu,np,alt⟩:=N
  obtain⟨dy,hfy⟩:=ny uu np (by clear*-S;omega)
  have dn:=M uu
  have fl:=le_trans (le_max_left _ _) hfy
  have fr:=le_trans (le_max_right _ _) hfy
  have ag:32<=g:=by clear*-o S;omega
  have cp:n+e-13<=c:=by clear*-fl fr;omega
  have sn:n<=D+1:=by clear*-dn;omega
  have bw:3*w<=2*r+3*i-4*v:=by clear*-kw so bn;omega
  have sh:14*i-33*v+25*r-11*w-11*e-13*g+7*D-3+6*c<0:=by clear*-kw an U f;omega
  have P:r<=11/\2*g-r-i<=2*n:=by
   clear*-ii iv vn eu en rn ag cp sn bw sh alt an np
   rcases alt with ha|hb<;>omega
  have x:g<=D+2*e:=by clear*-gd dy sn P ii iv vn en;omega
  have gf:g-16<=c:=by clear*-gd fl P ii iv vn en;omega
  have gm:r=7->v=1->g-4<=c:=by clear*-gd fr P ii iv vn en er;omega
  have fs:2<=r->r<=5->g-4<=c:=by clear*-gd fr P ii iv vn en er;omega
  have I:r<=1\/r=3/\v=1->g<=c:=by clear*-gd fl P ii iv vn en er;omega
  have ev:v=0\/(2<=r/\e=1):=by
   clear*-vr V ii iv vn
   by_cases h:v=1
   ·exact .inr ⟨vr h,V h⟩
   left;omega
  clear*-ii vn iv en eu rn er O an kw U bw sh x gf gm fs I ev f
  by_cases hr:r<=1
  ·have W:11*w+3*m<=6*r+14*i:=by
    have wi:w<=i:=by omega
    by_cases h:w=0
    ·have ht:m<=2*r:=by omega
     omega
    omega
   have A:=I (.inl hr)
   omega
  by_cases h5:r<=5
  ·have A:=fs (by omega) h5
   by_cases h3:r=3/\v=1
   ·have wh:=I (.inr h3)
    omega
   omega
  by_cases h7:r=7/\v=1
  ·have A:=gm h7.1 h7.2
   omega
  omega
 ·obtain⟨hw,wr,w5,av⟩:=K
  have J:32<=g:=by clear*-o S;omega
  have y:2*g+a-i+4*v<=3*r:=by clear*-wr hw;omega
  have cw:6*g+5*a+2*e-5*i-2<=9*r:=by clear*-w5 hw;omega
  have G:6*g+3*a-5*r+4*v-3*i<=2*u:=by clear*-hw so bn ord zz;omega
  have E:14*i-33*v+7*(D+u)+36*r-11*e-35*g-8*a+12*xx0-3*yn-48<0:=by
   clear*-f ord zz hw rt l fy
   omega
  have qt:4*xx0-e-yn<D+u:=by
   linarith only[ii,iv,vn,eu,en,an,J,y,G,E,B,s,j]
  have q:H+g=4*xx0-e-yn:=by clear*-qrel hw zz qt;omega
  have ye:yn=e:=by clear*-q qh gd s j eu en;omega
  have F:g+2*e-1<=5*xx0:=by clear*-qlo q ye;omega
  have x8:g=32->8<=xx0:=by
   clear*-q qodd F ye eu en
   intro h
   by_contra! wg
   have A:=qodd (by omega) (by omega) (by omega)
   omega
  have T:7*i-38*v+37*r-28*g+5*a+24*xx0-28*e-110<0:=by clear*-G E B ye;omega
  have la: -16*i+34*v-10*g+52*a+72*xx0-84*e-330<0:=by clear*-y T;omega
  have o:g=32\/g=64:=by
   clear*-ii vn iv an en eu gd J la F
   by_cases h:g<=96
   ·by_cases A:e=1<;>omega
   omega
  have vl:v<=e:=by
   clear*-ii iv vn en V
   by_cases hv:v=1
   ·have:=V hv;omega
   omega
  rw[ye] at E
  clear*-ii vn iv en eu er an y cw G E B F x8 T o vl d
  rcases o with x|x
  ·have lw:e+u<=41\/48<=e+u:=by clear*-d;omega
   have R:=x8 x
   have p:r=21\/r=22\/r=23\/r=24:=by clear*-x ii vn iv an y T R eu;omega
   clear*-x p ii iv vn en eu er an y cw G E B R vl lw
   rcases p with p|p|p|p<;>omega
  ·have lw:e+u<=81\/88<=e+u:=by clear*-d;omega
   have R:13<=xx0:=by clear*-x en F;omega
   have p:r=43\/r=44:=by clear*-x ii vn iv an y T R eu;omega
   clear*-x p ii iv vn en eu er an y cw G E B R vl lw
   rcases p with p|p<;>omega
set_option maxHeartbeats 5000000 in
lemma iI0{i b v k r e w g a z u n D m t xx0 yn H c:ℤ}
 (ft:Frame 5 0 i b v k r e w g a z u n D)
 (wd:ads i v k r e w g a)
 (ml: -i<=m)(tl: -i<=t)(rt:t+2*xx0=r)(xx:0<=xx0)
 (y:0<=yn)(j:yn<=1)(d:a+m=2*t+yn)
 (s:0<g->e=0->a=0->r<2*g->k<r->(r-k)%2=1->2<=m)
 (wf:(m-w)%2=0)
 (pay:u55 i r e w g a z u D H xx0 yn)
 (tw:(e+u)%4<=1)(Q:(if 8<=(e+u)%16 then (-8:ℤ) else if 4<=(e+u)%16 then -4 else 0)<=c)
 (we:u=0->n%2=1->D=n-1)(B:u=0->n-n%2<=D)
 (ny:u=0->0<n->0<g->(D+2*e)%16=0/\max (n+e-(n+e)%16) (n+e+2-(n+e+2)%16-4)<=c)(f:(e+u)%8<=1):
 0<=14*i-34*v+7*k+24*r-11*e-4*w-13*g+7*D-3*m+6*c:=by
 have P:=iIZ ft wd ml tl rt xx y j d s wf pay tw Q we B ny f
 obtain⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 norm_num at gd zd ord cs
 by_cases x:v=1
 swap
 ·clear*-ii iv x P;omega
 have L:i=0:=by clear*-x ii iv;omega
 have W:4<=2*k-w:=by clear*-so x L bn;omega
 have E:-1<=D:=by clear*-lo;omega
 have S:-8<=c:=by clear*-Q;split_ifs at Q<;>omega
 have M:m<=2*r+1-a:=by clear*-d rt j xx;omega
 by_contra! wa
 have G:7*k+24*r-11*e-4*w-13*g+7*D-3*m+6*c=33:=by
  clear*-L x P wa;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨T,zz,ve,wb|N|J⟩
 ·have wc:(e+k-r+w<=-7\/8<=e+k-r+w)\/(0<=e+k-r+w/\e+k-r+w<=1/\0<=c):=by
   clear*-f Q zd ord
   split_ifs at Q<;>omega
  obtain⟨K,hw,_⟩:=z3 x
  have wg:0<=k+w:=by
   by_cases O:w<0
   ·have p:=zero O
    clear*-p;omega
   ·clear*-O W;omega
  have ep:e<=r-2:=by clear*-eu en er K;omega
  rcases wc with (h|h)|⟨h,_,bbT⟩
  ·linarith only[G,E,M,an,S,g0,hw,eu,en,wg,h]
  ·linarith only[G,E,M,an,S,g0,hw,K,ep,h]
  ·linarith only[G,E,M,an,bbT,g0,hw,K,ep,h]
 ·obtain⟨gr,_,_,_,wr⟩:=wb
  have o:32<=g:=by clear*-gd T;omega
  have l:=ve x
  clear*-o gr wr L W an M S E G l
  omega
 ·obtain⟨kw,gd0,vr,F,np,alt⟩:=N
  have l:=ve x
  have K:=vr x
  obtain⟨dy,hfy⟩:=ny F np (by clear*-T;omega)
  have dn:=B F
  have fl:=le_trans (le_max_left _ _) hfy
  have fr:=le_trans (le_max_right _ _) hfy
  have cp:n-12<=c:=by clear*-fl fr l;omega
  have sn:n<=D+1:=by clear*-dn;omega
  have R:3*w<=2*r-4:=by clear*-W kw;omega
  have V:25*r-11*w-13*g+7*D+6*c<=47:=by clear*-kw an M l G;omega
  have h1:25*r-11*w-13*g+13*n<=126:=by clear*-cp sn V;omega
  have o:32<=g:=by clear*-gd T;omega
  have U:r<=9/\2*g-r<=2*n:=by
   clear*-o R h1 alt L an np
   rcases alt with ha|hb<;>omega
  have A:g<=D+2:=by clear*-gd dy l sn U;omega
  have ro:r%2=1:=by clear*-l er;omega
  by_cases h3:r<=3
  ·have I:g<=c:=by clear*-gd fl l U h3;omega
   clear*-A R K ro V I;omega
  by_cases h7:r<=7
  ·have I:g-4<=c:=by clear*-gd fr l U h7;omega
   clear*-A R ro h3 V I;omega
  have I:g-16<=c:=by clear*-U cp;omega
  have r9:9<=r:=by clear*-ro h7;omega
  linarith only[A,R,r9,V,I]
 ·obtain⟨hw,wr,w5,av⟩:=J
  have l:=ve x
  have C:=av x
  have o:32<=g:=by clear*-gd T;omega
  have cr:2*g+5<=3*r:=by clear*-wr hw L x C;omega
  have cu:6*g+7-5*r<=2*u:=by clear*-hw C W ord zz;omega
  have lh:7*(D+u)+36*r-35*g+12*xx0-3*yn<=100:=by
   clear*-G ord zz hw rt d S l C;omega
  have qt:4*xx0-1-yn<D+u:=by linarith only[o,cr,cu,lh,E]
  unfold u55 at pay
  obtain⟨_,_,_,_,qh,qlo,qodd,qrel⟩:=pay
  dsimp only at qrel
  have q:H+g=4*xx0-1-yn:=by clear*-qrel hw zz qt l;omega
  have xl:g<=5*xx0:=by clear*-qlo q y;omega
  have ls:37*r-28*g+24*xx0<=171:=by clear*-cu lh E j;omega
  have A:g=32\/g=64:=by clear*-o gd cr ls xl;omega
  have rr:g=32/\r=23:=by
   clear*-A cr ls xl er l
   rcases A with A|A<;>omega
  have F:47<=u:=by clear*-rr cu f l;omega
  clear*-rr F E lh xl j;omega
