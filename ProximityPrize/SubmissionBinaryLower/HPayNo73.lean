import ProximityPrize.SubmissionBinaryLower.TableDigits75
import ProximityPrize.SubmissionBinaryLower.IntSum73
import ProximityPrize.SubmissionBinaryLower.F3Parity73
import ProximityPrize.SubmissionBinaryLower.F3Contact73
import ProximityPrize.SubmissionBinaryLower.TMiddle69
set_option Elab.async false
set_option linter.all false
open ProximityPrize.SubmissionBinaryLower (n75)
section ProofsHPayNo73
set_option maxHeartbeats 18500000
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
open ProximityPrize.SubmissionBinaryLower.ugQ
private abbrev WD:=Proof.step
private abbrev WS:=Proof.sum
private abbrev JA:=nN 0x3e704d
private abbrev JB:=nIs 0x469ac092
private abbrev JC:=nHt 0x2c8e79e37ce0ce048f
private abbrev JD:=nBm 0x4641c3cf3bf018715b2
private abbrev JE:=nCQ 0x1e00727f10a7
private abbrev JF:=nK 0x1c28c306131094c26
private abbrev JG:=nP 0x3851c36c31212b870c26
set_option maxRecDepth 22000
set_option maxHeartbeats 125000000 in
private theorem a7 {i b v k r e w g a z u n D m t xx0 yn remG remU:ℤ}
 (q0:0<=i)
 (q2:0<=b)
 (q4:0<=1-i-v)
 (q6:0<=1-e)
 (q7:0<=r)
 (q8:0<=k+i)
 (q9:0<=2*k-w-4*v+3*i-b)
 (q10:0<=a)
 (q19:u<=z+k-r+w/\z+k-r+w<=u)
 (q20:0<=D+remU)
 (q22:0<=1-remU)
 (q23:0<=k-a-2*g+2*w\/0<=2*k-r+2*w)
 (q25:g<=0/\0<=g)
 (q26:0<=r+i-w)
 (q28:0<= -v\/0<=r-2)
 (q30:0<= -v\/0<=w\/0<=k+w-1)
 (q31:0<=D+k-r+w\/0<=D-k+r-w)
 (q32:0<=D+u-z-a-2*g+w+r+e+1)
 (q33:0<= -1-(800*i-1452*v+400*k+800*r-400*e-775*g+400*D))
 (am:0<=(-2)-(r-e)\/0<=(r-e)-(0)):False:=by
 exact ugQ.sumFalse
  (jYH i b v k r e w g a z u n D m t xx0 yn remG remU)
  jNU
  (WD 19 (nN 0x3df027) (WD 14 (WD 16 (jI 1479816 0x98f0306be3c78f1ecfc78b1e1b57e) (WD 11 (jI 1479817 0x2dd88c70a57a31c7b3f1e2c786d5c98eb) (jI 1479817 0x2b06b63c0c71e3c7b3f1e2c786d5c98eb))) (WD 15 (jI 1311373 0x27804e6653f13f04f04f09f9df49f13f3e1e5663e03b) (WD 15 (jI 1311371 0x5f0658f18f8c798f28b0c73533e198e63e03b) (jI 1610379 0x400bc8a54af895fb1e92be561cc78f739f0f1e257e03b)))))
  ⟨⟨⟨⟨q0,q2⟩,⟨q4,⟨q6,q7⟩⟩⟩,⟨⟨q8,q9⟩,⟨q10,⟨q19,q20⟩⟩⟩⟩,⟨⟨⟨q22,q23⟩,⟨q25,⟨q26,q28⟩⟩⟩,⟨⟨q30,q31⟩,⟨q32,⟨q33,am⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 125000000 in
private theorem a8 {i b v k r e w g a z u n D m t xx0 yn remG remU:ℤ}
 (q0:0<=i)
 (q2:0<=b)
 (q4:0<=1-i-v)
 (q6:0<=1-e)
 (q9:0<=2*k-w-4*v+3*i-b)
 (q10:0<=a)
 (q19:u<=z+k-r+w/\z+k-r+w<=u)
 (q20:0<=D+remU)
 (q22:0<=1-remU)
 (q25:0<=g-16)
 (q28:0<=r-g)
 (q34:0<=D+u-z-a-2*g+w+r+e+1)
 (q35:0<= -1-(800*i-1452*v+400*k+800*r-400*e-775*g+400*D)):False:=by
 exact ugQ.sumFalse
  (jYH i b v k r e w g a z u n D m t xx0 yn remG remU)
  jNV
  (jI 1474957 0x9e31fae027f13f93c4f27c3bf32ba7c8d7401)
  ⟨⟨⟨q0,⟨q2,q4⟩⟩,⟨q6,⟨q9,q10⟩⟩⟩,⟨⟨q19,⟨q20,q22⟩⟩,⟨⟨q25,q28⟩,⟨q34,q35⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 125000000 in
private theorem a9 {i b v k r e w g a z u n D m t xx0 yn remG remU:ℤ}
 (q0:0<=i)
 (q1:0<=i-b)
 (q2:0<=b)
 (q3:0<=v)
 (q4:0<=1-i-v)
 (q6:0<=1-e)
 (q7:0<=r)
 (q9:0<=2*k-w-4*v+3*i-b)
 (q10:0<=a)
 (q11:0<=z)
 (q12:0<=m+i)
 (q13:0<=t+i)
 (q14:0<=xx0)
 (q15:0<=yn)
 (q16:0<=1-yn)
 (q17:r<=t+2*xx0/\t+2*xx0<=r)
 (q18:a+m<=2*t+yn/\2*t+yn<=a+m)
 (q19:u<=z+k-r+w/\z+k-r+w<=u)
 (q25:0<=g-16)
 (q28:k<=r-w/\r-w<=k)
 (q32:u<=0/\0<=u)
 (q33:0<= -v\/0<=r-2)
 (q34:0<=D+u-z-a-2*g+w+r+e+1)
 (q35:0<= -1-(800*i-1452*v+400*k+800*r-400*e-775*g+400*D))
 (aH:0<=(0)-(r-e)\/0<=(r-e)-(2))
 (aD:0<=(-2)-(m-w)\/0<=(m-w)-(0))
 (aF:0<=(0)-(xx0)\/0<=(xx0)-(1))
 (ao:0<=(-2)-(r-e)\/0<=(r-e)-(0))
 (aq:0<=(-4)-(m-w)\/0<=(m-w)-(-2))
 (am:0<=(0)-(m)\/0<=(m)-(1))
 (aA:0<=(0)-(t)\/0<=(t)-(1))
 (aB:0<=(0)-(m-w)\/0<=(m-w)-(2))
 (aG:0<=(-1)-(k)\/0<=(k)-(0))
 (aC:0<=(0)-(i)\/0<=(i)-(1))
 (ap:0<=(0)-(w)\/0<=(w)-(1))
 (av:0<=(0)-(2*k-w)\/0<=(2*k-w)-(1))
 (aw:0<=(-1)-(k-w)\/0<=(k-w)-(0))
 (aI:0<=(0)-(v)\/0<=(v)-(1))
 (aJ:0<=(2)-(r-e)\/0<=(r-e)-(4)):False:=by
 exact ugQ.sumFalse
  (jYH i b v k r e w g a z u n D m t xx0 yn remG remU)
  jNW
  (WD 24 (WD 25 (WD 26 (WD 27 (nN 0x3d3037) (jI 1479439 0x38f563f2181c7863c98fde3c02fe3d71e288e71e79bd8fce3f9c78197)) (WD 28 (jI 529801 0x241440602c1300797e51d8) (jI 1745678 0x163c01f8302c78e3e0f0bac7d5197a4afd785c96aef3fe3e7e17b5f5c187))) (WD 29 (WD 27 (nN 0x3d3037) (WD 21 (jI 1463690 0xc7c7800c7d063e763f3c5f63f0b1f858fc76af5) (nI 0x83082ac0a))) (WD 30 (WD 26 (WD 31 (WD 27 (nN 0x3d3037) (jI 1884944 (n75 ["JR6i{N#2Y?xb9Pd","MHb{;q6BP^nLV?T","m4R8%A?X=Ot|ZpD"]))) (WD 21 (jI 1442701 0x63d818063c31f2c7ecaf2c7c31f8c7cf0763e31f808f6ac0af) (nAg 0x81a20a9078c1e))) (nHt 0x48b1579fe2e6830f)) (WD 31 (WD 32 (jI 398345 0x71a9154744787ea603cf) (WD 33 (jI 1311503 0xb1ef1f60c063cb1f98f00ff1f6c7bc7d92658f783d8f6c79c7c1e7) (jI 1610767 0x71e34af9860063f1c79b1e74afba57c56aef17e32e295f1c784c7f78f030f))) (WD 34 (WD 21 (jI 1442828 0x4c7b818131e4c7db1fb98f563f2c7dddfb1f763e047ed582af) (nI 0x82ac0a830)) (WD 33 (nCq 0x2b02870077ff02438) (jI 1614862 0x2c79c180b1e1c7c0c7f2c7c78ff74afab1fc56aef17e32e78fb71f030f))))))) (WD 33 (WD 35 (jI 1442444 0x44afb1f812895e02395e44071fd100ef64816c402363e063) (WD 36 (jI 1704588 0x615df577c0570aef011abbc465b5df0906a32ceef5df1a2608f) (WD 37 (jI 1479819 0x31e2c780300c7a31e2c7918fced7dab863d78f018f) (WD 38 (WD 34 (jI 1611019 0x1c7878f031e10611c7838f1d6ae78cbbbbf98fe663f061f) (jI 398090 0x14808798e2ac76fe3b54227)) (jI 1442444 0x895f63f02512bc0472bc63ee3f241be8c90676b63e09b))))) (jI 1442444 0x44afb1f812895e02395e31f71f920d63e78390602363e063)))
  ⟨⟨⟨⟨⟨q0,q1⟩,⟨q2,q3⟩⟩,⟨⟨q4,q6⟩,⟨q7,⟨q9,q10⟩⟩⟩⟩,⟨⟨⟨q11,q12⟩,⟨q13,⟨q14,q15⟩⟩⟩,⟨⟨q16,q17⟩,⟨q18,⟨q19,q25⟩⟩⟩⟩⟩,⟨⟨⟨⟨q28,q32⟩,⟨q33,⟨q34,q35⟩⟩⟩,⟨⟨aH,aD⟩,⟨aF,⟨ao,aq⟩⟩⟩⟩,⟨⟨⟨am,aA⟩,⟨aB,⟨aG,aC⟩⟩⟩,⟨⟨ap,av⟩,⟨aw,⟨aI,aJ⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 125000000 in
private theorem ab {i b v k r e w g a z u n D m t xx0 yn remG remU:ℤ}
 (q0:0<=i)
 (q2:0<=b)
 (q3:0<=v)
 (q4:0<=1-i-v)
 (q6:0<=1-e)
 (q9:0<=2*k-w-4*v+3*i-b)
 (q10:0<=a)
 (q20:0<=D+remU)
 (q22:0<=1-remU)
 (q25:0<=g-16)
 (q28:w<=2*g+a-r/\2*g+a-r<=w)
 (q29:0<=2*r+i-4*v-w)
 (q30:0<=4*g+4*r-2*e+5*i+2-5*w)
 (q31:0<= -v\/0<=a-1)
 (q34:0<= -1-(800*i-1452*v+400*k+800*r-400*e-775*g+400*D))
 (aC:0<=(1)-(r-k)\/0<=(r-k)-(2))
 (aA:0<=(0)-(e)\/0<=(e)-(1))
 (ao:0<=(-1)-(2*k-w)\/0<=(2*k-w)-(0))
 (ap:0<=(0)-(i)\/0<=(i)-(1))
 (am:0<=(8)-(r-e)\/0<=(r-e)-(10))
 (aq:0<=(16)-(g)\/0<=(g)-(32))
 (av:0<=(0)-(r-k)\/0<=(r-k)-(1))
 (aB:0<=(0)-(2*k-w)\/0<=(2*k-w)-(1))
 (aw:0<=(-1)-(r-k)\/0<=(r-k)-(0)):False:=by
 exact ugQ.sumFalse
  (jYH i b v k r e w g a z u n D m t xx0 yn remG remU)
  jNX
  (WD 15 (WD 16 (jI 1180427 0x158e31e83071e71e71e58f52658ef87e3c107) (WD 17 (WD 18 (jI 262789 0xb03ddc0047) (WD 19 (jI 1880843 0x43232eabfba96927e78fcf1afeeedf39716ef7fef7700ffe780f7) (WD 20 (jI 1610633 0xb8f0c79ad5cf7730684af88cb931f8c7807f) (jI 1180427 0x171e31f31e71e71ef1ed26f6f861e3ee3c0f7)))) (WD 21 (WD 19 (jI 1749771 0x10cda0f1609c3d44627e78fcf19c3df53ef87e3a6df38117) (WD 13 (WD 22 (WD 20 (jI 1880714 0x109b41c597cf1f3c7c33e7e4e1f15f690d6e751e043) (jI 1471244 0x11a4141b13e7257ccaf99f328ca632ea32bd7f24650147)) (WD 23 (jI 1877003 0xa3c1847915095f892bf13c8a7381f9c3d1f257ee702e20781af) (jI 1614859 0x26c1898f871f0e0c3b50ec7f7a3f7687062894bb5781af))) (jI 1471755 0x10690188104f98a5032be195f2c659e32deafe57df3e7a))) (WD 13 (jI 1442828 0x134af209432bc6578caf163e32bd58fbd7f95ee63de4181af) (jI 1573900 0x19abbc82b86bbc6bbce32c6bbc520ce32debfd77b911bd7781af))))) (jI 1311244 0x6d8f81858f58f58f58f58f58f62358f7c7b1e07b))
  ⟨⟨⟨⟨q0,⟨q2,q3⟩⟩,⟨q4,⟨q6,q9⟩⟩⟩,⟨⟨q10,⟨q20,q22⟩⟩,⟨q25,⟨q28,q29⟩⟩⟩⟩,⟨⟨⟨q30,⟨q31,q34⟩⟩,⟨aC,⟨aA,ao⟩⟩⟩,⟨⟨ap,⟨am,aq⟩⟩,⟨av,⟨aB,aw⟩⟩⟩⟩⟩
  (by decide +kernel)
theorem Kb6 {j:ℕ} {i b v k r e w g a z u n D m t xx0 yn:ℤ}
 (ft:Frame j 0 i b v k r e w g a z u n D)
 (hj:4<=j) (mid:Middle69 i v k r e w g a)
 (ml: -i<=m) (tl: -i<=t) (rt:t+2*xx0=r) (xx:0<=xx0)
 (yn₀:0<=yn) (yn₁:yn<=1) (factor:a+m=2*t+yn)
 (special:0<g->e=0->a=0->r<2*g->k<r->(r-k)%2=1->2<=m)
 (par:(m-w)%2=0) (pay:z+a+2*g-w-r-e-1<=D+u) :
 0<=800*i-1452*v+400*k+800*r-400*e-775*g+400*D:=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have gd:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have zd:8∣z:=dvd_trans (show (2:ℤ)^3∣2^j from pow_dvd_pow _ (by omega)) zd
 obtain ⟨ms,mt,mz,ma⟩:=mid
 norm_num at ord cs
 by_contra! bd73
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·refine a7 (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear * - ii;omega
  ·clear * - bn;omega
  ·clear * - iv;omega
  ·clear * - eu;omega
  ·clear * - rn;omega
  ·clear * - ki;omega
  ·clear * - so;omega
  ·clear * - an;omega
  ·clear * - ord;omega
  ·clear * - lo;omega
  ·clear * -;omega
  ·clear * - ms;omega
  ·clear * - g0;omega
  ·clear * - wi;omega
  ·clear * - z3 vn iv ii;omega
  ·clear * - z3 vn iv ii;omega
  ·clear * - zl;omega
  ·clear * - pay;omega
  ·clear * - bd73;omega
  ·clear * - er gd zd par;omega
 ·refine a8 (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear * - ii;omega
  ·clear * - bn;omega
  ·clear * - iv;omega
  ·clear * - eu;omega
  ·clear * - so;omega
  ·clear * - an;omega
  ·clear * - ord;omega
  ·clear * - lo;omega
  ·clear * -;omega
  ·clear * - ge gd;omega
  ·clear * - far;omega
  ·clear * - pay;omega
  ·clear * - bd73;omega
 ·refine a9 (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear * - ii;omega
  ·clear * - bi;omega
  ·clear * - bn;omega
  ·clear * - vn;omega
  ·clear * - iv;omega
  ·clear * - eu;omega
  ·clear * - rn;omega
  ·clear * - so;omega
  ·clear * - an;omega
  ·clear * - zn;omega
  ·clear * - ml;omega
  ·clear * - tl;omega
  ·clear * - xx;omega
  ·clear * - yn₀;omega
  ·clear * - yn₁;omega
  ·clear * - rt;omega
  ·clear * - factor;omega
  ·clear * - ord;omega
  ·clear * - ge gd;omega
  ·clear * - near;omega
  ·clear * - near;omega
  ·clear * - near iv ii;omega
  ·clear * - pay;omega
  ·clear * - bd73;omega
  ·clear * - er gd zd par;omega
  ·clear * - er gd zd par;omega
  ·clear * - er gd zd par;omega
  ·clear * - er gd zd par;omega
  ·clear * - er gd zd par;omega
  ·clear * - er gd zd par;omega
  ·clear * - er gd zd par;omega
  ·clear * - er gd zd par;omega
  ·clear * - er gd zd par;omega
  ·clear * - er gd zd par;omega
  ·clear * - er gd zd par;omega
  ·clear * - er gd zd par;omega
  ·clear * - er gd zd par;omega
  ·clear * - er gd zd par;omega
  ·clear * - er gd zd par;omega
 ·refine ab (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear * - ii;omega
  ·clear * - bn;omega
  ·clear * - vn;omega
  ·clear * - iv;omega
  ·clear * - eu;omega
  ·clear * - so;omega
  ·clear * - an;omega
  ·clear * - lo;omega
  ·clear * -;omega
  ·clear * - ge gd;omega
  ·clear * - high;omega
  ·clear * - high;omega
  ·clear * - high;omega
  ·clear * - high iv ii;omega
  ·clear * - bd73;omega
  ·clear * - er gd zd par;omega
  ·clear * - er gd zd par;omega
  ·clear * - er gd zd par;omega
  ·clear * - er gd zd par;omega
  ·clear * - er gd zd par;omega
  ·clear * - er gd zd par;omega
  ·clear * - er gd zd par;omega
  ·clear * - er gd zd par;omega
  ·clear * - er gd zd par;omega
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsHPayNo73
section ProofsZ5PayYes73
set_option maxHeartbeats 18500000
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
open ProximityPrize.SubmissionBinaryLower.ugQ
set_option maxRecDepth 22000
set_option maxHeartbeats 125000000 in
private theorem ai {i b v k r e w g a z u n D m t xx0 yn remG remU H feeY remY remN remT remO:ℤ}
 (q0:0<=i)
 (q1:0<=i-b)
 (q2:0<=b)
 (q3:0<=v)
 (q4:0<=1-i-v)
 (q5:0<=e)
 (q6:0<=1-e)
 (q7:0<=r)
 (q8:0<=k+i)
 (q9:0<=2*k-w-4*v+3*i-b)
 (q10:0<=a)
 (q14:0<=xx0)
 (q16:0<=1-yn)
 (q17:r<=t+2*xx0/\t+2*xx0<=r)
 (q18:a+m<=2*t+yn/\2*t+yn<=a+m)
 (q19:u<=z+k-r+w/\z+k-r+w<=u)
 (q20:0<=D+remU)
 (q21:0<=remU)
 (q22:0<=1-remU)
 (q23:0<=k-a-2*g+2*w\/0<=2*k-r+2*w)
 (q24:0<=g-1\/0<= -g-1\/0<= -r\/0<=r-2\/0<= -w\/0<=w-2)
 (q25:g<=0/\0<=g)
 (q26:0<=r+i-w)
 (q28:0<= -v\/0<=r-2)
 (q29:0<= -v\/0<= -w)
 (q31:0<=D+k-r+w\/0<=D-k+r-w)
 (q33:0<=15-remY)
 (q38:0<=remT)
 (q39:0<=1-remT)
 (q40:0<=feeY+8)
 (q41:0<=remY-8\/0<=feeY+4)
 (q42:0<=remY-4\/0<=feeY)
 (q44:0<= -v\/0<=k-1+2*w\/0<=2*k-2-r+2*w)
 (q45:0<= -v\/0<=1-2*w-k\/0<=2*k-2-r+2*w)
 (q50:0<= -1-(1294*i-1452*v+363*k+888*r-443*e-4*w-726*g+363*D-41*m+363*feeY))
 (uiW:0<=(-16)-(e+u-z-remY)\/0<=(e+u-z-remY)-(0))
 (ukR:0<=(0)-(r-e)\/0<=(r-e)-(2))
 (aG:0<=(-2)-(u-z-remU)\/0<=(u-z-remU)-(0))
 (am:0<=(12)-(remY-remT)\/0<=(remY-remT)-(16))
 (aJ:0<=(2)-(r-e)\/0<=(r-e)-(4))
 (aH:0<=(-6)-(u-z-remU)\/0<=(u-z-remU)-(-4))
 (uig:0<=(0)-(w)\/0<=(w)-(1))
 (aA:0<=(0)-(v)\/0<=(v)-(1))
 (ao:0<=(-1)-(w)\/0<=(w)-(0))
 (aI:0<=(0)-(m-w)\/0<=(m-w)-(2))
 (aB:0<=(0)-(t)\/0<=(t)-(1))
 (aD:0<=(0)-(i)\/0<=(i)-(1))
 (uju:0<=(0)-(k)\/0<=(k)-(1))
 (aq:0<=(2)-(m-w)\/0<=(m-w)-(4))
 (aC:0<=(-2)-(r-e)\/0<=(r-e)-(0))
 (aw:0<=(0)-(yn)\/0<=(yn)-(1))
 (ap:0<=(6)-(u-z-remU)\/0<=(u-z-remU)-(8))
 (aF:0<=(0)-(e+u-z-remY)\/0<=(e+u-z-remY)-(16))
 (av:0<=(2)-(u-z-remU)\/0<=(u-z-remU)-(4)):False:=by
 exact ugQ.sumFalse
  (jYA i b v k r e w g a z u n D m t xx0 yn remG remU H feeY remY remN remT remO)
  jNY
  (WD 31 (WD 35 (WD 19 (WD 38 (WD 39 (nMH (n75 ["*I9De*e{M5Q53d3Vb","]DJ$}o68fEvmXwXg&",">hr}37we2d)4xEbQ."])) (WD 40 (jI 1750034 (n75 [")XXW0G;<1<,&XI4zW","P'Z+S<>4;2f'/&e:'","Q`Q|dqx@8&[AWc=0Q"])) (WD 42 (jI 1610770 (n75 ["@X%$,d]B)Mk)jpex","Ejf)jPQ@[$bCMPw]","Z60O@|>iZwUNp<G"])) (WD 32 (nG 0x840854) (WD 32 (WD 43 (nL8 (n75 ["B=qL?8X,pzW2[o#l","q8yjzL$2?O8nK~ct","6_J\\QwiqSrQ87nk"])) (WD 33 (nG 0x842854) (WD 33 (nKX 0x8841d6f81a0821f) (jI 1573908 (n75 ["b~KRyE/HgyAHla?jV","#U=:6rRE*[WJtFlXG","D]Oq>CXJ6Vw/]2|AK"]))))) (jI 1741844 (n75 ["%Jt5IlOapv<D|(v+h+","/g.tA$y5.e/ftvM'l_","vJY`NJri)@$5lD^K0O"]))))))) (nN 0x3e704d)) (WD 37 (WD 42 (WD 41 (WD 38 (jI 1467411 (n75 [".)3\\kPDHZl(W0JJ4","X+B.=C~06BLvO,TS",".,~pMteVrgxj[;BD"])) JA) (WD 46 (WD 47 (nBl 0x2e03a5d14014f) (WD 39 (jI 1286 0xa3c0fac6708df) (jI 1467410 (n75 [".>4gq;VJ/xmO.C=","0'*6S4{VE~7]0A}","^j@6=,>a@J}bdM"])))) (WD 38 (jI 1741844 (n75 ["pp9<WLME$FetR>fD[)2","5O\\[{bJ`3i64YC9ft~{","a>Vp<?'7gXfz]Y`cZ1"])) JA))) (WD 32 (nG 0x840854) (WD 32 (WD 43 (WD 38 (nPu (n75 ["(<BeVy#.m/1p$9RY'","'eVhtkWFele]<&:6z","9[wlX[sZm`i,n4?J"])) (nN 0x3e704d)) (WD 33 (nG 0x842854) (WD 33 (nKX 0x8841d6f81a0821f) (WD 24 (nMH (n75 ["$f%}KO8%GZ5u{yb+X:","qhd4Jr^fwbDG83]Z4X","|nwXto7w1My9=#,Xo"])) (WD 38 (nPu (n75 ["$?Uh0iIF>88m;BPR9u","vlh9H\\$a;TJR8uw_1}","5txE4BXn=qxB]G|3"])) JA))))) (WD 24 (nMH (n75 ["$f%}KO8%GZ5u{yb+X:","qhd4Jr^fwbDG83]Z4X","|nwXto7xQ'6WYWKz*"])) (WD 38 (nPu (n75 ["$?Uh0iIF>88m;BPR9u","vlh9H\\$a;TJR8uw_1}","5txE4BXr.Me>T|<3"])) JA))))) (nW 0x41677ff063))) (WD 23 (WD 49 (nN 0x3a9063) (WD 30 (WD 51 (WD 20 (nG 0x828c2a) (WD 20 (jI 1733651 (n75 ["$f%}yiUBk5$UPWSiva","28JxF$*uZ}');ELYH`","'m7[6')(/:\\%dr%AS"])) (WD 20 (jI 1414 0x77be169134) (WD 20 (nJF (n75 ["*_QgF3@5JeiPA&j","UT)l\\&g#()iQzK@","EY>yPJ3#;RE0W7b"])) (WD 20 (WD 48 (jI 1442959 0x42d4eb54993896a02d594342869cdf37833880146327464ed6ac8cb814f) (jI 1479955 (n75 ["%`=d>P@U<qAo[nt%","}o@<WFp^V[J$\\6jJ","9^c(lEXN.*;a>eAs"]))) (jI 1479698 (n75 ["|#kIA&w3IV{LP@","_:?%$8Z~@\\yG[H","Mn&w`8kx9e[dN`"]))))))) (WD 52 (WD 44 (jI 1480077 0x25a86cb80b564b5016a1f1e237581bace6fed40ee8414296af7) (jI 1717267 (n75 ["%M=Wo]'Azn%@gD8fog","r$lkha\\Ne}1:Txx5r*","in~H,fe:IWn=DcXU"]))) (jI 1733651 (n75 ["$f%}yiT5agiHF<0Y*A","#|#z>0R3\\XVL\\1lW;@","z(=g1&fYaf=dw'q=q"])))) (WD 53 (WD 20 (nG 0x828c2a) (WD 20 (jI 1733907 (n75 ["($N*{0fKBG*&Ht\\7Fi","WN_m,waew,8w\\YCz=|","GA6H,IJ,12LTJA$\\K3"])) (WD 20 (jI 1414 0x773e368d54) (WD 20 (nJF (n75 ["&AT*w?9$|d[Q4Jcd","LcZ4Nx*{6{b32.bF","j6&ywkCqM*/k>D"])) (WD 20 (WD 48 (jI 1442959 0xc5aa4c9c4b5016aca1a1434e5f9bc39c400a31939b2702d4d6ac8cb814f) (jI 1479955 (n75 [")zlhS=BzqElK6@+V","iz0zM$Z9HlBpT}kk","8(H~??]OPx#^I8.I"]))) (jI 1479698 (n75 ["J7Bq4xy^zXq>+n%","'#kE075k;JUsi8>","gHFjt5noGYMKY"]))))))) (WD 52 (WD 44 (jI 1479821 0x2f2e05ab4b502d47c791bac1bace5fda87ba20a1b6a35ab817f) (jI 1717523 (n75 [")kyc8v63+h:60md4X$","tx{q'.~c[,*+~xkjy5","C2r]GO*AUlk$v{'|j"]))) (jI 1733651 (n75 ["F*lg[]ygAv.Q`LRw8Y","OcTav.<:gK'()wER_#","8&n05O|'IK4f}rkENB"])))))) (WD 24 (WD 30 (nJF (n75 ["*_QgF3@5JeiPA&j","UT)l\\&g#()iQzK@","EY>yPJ2~wT2mpiX"])) (nJF (n75 ["&AT*w?9$|d[Q4Jcd","LcZ4Nx*{6{b32.bF","j6&ywkCRNsm(p:"]))) (WD 30 (WD 36 (nI 0x848c0c82e) (nL8 (n75 ["30wF8ZSD1Abf0|as","[r'2WS;FUv>rQ0x&","UP%J:7=2W8g'nIE"]))) (WD 36 (nI 0x848c0c82e) (nL8 (n75 ["@ja(yG6w_~kpcbW+","J0^/XCg8`3?JahlV","t\\.~6k,D4u\\,M?"]))))))) (WD 23 (WD 49 (nN 0x3a9063) (WD 25 (WD 44 (jI 1480074 0xbcb80b56dc78cdd673bfba105065a85b5036af7) (jI 1451281 0x656acb8786646064711918723c264614d43a0f73bf3754968e4b55659a3b4705df)) (WD 19 (WD 44 (jI 1479820 0x332ea4f051b40a265ad39dfba20a196a2da836ae69e013f) (WD 37 (WD 50 (jI 1479953 (n75 ["Zf/|wD5E/3B*aV",",(h:gE[8+Qwk~'","b\\=}|e5KSM]=lH"])) (WD 45 (jI 1573905 (n75 ["$8y{_~;P.Nz<t;W","Q|4ES}|U@Dsi/E%","qxHJuK9r+C;T(o7"])) (WD 48 (jI 1312017 0x604d341848302c8a96a08f436e8ede045173bf6446dd17237c18b5a96b52d9104df) (jI 1615377 (n75 ["*PT*szyNW(V`{s9j","G:wAlQr.HMTBma.M","VVH_9|#W]xUE%}b"]))))) (jI 1446930 (n75 ["^p'&F/yHh/(\\GP","`zgsQd%~$GovW&","VkU/8{V7G<J8JM"])))) (WD 44 (jI 1479819 0xc5abccb81e066eb39dfba20a196a2da836ae69e013f) (jI 1750288 (n75 ["'skycBLwuB&2qiuw","'kh,g>gnJ:8yv{`B","f]'9h\\W#C|g/c]"])))))) (WD 19 (WD 32 (jI 1340689 0xcc8f2ad51ad51a802884a0128e1de09232b7539231eaf77ffd8e15aafc9678c04df) (WD 32 (WD 25 (jI 1741585 (n75 [")AkJ6>8<OLzP|FO","7$e`<K839bvU%,5","bCt<Q_a~M&aVtZ_"])) (jI 1750032 (n75 ["0]i$D\\WFBm(+K/s","IHt]H]EC}u}@VDg","}SmZA,&^lSvLwMj"]))) (jI 1876753 (n75 ["$EzFpYBP+d]6.=y9","s5;<Uq@_Dr4r%uSe",")gyXc}~E<GH}d?{|"])))) (WD 32 (jI 1746193 (n75 [";b|4mdUrC+4%\\$Ii","8g6:13%*'^(Irx`8","<t3+bSrJ3fy?#E~|"])) (WD 32 (WD 25 (jI 1741585 (n75 [")AkJ6>8<OLzP|FO","7$e`<K839bvU%,5","bCt<Q_a~M&aVtZ_"])) (jI 1750032 (n75 ["0]i$D\\WFBm(+K/s","IHt]H]EC}u}@VDg","}SmZA,&^lSvLwMj"]))) (jI 1876753 (n75 ["$EzFpYBP+d]6.=y9","s5;<Uq@_Dr4r%uSe",")gyXc}~E<GH}d?{|"])))))))
  ⟨⟨⟨⟨⟨q0,⟨q1,q2⟩⟩,⟨q3,⟨q4,q5⟩⟩⟩,⟨⟨q6,⟨q7,q8⟩⟩,⟨⟨q9,q10⟩,⟨q14,q16⟩⟩⟩⟩,⟨⟨⟨q17,⟨q18,q19⟩⟩,⟨⟨q20,q21⟩,⟨q22,q23⟩⟩⟩,⟨⟨q24,⟨q25,q26⟩⟩,⟨⟨q28,q29⟩,⟨q31,q33⟩⟩⟩⟩⟩,⟨⟨⟨⟨q38,⟨q39,q40⟩⟩,⟨q41,⟨q42,q44⟩⟩⟩,⟨⟨q45,⟨q50,uiW⟩⟩,⟨⟨ukR,aG⟩,⟨am,aJ⟩⟩⟩⟩,⟨⟨⟨aH,⟨uig,aA⟩⟩,⟨⟨ao,aI⟩,⟨aB,aD⟩⟩⟩,⟨⟨uju,⟨aq,aC⟩⟩,⟨⟨aw,ap⟩,⟨aF,av⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 125000000 in
private theorem aj {i b v k r e w g a z u n D m t xx0 yn remG remU H feeY remY remN remT remO:ℤ}
 (q0:0<=i)
 (q2:0<=b)
 (q4:0<=1-i-v)
 (q6:0<=1-e)
 (q9:0<=2*k-w-4*v+3*i-b)
 (q10:0<=a)
 (q14:0<=xx0)
 (q16:0<=1-yn)
 (q17:r<=t+2*xx0/\t+2*xx0<=r)
 (q18:a+m<=2*t+yn/\2*t+yn<=a+m)
 (q19:u<=z+k-r+w/\z+k-r+w<=u)
 (q20:0<=D+remU)
 (q22:0<=1-remU)
 (q25:0<=g-32)
 (q26:z<=0/\0<=z)
 (q28:0<=r-g)
 (q42:0<=feeY+8)
 (q46:0<=H+xx0+1)
 (q47:0<=D+u-z-a-2*g+w+r-4*xx0+e+yn\/0<=D+u-g-H)
 (q50:0<= -1-(1294*i-1452*v+363*k+888*r-443*e-4*w-726*g+363*D-41*m+363*feeY)):False:=by
 exact ugQ.sumFalse
  (jYA i b v k r e w g a z u n D m t xx0 yn remG remU H feeY remY remN remT remO)
  jNZ
  (WD 18 (jI 1475346 0x14b54b25bdd1247248e5184a01449bc4dfcb78c88a0196c73223aeef6fa30127) (jI 1741332 (n75 ["5hMXNw_1\\%xia@/Z","n(L7U|W92NQMDQa$","h.9H:r1a'x}buL"])))
  ⟨⟨⟨⟨q0,q2⟩,⟨q4,⟨q6,q9⟩⟩⟩,⟨⟨q10,q14⟩,⟨q16,⟨q17,q18⟩⟩⟩⟩,⟨⟨⟨q19,q20⟩,⟨q22,⟨q25,q26⟩⟩⟩,⟨⟨q28,q42⟩,⟨q46,⟨q47,q50⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 125000000 in
private theorem ak {i b v k r e w g a z u n D m t xx0 yn remG remU H feeY remY remN remT remO:ℤ}
 (q0:0<=i)
 (q1:0<=i-b)
 (q2:0<=b)
 (q4:0<=1-i-v)
 (q5:0<=e)
 (q6:0<=1-e)
 (q7:0<=r)
 (q9:0<=2*k-w-4*v+3*i-b)
 (q10:0<=a)
 (q11:0<=z)
 (q12:0<=m+i)
 (q14:0<=xx0)
 (q16:0<=1-yn)
 (q17:r<=t+2*xx0/\t+2*xx0<=r)
 (q18:a+m<=2*t+yn/\2*t+yn<=a+m)
 (q19:u<=z+k-r+w/\z+k-r+w<=u)
 (q25:0<=g-32)
 (q26:z<=0/\0<=z)
 (q27:0<= -v\/0<=e-1)
 (q28:k<=r-w/\r-w<=k)
 (q29:0<=r+i+D-g)
 (q31:0<=n-a-2*g+w+r\/0<=2*n-2*g+r+i)
 (q32:u<=0/\0<=u)
 (q33:0<= -v\/0<=r-2)
 (q34:0<=remY)
 (q35:0<=15-remY)
 (q36:0<=remN)
 (q37:0<=15-remN)
 (q38:0<=remO)
 (q39:0<=1-remO)
 (q40:0<=remT)
 (q41:0<=1-remT)
 (q42:0<=feeY+8)
 (q46:0<=feeY-n-e+remN)
 (q47:0<=13-remN\/0<=feeY-n-e+remN-12)
 (q48:0<=D-n+remO)
 (q49:0<= -remO\/0<=n-1-D)
 (q51:0<=H+xx0+1)
 (q52:0<=D+u-z-a-2*g+w+r-4*xx0+e+yn\/0<=D+u-g-H)
 (q55:0<= -1-(1294*i-1452*v+363*k+888*r-443*e-4*w-726*g+363*D-41*m+363*feeY))
 (aH:0<=(-2)-(n-g-remO)\/0<=(n-g-remO)-(0))
 (aF:0<=(-16)-(n+e-g-remN)\/0<=(n+e-g-remN)-(0))
 (ao:0<=(-16)-(D+2*e-g)\/0<=(D+2*e-g)-(0))
 (aD:0<=(-2)-(m-w)\/0<=(m-w)-(0))
 (uig:0<=(-4)-(n-g-remO)\/0<=(n-g-remO)-(-2))
 (aq:0<=(0)-(e+u-z-remY)\/0<=(e+u-z-remY)-(16))
 (aC:0<=(0)-(remY-remT)\/0<=(remY-remT)-(4))
 (am:0<=(0)-(k-w)\/0<=(k-w)-(1))
 (aG:0<=(0)-(i)\/0<=(i)-(1))
 (aB:0<=(0)-(v)\/0<=(v)-(1))
 (aI:0<=(6)-(r-e)\/0<=(r-e)-(8))
 (av:0<=(-16)-(e+u-z-remY)\/0<=(e+u-z-remY)-(0))
 (aA:0<=(0)-(r-e)\/0<=(r-e)-(2))
 (ap:0<=(-2)-(r-e)\/0<=(r-e)-(0))
 (aw:0<=(0)-(m-w)\/0<=(m-w)-(2)):False:=by
 exact ugQ.sumFalse
  (jYA i b v k r e w g a z u n D m t xx0 yn remG remU H feeY remY remN remT remO)
  jNa
  (WD 21 (jI 1573651 (n75 ["$*qsZWdqI%R41O>as","U)F.Mvsz~h_ma74*7","]h,2#IjPN.puTfS0"])) (WD 38 (nHU (n75 ["*wtT7Un@`ce0G$$[+M_","W\\aI`K]Jn4D=|AtJ(y4","jA?zRRKy\\1t:C3UhkI@"])) (WD 40 (WD 36 (WD 41 (WD 34 (WD 42 (nMI (n75 ["G&J2H}ASI$b'uhQ2pA","iuI5jM5hEgX@$@~aOy","`&X>/mUU/~Z=8;+xev"])) (WD 18 (WD 44 (jI 1611028 (n75 ["jp/<=qz3iVh?vC[df.","Mff#k]R'[qo+7e%pYx","j8u<#9&u'XAoW(:%"])) (nW 0xb9d7fc21a2)) (WD 45 (WD 46 (WD 47 (WD 48 (WD 49 (nMV (n75 ["gh~I\\tFri<?ziCsLJ>gp","aPt3|Cinu\\dK<,npRsW}","`9.j{Ht$mEV:sg?s|BCY"])) (WD 50 JB (jI 1750038 (n75 ["*{/]Jh]yTK,h<KUR","oLWCIrJWSsEAkij4","2HdFiR]7q75u>E~p","2Oe(cMzwWl;nO(\\"])))) (jI 1741846 (n75 ["G@tEa7_r@+rM:hJH?NB2","\\B@WU;V{8),9~9@^p|Y0","8@*CU49K?q&|,p7YO~"]))) (WD 48 (WD 50 JB (nMV (n75 ["Mc'[uX_elm5VH9M^","@UC+^#3&Gfx:y1J3","#ftv*'~~*mCDn6@0","AZwT9PL6vu=.dh"]))) (jI 1611029 (n75 ["5{?XR\\`0)%wm&Hx5;r","MMa}D4s~DMSsszYM}_","A_1^Qw5~{dJrlO:SmX"])))) (WD 51 (jI 1797 0x20a777fe0a4) (jI 1741846 (n75 ["&)Qf|VDekw?5dt*x","z>Vs(+`:f:z>MlBd","_}Bsa/KQ|bo92QTr","eDWn?1|,uVcYx"])))) (jI 1742101 (n75 ["'>%v/\\|hYhDF&Wem7SRB","*?DS^R*w`ziTX(^QvWS7","$aD0v,#/PW4Go&RE}'"]))))) (nMI (n75 ["%5=0+cTsOE7v0kuQc~","`QkQTR9tw3|_$K;]]J",".T\\9^%|W(\\'4lfTHfW"]))) (nMI (n75 ["G&J/T2K_`Hak=~|Yd2","^_X}J7]40NK4}}o[cA","@x___vq6y<&kM4{+m,"]))) (WD 41 (WD 34 (WD 42 (nQr (n75 ["QN|l_4<{j<b]F_Y^]*sD","Xt0tjB+*'nxar6+E8~Z6","|:fC<meJZqO$5~)WC$E^"])) (jI 901 0x76b884117)) (WD 43 (WD 42 (nCn (n75 ["+d5qd>*EyOR4[BlA","G3=qm|4({_R=O6\\)","7CE82Jb02>8k66*7",":5~L+(mxS0aJLd"])) (nD6 (n75 ["G(S;CwQT=mEFgjxd","g\\I6S0e=QUK%C)#T","g8cB$R~oH,$]`7=j","i{tnnS7jU:2I}C"]))) (WD 18 (WD 42 (jI 1611027 (n75 ["Mze~zTkl9`k=Nhz/k",";QzJ:y5P##/40%3th","gU>w`DoIk8S;)V{"])) (jI 1873171 (n75 ["'JtKITH.Xgr{]Q$a?<","wkIf%pW}pE3w.f98^v","PMCzd7`)7FL#RH&P"]))) (jI 1611026 (n75 ["*MUOK1XxreEOvUj<","j)?bY){UFdVQTa9d","D<gHR)#s{CWv,@;U"]))))) (WD 52 (nAc (n75 ["(Y`Ba?f(3H;AC*}5","JC@d^A31q'&_~M8t",")@>p~9yoNx_W/KzL","xx|J'\\]tZ'5@xgH?"])) (nHY (n75 ["+%>`0#`%{a[[>GZX","KK.Pqqj)@p;7NiLn","7ZRm,*s7e*BRZ.'(","'&vnB70EGi^lm"]))))) (WD 41 (jI 389 0x5a76a051) (WD 18 (WD 53 (nN 0x39f06b) (WD 54 (jI 1312268 0x5ad4cad400b4c10e0958390e1c14e4ff0a016e975aade2e4) (jI 1447441 (n75 ["'%*0<g/{Gr}i6n$","De.QZX;*\\iqNR's","Vt7>o.6[og;E15"])))) (WD 53 (nN 0x39f06b) (WD 23 (nHH (n75 ["V9MbTn&wk*3oevMVB","H]T,/EVw$elOUaz>|","8<|7@MYja6VYiKuff"])) (nMH (n75 ["'jCmeez|u^e=h45G_=","ks}PRj8|I}OA4XSS$G","ML@cx6?vmM*DPYmq"])))))))))
  ⟨⟨⟨⟨⟨q0,⟨q1,q2⟩⟩,⟨q4,⟨q5,q6⟩⟩⟩,⟨⟨q7,⟨q9,q10⟩⟩,⟨⟨q11,q12⟩,⟨q14,q16⟩⟩⟩⟩,⟨⟨⟨q17,⟨q18,q19⟩⟩,⟨⟨q25,q26⟩,⟨q27,q28⟩⟩⟩,⟨⟨q29,⟨q31,q32⟩⟩,⟨⟨q33,q34⟩,⟨q35,q36⟩⟩⟩⟩⟩,⟨⟨⟨⟨q37,⟨q38,q39⟩⟩,⟨⟨q40,q41⟩,⟨q42,q46⟩⟩⟩,⟨⟨q47,⟨q48,q49⟩⟩,⟨⟨q51,q52⟩,⟨q55,aH⟩⟩⟩⟩,⟨⟨⟨aF,⟨ao,aD⟩⟩,⟨⟨uig,aq⟩,⟨aC,am⟩⟩⟩,⟨⟨aG,⟨aB,aI⟩⟩,⟨⟨av,aA⟩,⟨ap,aw⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 125000000 in
private theorem al {i b v k r e w g a z u n D m t xx0 yn remG remU H feeY remY remN remT remO:ℤ}
 (q0:0<=i)
 (q1:0<=i-b)
 (q2:0<=b)
 (q3:0<=v)
 (q4:0<=1-i-v)
 (q5:0<=e)
 (q6:0<=1-e)
 (q9:0<=2*k-w-4*v+3*i-b)
 (q10:0<=a)
 (q11:0<=z)
 (q12:0<=m+i)
 (q14:0<=xx0)
 (q15:0<=yn)
 (q16:0<=1-yn)
 (q17:r<=t+2*xx0/\t+2*xx0<=r)
 (q18:a+m<=2*t+yn/\2*t+yn<=a+m)
 (q19:u<=z+k-r+w/\z+k-r+w<=u)
 (q20:0<=D+remU)
 (q22:0<=1-remU)
 (q25:0<=g-32)
 (q26:z<=0/\0<=z)
 (q27:0<= -v\/0<=e-1)
 (q28:w<=2*g+a-r/\2*g+a-r<=w)
 (q29:0<=2*r+i-4*v-w)
 (q30:0<=4*g+4*r-2*e+5*i+2-5*w)
 (q31:0<= -v\/0<=a-1)
 (q32:0<= -v\/0<=1-a)
 (q34:0<=15-remY)
 (q39:0<=remT)
 (q40:0<=1-remT)
 (q41:0<=feeY+8)
 (q42:0<=remY-8\/0<=feeY+4)
 (q45:0<=H+xx0+1)
 (q47:0<=z+a+2*g-w-r+4*xx0-e-yn-D-u\/0<=z+a+g-w-r+4*xx0-e-yn-H)
 (q48:0<=H+g-D-u\/0<=H-g-z-a+w+r-4*xx0+e+yn)
 (q49:0<= -1-(1294*i-1452*v+363*k+888*r-443*e-4*w-726*g+363*D-41*m+363*feeY))
 (aU:0<=(-2)-(3*(r-e)-2*g)\/0<=(3*(r-e)-2*g)-(0))
 (uiW:0<=(-4)-(3*(e+u-remT)-4*g)\/0<=(3*(e+u-remT)-4*g)-(0))
 (ukR:0<=(0)-(e+u-z-g-remY)\/0<=(e+u-z-g-remY)-(16))
 (uey:0<=(0)-(i)\/0<=(i)-(1))
 (aA:0<=(0)-(r-k)\/0<=(r-k)-(1))
 (aL:0<=(0)-(3*(e+u-remT)-4*g)\/0<=(3*(e+u-remT)-4*g)-(4))
 (ao:0<=(0)-(e)\/0<=(e)-(1))
 (aB:0<=(-4)-(3*(r-e)-2*g)\/0<=(3*(r-e)-2*g)-(-2))
 (aM:0<=(0)-(remT)\/0<=(remT)-(1))
 (aI:0<=(0)-(a)\/0<=(a)-(1))
 (uig:0<=(-1)-(r-k)\/0<=(r-k)-(0))
 (aT:0<=(0)-(t)\/0<=(t)-(1))
 (aF:0<=(8)-(remY-remT)\/0<=(remY-remT)-(12))
 (aR:0<=(-16)-(e+u-z-g-remY)\/0<=(e+u-z-g-remY)-(0))
 (aP:0<=(-8)-(3*(e+u-remT)-4*g)\/0<=(3*(e+u-remT)-4*g)-(-4))
 (aH:0<=(0)-(2*k-w)\/0<=(2*k-w)-(1))
 (aD:0<=(0)-(3*(r-e)-2*g)\/0<=(3*(r-e)-2*g)-(2))
 (uj4:0<=(-1)-(H)\/0<=(H)-(0))
 (uju:0<=(-2)-(H)\/0<=(H)-(0))
 (aq:0<=(2)-(3*(r-e)-2*g)\/0<=(3*(r-e)-2*g)-(4))
 (am:0<=(-1)-(2*k-w)\/0<=(2*k-w)-(0))
 (aN:0<=(7)-(xx0)\/0<=(xx0)-(8))
 (av:0<=xx0-8\/0<=6-xx0\/0<=xx0-g\/0<= -H-xx0-1)
 (aJ:0<=(-8)-(H)\/0<=(H)-(-6))
 (aK:0<=(32)-(g)\/0<=(g)-(64))
 (aC:0<=(1)-(r-k)\/0<=(r-k)-(2))
 (ap:0<=(0)-(v)\/0<=(v)-(1))
 (aQ:0<=(-4)-(H)\/0<=(H)-(-2))
 (aw:0<=(6)-(t)\/0<=(t)-(7))
 (aS:0<=(-2)-(r-k)\/0<=(r-k)-(-1))
 (aG:0<=(4)-(3*(e+u-remT)-4*g)\/0<=(3*(e+u-remT)-4*g)-(8))
 (aO:0<=(12)-(remY-remT)\/0<=(remY-remT)-(16)):False:=by
 exact ugQ.sumFalse
  (jYA i b v k r e w g a z u n D m t xx0 yn remG remU H feeY remY remN remT remO)
  jNb
  (WD 34 (WD 31 (WD 36 (WD 37 (WD 39 (nBI 0x1722d7946048616c49dafc188a048f) (WD 33 (nEt (n75 ["%`r>O_>I'83KtT?8h&#","FMWqjz%?pW}n&~EzSr=","bh^XJXdvr*VabQx<C"])) (nHU (n75 ["N:#>V(WeRo_GXD[ptrN","'Fx4&#8gFNXR<8P%0jY","')?(2wdb}g&XZr>*#5y"])))) (WD 40 (WD 33 (WD 41 (WD 42 (jI 2020368 (n75 ["${OH*QRw[(#Z~aiK","mj&*qa<}.#tN;&UK","u_HyV_0v,%D=2={P"])) (WD 25 (WD 43 (jI 1704976 (n75 ["(iS)LENL{S`VJ*=","`{&+AYYkoDAR*Mv","^fjaSL(FV0&BYb"])) (WD 44 (jI 1738002 (n75 ["HmJxEIuN;putVu+@=j","b6|X68p5Q8KEYEf;+n","0};sos*xt5[YO|]["])) (WD 45 (nJa (n75 ["I@_ZwQgKLonW5zaxO","_B~]'.~e`U%ox}{fC","$UwTO[D9K~5*LXK`"])) JC))) JD)) (WD 25 (WD 46 (jI 1705232 (n75 ["LV6AyjCrhoLg)r4>","0>w0EOKzpTZt^DT0","R8FIS)c+_BbUTc"])) (jI 1705233 (n75 ["2,d:]:oI*%7b&)RZP","Qob$=&g7NHvO+#j+N","J%$JZo_UgVJ*lFH"]))) (jI 1704978 (n75 ["&x/>'5`P_vM]HTF>Q","^B&TcWuzA:^4I)Gzd","voG\\C5m@XbS'bBv0]"])))) (WD 41 (WD 42 (jI 2012177 (n75 ["%f)v(LNK\\cu5S%S@w","Pi<P_mE(N['tSJP7^",")~BlB7q:Lrgt^o)He"])) (WD 25 (WD 43 (jI 1704977 (n75 ["$#9*?S'jR.H&}/@\\","i[aSo1L$Tc#=Y;kT","OBsFBY7\\+4ZQjU1"])) (WD 44 (jI 1738003 (n75 ["lnr8YmJm4%2Cz6^#@8","z2<&1D$\\{8Hj3'(TZM","&y01{Xj39#eaOytoap"])) (WD 45 (jI 1750291 (n75 [")P\\W:}a42{%0VF*{LZ","NEC~W<NN#)3+YXPs^1","IMGS.<V_1@NwgyLL7"])) JC))) JD)) (WD 25 (WD 46 (jI 1750289 (n75 [">T+z*udunn|tXtGxV","+_=H(RDoCw~=%7N%s","O7QQQC]Kzx)sd<y"])) (jI 1705234 (n75 ["'vW,5DmhXNG*M,p;D;","klJr|HxpBhq,`i#s9I","3TPdNsrd[XG5J+g|"]))) (jI 1704979 (n75 ["b.X4/T#Jz`ti|<E^JV",")qQr)^$k5T\\+F93m^S","02,MfBbdRBMAvQE'&"]))))) (WD 33 (jI 1442835 (n75 [";%\\q+SU*j}7ZPp>3","y%2tw|}hhR}\\RI31","H@=|YwxoIkTvaC"])) (jI 1442836 (n75 ["$#/I.}PnE+P4F?3g;","Bi&+LBIut+uaKW.5B","o+9i,j{m%Y#$1{I"]))))) (WD 25 (WD 38 (WD 37 (WD 33 (jI 1745939 (n75 [");s:;Z?yB#4:H/>*'z","(~')RvLMiuCyX<r/*d","$YcCW^JJF_K#T(q/~"])) (jI 1745940 (n75 ["<j}Z%?w?%5C>%so264w",";h%00=?l3|RC@y9eLxw","WAM)`/UoWDaGX]/tH"]))) (WD 47 (WD 48 (nK 0x1860e146131094c26) (WD 49 (nP 0x386dc28e1c6189094c26) (jI 1741971 (n75 ["9k\\WM.4%ek:0&/syV","F[P_X%.*ZU?v~'z3:","h#ZrlF__FE'UV.L\\{"])))) (WD 33 (jI 1881364 (n75 ["$':Oj$]^+22k9g=1kDGo","+fQy4TU4|5TnK;v|^2#1",".IhTh}]NuP~<Sn6$FT=("])) (jI 1885461 (n75 ["4Y?^JIj9mI)DyAy3","WcK[<jWmFzWW`F(U","eD4{j\\j`HH;bQmlO","JD[pN0i_+ahNT="]))))) (jI 1745939 (n75 ["D_0IW6GJOdw.$bB(n","(e=c)o@aYdsny6ReR","%/&sVbeLB+9KT>y"]))) (WD 33 (jI 1471505 (n75 ["^Zy.7L=O}Q\\D^q~","u8AWZXr`ja~y7#*","w}Wv+%52[PxfR"])) (jI 1471506 (n75 ["@}mb}f0'%gUEiN7","m2yppVgOw\\K_0B:","w\\7_2]\\X{i{J~U)"]))))) (WD 33 (jI 1745937 (n75 ["G/lb6(T</osK()[j","ew(I*@0dA)tq0A<R","<ps&~j=W^GdJ|evJ"])) (jI 1741842 (n75 ["&($TB>\\/*~\\&[`|1#","LE:u~a1{5XWgyP@kw",">(`C[i{9T%hkD<|98"])))) (WD 31 (WD 41 (WD 38 (WD 36 (WD 43 (WD 44 (nAq 0x46eba85114144d11a451d5fd0c19052f) (WD 37 (nAq 0xac46eba85114144d11a451d6fc5904af) (WD 40 (nAU 0x26438f42773f06060a1f) (nDf 0x850e4c46074eb7c04508025f)))) (WD 37 (WD 44 (WD 33 (nEt (n75 ["+nk'izhKQ*]Wy4nE$A","HjYuU&+Ak;E+MHZL+6","5D#lM)){UJA^5U_w`+"])) (WD 48 (nQt (n75 ["a5Ew^ilyo@(~^,^luo","g|vJadsk*LCt|}YsY(","7lr4v&UC>W%hvbx>.]","w\\+S$^6/P7wZt[@"])) (WD 49 (jI 2143253 (n75 ["(Kpz[sk>z*z+5LUym",":qX{)iTY{{^=NQ6/F","J:s=x\\yrJ@V}q{Kr`","@',{ajJ`f&&|a.K^@"])) (jI 2155542 (n75 ["BXz$0,2FM7\\t:'YAE;","4YjDX+6Vy9,L)HAc:T",";QH}2Px%7zv}fs9qO+",",,b(y:c*AFe9;_g"]))))) (WD 39 (nBI 0x1722d7946048616c49dafc188a048f) (WD 42 (nCv 0x381c0cbb1faac091f) (WD 33 (jI 1614865 (n75 ["A5oA'uD\\`3Pvbib","HfotZ>aW94j^+H3","aqxgEO~~[+Q+D"])) (WD 50 (nAq 0x562375d4288a0a2688d228e7fc80dfc048f) (WD 45 (jI 1881364 (n75 ["$R1vjL8@I9cUU(7bhsE","\\'E8$CPBfg\\i&^v,M1f","874kglGhOa%#KX>[fm>"])) (nEt (n75 ["&M_TK%[rY{n}HpUd5Q","48a[Tf>}=H.TN|S_GL","Poe?SO`>ZkjqZ~Lv<"])))))))) (WD 39 (WD 40 (WD 42 (nBs 0x30c1848b043854a13ac2d) (WD 44 (nHt 0x2bba19dbfca0ce048f) (WD 51 (nIN 0x2421e3bafc7a0c420310a1f) (WD 45 (WD 46 (nAU 0x26438f42767f9224091f) (nED 0x2338f0f84205012f)) (nDd 0x2b206a75a43a5f92e0e294091f))))) (jI 262921 0x39c21ae4767d350247)) (WD 33 (jI 1750033 (n75 ["uU[e4]'l1S$0cR7x","[PT,'v%h:*)sTAMD","M%6#\\^`]ERRcQ'"])) (WD 42 (nPu (n75 ["'O&#6$6gxbRhXU,|%q","qYY2L_wa$Y^n3/X(GS","s1FS&lMu@%:yyMt|"])) (jI 2282517 (n75 ["3\\{UmhWEp%,+%%w.b","o4`orN*[HXZ]8{SxS","Bm3~p:1#i:nku2Zl^","3ywTc?Fjqg?BQx"]))))))) (WD 50 (WD 52 (WD 39 (nBI 0xb916bca302430b624e6fd0c40afc04ef) (WD 33 (nQU (n75 ["jIlC6[w*%%s17)?k7i","(Y8]Qubmqr4cXVK=D=","gahW/w)fBx$~Z,Yv'L"])) (nMq (n75 ["&re&E6PO]FCBTJE~;","J'#>=TXf}*@CpyhJ$","RDFH40]<t+Jf&.|,*","^Z,GrV\\]+yk[557_"])))) (WD 25 (WD 33 (jI 1745939 (n75 ["$Uy8K{(6hG7$]'~#ti?","zlQ]]^MV#~pouKM3NEg","igF}lY?:OW$w:#>Ol"])) (WD 53 (WD 54 (WD 42 (WD 56 (WD 39 JE (jI 1573907 (n75 ["*.3\\,N*E8PbA)Jd2,","Z4m}UEgBe^XLj%:)~",",}Sgdc6mH^H0feNWJ"]))) (WD 55 (WD 57 (WD 58 (nG 0x874872) (WD 58 (jI 803853 0x20aac46841822a20f0737f64c82891021f8042f) (WD 58 (nN 0x762073) (WD 59 (WD 60 (jI 804109 0x239550e1d468260e5ff00d929028489e8df0089f) (jI 2008341 (n75 ["%X5I_DM@b~[D[{udx","x0c=1be=\\ULp%4E74","WLgj#e\\Z\\$=WY)dmR","rg\\xqF<eYujl71"]))) (jI 2278418 (n75 ["7Cx+T6C9EOPrFiYum\\c`","p_@D*{AP{+);G,hQpfO4","c{s:Vdt'ol4W>hM/,:"])))))) (jI 1340693 (n75 ["L[8#^#.S(ZgR4X_io","un.iJ12$4~gsOc7/(","MO3?IE/8gHzgx7DU"]))) (nQU (n75 ["&G4<C6+edo1;~DG+nR;","e)fQvnUT|=:ru/a<zhv","Ol~Uwl\\M#ct>1%]+vjR"])))) (WD 49 (nJn (n75 ["BxKU(#IuY8Q*(87WC","nTE@\\m8Z5C}pv$x[H","n34qBYJm0MZaQ|l7x","_:AFQ/;R]d?@[9Cf"])) (WD 45 (jI 1877269 (n75 ["'\\EOn`PO.#D&}8t'","F?%s4UoGxrYx2$,4","ay~LNs)p}Je~[kK7","#zXd{_~]Hd<{]X"])) (jI 1742099 (n75 ["&GsA:l,'d9iT4}E{hxu","U+'tHsZ2l|A~jN(tgL6","LUa';q[Fl/9,c{$cq"]))))) (nG 0x86c86a)) (jI 1479700 (n75 ["'x~^?vE72b:?f=LM|C","%Jw_hGKyXl5F}ye*>}","Ue:hgp7ityW01nUX"])))) (WD 33 (nEt (n75 ["2qg,BZ{5&NZtRIN^&KYk","U=Z^(*>c0$|.FR?z]}{M","^|blRsM#XqA*VbnpoQ"])) (WD 61 (WD 21 (nJi (n75 ["KgXFbC}W;I_kQ?mh0","7D~?[oN_;U=pUW]yc","K(>G6?*p`gs$_`I6m","kAuPfS<6=h[rhX"])) (jI 1873428 (n75 ["E:7..HAP&$Twy6qHO3(]","XG<l;IqI[~O9?93j\\@(d","Rry+^^OWv}7oe`w%$4{~"]))) (nAl (n75 ["Sk6MQM3IqdX@`MrnCwj","Zm;|5Vn+ZQ9f:LY&O#C","'|s?hDGF~_?Wg5aT/\\~"])))))) (WD 42 (WD 37 (WD 52 (WD 44 (WD 33 (nEt (n75 ["%4T})ABH0r]j_q/OX#j","h_d{)TXI=`mjC?P<~]8","j3@']uS:qI1{?c5***"])) (WD 39 (nBI 0x116bca3024f624e6fd007fa9c2c1884af) (nMq (n75 ["3]1&6zPmOM[U<e[J<","02%k4P}i*asCtL)+1","}P=k`icCzW~'0V0L~","_}MqM<$4Q;%a]_"])))) (WD 40 (nAU 0x264b9d0674ff2f14095f) (WD 33 (jI 1885202 (n75 ["&0E)'g'B&9}N+<69}F","CX^M4([s3I5ftRdUR,","moBR\\MIhzq+xmS5Gh"])) (nMq (n75 ["apKYp:nY(z)/n<3RJ","lrd6^wFhaz$+xU,fI",",RhPO\\oWdkxz@]Rq{","+~#Tql(07G(GnCK6"]))))) (WD 21 (WD 33 (jI 1881618 (n75 ["hY*yZb|%@NO9HbciVN","]^)]])SEhL&7uhRcwr","RsA]+{_veNcKf8@F~Y"])) (WD 45 (WD 40 (jI 2012437 (n75 ["81G&k*lxP;4Y:7@P","+)[:Po+G9xS>,A..","2Q:YYHvhrh^we0]f","_}v`G.=oy7}.g#,"])) (nED 0x2b19c76f84948147)) (WD 40 (nMT (n75 ["2VykJQoGXH/khhLu","4$9Lt:DT4RbH*WnG","RJpOF(vloul?g&Sq","cxJst)bI~c=U(H"])) (jI 1610773 (n75 ["$X0()BESqI#Dm1h?xj","y{NsA$$.$4O`ddGPs=","[$|kc1A1F#ejq$\\A`"]))))) (nG 0x85482a))) (WD 48 (nK 0x18604256133850c26) (WD 49 (nP 0x385084ae1c618b86cc26) (WD 60 (nK 0x878e14e18b0c0852) (nP 0x385084ae1c613386c878))))) (WD 25 (WD 45 (WD 51 (nKo 0xb60ab53b9c80c85150127) (WD 37 (WD 52 (WD 44 (nDc 0x22d79460e1d1fa096ae884af) (WD 33 (nJa (n75 ["I@_ZwQgKLonW5zaxO","_B~]'.~e`U%=GEmF,",":8Gi?6(^rI|tN9CP"])) (WD 40 (nQm (n75 ["*9l%(6lTn@I~$`ss')?g","m,S@9bk5~BeZ+wGeNqh?","gy7,+$SSnq|FW{2<^S._"])) (nED 0x2338eef242730127)))) (WD 33 (nJa (n75 ["I@_HFAmZ(h=yW5f=q","lS4Pc/0s<cbsL*S{b","0bit>*#y1R?nn(%G"])) (jI 1750292 (n75 ["+X(3jiFAvH5V)+R}:8n","v$D|[n^<TLM<hh]>u[3","x,OP1pNVrw'Jw16kFq"])))) (WD 33 (nJa (n75 ["I@_HFAmZ(h=yW5f=q","lS4Pc/0s<cbsL/~61","<XrfN~,SF#x68_\\g"])) (jI 1750292 (n75 ["+X(3jiFAvH5V)+R}:8n","v$D|[n^<TLM<hh]>um(","[M[&I7xuE7g9yaL{Y?"]))))) (WD 33 (jI 1614865 (n75 ["*8)8+s1$552bb|X","@Jf/pv#[Bp5PI&A","B`AHNIyUY.{',eg"])) (WD 37 (WD 52 (WD 56 (WD 39 (nCQ 0x1e00727f10a7) (jI 1573907 (n75 ["*.3\\,N*E8PbA)Jd2,","Z4m}UEgBfEdr$_79=","=4=m3J+IiVy4?mD_m"]))) (nDd 0x2b216ae52c39bf91d1b0f1095f)) (jI 1877267 (n75 ["J3gv@d9$*,%'DpTz$7P","\\e1fRkVnl^?LL4Y]*D:",";W|C%fVmqwz]Zi7f[6"]))) (WD 48 JF (WD 49 JG (nHV (n75 [",Iz,unBBTtW@gM7=_*9/","Vzc&<L2xFHg#XiEyuc_#","gYHta{SP\\mBv)]%c&?f&"]))))))) (WD 51 (WD 33 (jI 1443089 (n75 ["8[@Hn+LJi8]4Ajq","|=McNG7;me$B@2D","ovV4@k8KRawn>r"])) (WD 37 (WD 52 (WD 56 (WD 39 JE (jI 1574163 (n75 ["7`Z7Q`ECmg:_42Oo%n","z[&Nr*F$YN%TD5D*Gu","_h,^NbD~I)M2K`Tc"]))) (nOP 0xa6416a728b0e6ff21d1d15e32)) (jI 1877267 (n75 ["`OH)Jxhk{e/rsflp}aB&","IC1G/7Wpet|bAf]^=5>$","$*M?Gmgd=<Yc+prMVP"]))) (WD 48 JF (WD 49 JG (nMT (n75 ["AnSHC]y@Vo\\ZUa{^","7%PtCN^vPq<14[5^","\\wvw:y.|`RR'H_C9","dX\\VdpC^@1H{c6"])))))) (WD 52 (WD 40 (WD 62 (WD 33 (jI 1738256 (n75 [")TLZRgcC@J,[l5Y",",r;%5&;+AovFi[s","w~+c,|A;=(K$|Rr"])) (nP8 (n75 ["j89VQEgW'rB@|,[eR","Obu;v<l[;WjFu>V5^","$lP_`og'VU/`A@s#"]))) (nFE 0x1028638bfe533532)) (nP 0x20a0832433703185a868)) (WD 37 (WD 62 (WD 33 (jI 1746192 (n75 ["77bOw%dpSN`~Da*","%XA)/8Iry~$2kK}","KW|e5HqeU6<'lE"])) (jI 1877266 (n75 ["?KLaTy=+27:0C91G*h","gu]W8D7]Ll`)Wndjzx","G`&,9nqv7]Cj#/YV("]))) (WD 44 (WD 33 (nEt (n75 ["`(c#Cpp.h62usP3=Q=p","X=bkIuT>QWNv=$yb|m/","+`mSLKFRf;P3ii{4:G"])) (WD 48 (jI 1885206 (n75 ["@Q0:/y%BkODDhRj*","A<ze39\\RpLa'yKW/","nUi#nw[lg36)sT*l","BimvxIc2,coQNV,["])) (WD 49 (jI 1606677 (n75 ["$*h'uE[+*O`PG+n=KF<G","J`3=f'[~I%n{?yt2ROUU","Ps9%'P8ynz.1{Jz0%{"])) (jI 1573910 (n75 ["5yPQ*c/,FL)>,'O#DPla","%K|e<5E[fV;u;E7}ZnPV","jF<B;gb_]iB]cGV\\wW"]))))) (WD 40 (WD 33 (jI 1885202 (n75 ["'wEuoeo@UIYZ9&XV%(","tk\\GwfLGv;{tBhIVjN","]%Ac2|7(_%PK3$/|"])) (jI 1872916 (n75 ["$*R]K5K;ReN%Z%?+.]%5","'~\\V[j<k:2*Bycpz=|Ei","Q>f*w?RA0uNZ+5B`4}"]))) (WD 33 (nJa (n75 [")W&Pbq;V0pT0.u9R`","XM;&u;hx\\N|=lD{_~","f]tj#5]]~rp_UpH9H"])) (jI 1742101 (n75 [";sq(30XMg0{5bO.A2~,d","f=<FEL+)&Wz>FXTQLM9\\","~>lCrD447U:O`NP\\c7Z"])))))) (WD 40 (WD 44 (WD 33 (jI 1885458 (n75 [")OOfo5>D:'4@@BJ>^@","zH[Gt?Lbg[:w3=]D$h",")zejU\\vzwj7pEa=Nv"])) (WD 55 (nBm 0x41c3cecbf1585019db2) (jI 1873170 (n75 ["ju{^INIFWC>|MP=pm","z?76+Rj8CoBOY67l@","}<Ry*2R.;J42SaoF"])))) (WD 26 (WD 33 (jI 1738001 (n75 ["J$kO]j5mE7RojaA,","1{sGDz{xU=&0Q~}d","Otq0CW\\RSONSp|"])) (nQm (n75 ["*9l%(6lTn@I~$`ss')?g","m,S@9bk5~BeZ+wGeDs4^","U0b7HKU_=J>.o7C%?g3,"]))) (WD 46 (WD 33 (jI 1885458 (n75 [")OOe'~~7'Z2rSHwHz)","mZl.GW`'c;W[z7{HJw","dD;Q%r\\vL^P7o.OJv"])) (jI 1873172 (n75 ["(|7;}PPe:9C[6%9\\/2)V","MY,at^K:1u/f#?9kI.u#","xs^YS%?kG@$N^,Umu%O"]))) (nCq 0x41871dbf85831855a)))) (WD 33 (jI 1611026 (n75 [">OKcC~XE)1YAft2<}","0RO[kCqvWiPc)2J3y","\\=<.G{4}L/jEB6D"])) (nQZ (n75 ["$ls]6`,T~J.{HLqd","%Krd$4E0Hu`hEh{`","2sNluASOG%_fAJ^E","_@$b:yLoI12LE1"]))))))))))) (WD 33 (jI 1336338 0x12b56e60a75051f0c9c5938a151a0028f1478de19def78e7fbb3f4cf340d3383ef) (jI 2151446 (n75 ["&r7L[c%gKT2Y)E<5|.","TB)elN74AAZGr6LLdK","yN4.TO8`/d^{yUQk4X",")LCzDRqhm;:a0z1"])))) (WD 38 (WD 43 (WD 33 (jI 1881106 (n75 ["2%oIiLm&lI+5sc:vd","\\_e,AnfNGN*lc<u|,","|Tk{yH_P;9`AJMKT+"])) (WD 63 (WD 64 (WD 57 (nMH (n75 ["N0i<mH2Mq(2,.N~bv","eK@),JpH}i0YvA(*'","D.1:]^1$SCcl'M/C"])) (jI 1749908 (n75 ["(N0p]\\4,pXBW|YDch=","qh0<`UC\\8;F}>E4eJR","KPsv@&P_z_r@`%0Z"]))) (WD 58 (nL8 (n75 ["$B0X[CFdM,9HOjD{","|?>1](w[?PnNNd4O","334tSAEh0r^x49K<"])) (WD 58 (jI 1873172 (n75 ["{>(6zp{a9&?z*?jr@+F","Dh|\\[\\&Lkezbr}L'WT{","Bv.zct~)goB$EkY>+>"])) (WD 58 (nBs 0xc1d1c1d7031880215a426) (WD 59 (WD 60 (jI 398476 0xf0486002e2049c6f02407f90022f) (jI 2143253 (n75 ["(Kpz[sk>z*z+5LUyq","e2rqU;~#]+:)m3$L|","M\\9EBp'A2VHqcrVi#","fi:tSaqT4HOp=.|Vd"]))) (jI 1873172 (n75 ["$l4ZTefw~.CO'7lvl}=","5bu|oyB3MQ{bkyFtC]D",",/OEpHHHo}seidyaDxb"]))))))) (nL8 (n75 ["A{=)|W;/W0ZD,7Nos","`H[tVS%YS7,MF+J{$","`b|h##9i*B]B8+S"])))) (WD 42 (WD 33 (jI 1573906 (n75 [":]pO{>d@)]@Kd`Ca","Q+p\\}dHI}h^g6Aw/","E,;j1mp4P,rd6U|S"])) (WD 65 (jI 1741842 (n75 ["0eQQ+=qU%U'P.r4MP","#RJy,47zR^obx%FEG","]KWQa*.I&5vjer_u/"])) (WD 52 (jI 2143508 (n75 ["@Bo>?\\Zm?I#=lP=0","7>5ZMy/N_HmeY?Ly","jBrGGeul_?R}e<R]","*.1Af0SUh2mY~.m2"])) (jI 1881365 (n75 ["%S3hf#B'VH(Ae<Gi","+yDGCH;A<*}=EJ(:","CU10v(g@z*)$/w}7",")hN}7~$n8PfvaWJ"]))))) (WD 25 (WD 51 (WD 45 (nKo 0xb60ab53b9cac14100414f) (WD 36 (WD 33 (jI 2020626 (n75 ["AfzznVV3l|iYu?\\d1<I","ke@T[`F7(eevJ:U+cNx","']R8:^/;#@Ha<gm{d&"])) (WD 39 (nBs 0xa13a85af031848b0b4c30) (nAc (n75 ["TsTN'<ZF&Ma{lC,X","wU/*:[h.W)q_:6qF","jy\\G._JTeNKXpb}t","?Qii<1w2kC\\E%r\\"])))) (WD 33 (nPz (n75 [")\\DaF\\Gz@=^Y,g&Dp","I6AimGdhTZ{?eGa3^","C_$/'seHFh2fq+p"])) (jI 2147605 (n75 ["%du(/x$aZG%Lc?4Pj","CU_)mo4@N(E]zTRYn","|M?JB|21(B?,g7;kz","?%lh3D<<b]q'U(bn\\"]))))) (WD 45 (WD 46 (WD 66 (WD 44 (WD 33 (nP8 (n75 ["V'HEFkR:5Hk(Wsu67h","Q|ab32oJqNs#ZP874&","oU~@J2I#j7i<W+1V2"])) (nDx (n75 ["E[)}$vzAsSn7INxD#>P;","KFn%@_zgrJQD>#l>J#4p","+`]KVV]X<ka=FsxB*~"]))) (WD 33 (nJa (n75 ["I@_ZwQgKLonW5zaxO","_B~]'.~e`U%ox}{fC","$UwTOWWFo9pB#fq?"])) (WD 65 (nDx (n75 ["E[)}$vsB|[EoI#orJ$y[","n{gA1,]qo_7kEPN9in]D","WNJAzreM[{_4}`Ccr`"])) (nED 0x119c73bc04fc201014f)))) (WD 67 (nK 0x1886e146131108c26) (nN 0x3af087))) (nED 0x2b19c787c221014f)) (WD 36 (WD 33 (jI 2012432 (n75 ["%cYYWsZ}3m=(nQPs9","PHZbyhvS[^u1*JpkU","ezf#DxRBr+,Qa:m76"])) (WD 46 (jI 1742098 (n75 ["ju{_,D2A''a^Oq9:O","vn`Y&pxhR{bv#}vs&","4#VJxw>NM:Tht<%}"])) (nP 0x20b8c2d42d2123818866))) (WD 33 (nMZ (n75 ["GD,r@R6/?x`y1K+YE","=c>kHtp@~bve1:b^R","o$_y3e4]t|auAXhY"])) (nHa (n75 ["PD>cmp%8fs(bc{)M","H1\\Z\\lKj_>aH4Yc^",">]E~{ZhTiiLfatGW",":]+%G(HD+`)R2yLn"])))))) (WD 36 (WD 39 (nEH 0x290677bfc152b32) (WD 33 (nB4 (n75 ["3D>?YB6(^BOA1Gt7BG","rLI^mRZF%mk[&_[xAn","3~=|sq0Q/m627[@q"])) (jI 1881108 (n75 ["GBP~8l[~+S{$Fh6N,f","=4g.($Kj%u?xz<Svf6","&c?9$1s?j_F0=7j{j["])))) (WD 26 (WD 33 (nD9 (n75 ["&pAA^oli`*\\B&CeVBC","e.,IM/_+R6L_Ot9*M@","[6k:uZ2zG^BFm?w{"])) (WD 40 (nHY (n75 ["$>j/hHU.7'oB9>b4SQln","B9T9Z}~CfTyq{m=jDa:G","/^mfLq>YW#iw,w^B:C."])) (jI 2417684 (n75 ["$Y<s\\;)nO`fD1Jly8p","wo:=^Zn2q.n>eTc;Y\\","LrZ~_yoO7>UaSWu}*i","{mhI=/iFuJOjO:I="])))) (WD 62 (WD 33 (jI 1750034 (n75 ["*$IdFf7=R9*5\\j[gD","&2r>x&1swdEGTgxEp","S%qmf,Cxq8%X6L6u_"])) (jI 1750036 (n75 ["Fzy38V<|Vq7&*9jE2#U","G|r+VndBBFn4zt|Fe_+","easOsxP\\H{wR;tQ:kE"]))) (WD 33 (jI 1574418 (n75 ["I:+W/rx_u6ObS4x?^","=SuCIYUy<;CCK}EMM","Wz$Sc1d$Pj}B[A7X"])) (WD 63 (WD 57 (WD 58 (nG 0x874872) (WD 58 (nHI (n75 ["'EX8?TdQ,DcABQF;SB","q29EG8]iJiMgf*wB_v","2OD.*qL2o=yRWB`tL"])) (WD 58 (nN 0x762073) (WD 59 (WD 60 (nOB 0x3921006041c9fc025822) (nP 0x385184c42970d90f1c38)) (nHI (n75 ["@:j;xY{W$07l%)=j7;","44HSUQQU/$ZrO}*&o2","YWJx8{z&UfN>stF1R"])))))) (jI 1340436 (n75 ["M'H:Dbd=KLrFbV')","C'ha]i_N'lgOm}Db","Vj[wjbjXaB8lhlu["]))) (nBb (n75 ["*>v5ar.OD~1\\$^O,",";g}8V[#eOK<V]f>6","$4A5}fGPj^4@'*."])))))))))) (WD 33 (jI 1336338 0x12b56e60a75051f0c9c5938a151a0028f1478de19def78e7fbb3f4cf340d3383ef) (nJn (n75 ["*J%<@#{p@]I>h<SR","Nc}d_lh}jk:JoEk}","B{1rr'2Q$~8BF)QI","P++*w]Di#^b4:/"]))))) (WD 33 (jI 1745937 (n75 ["G/lb6(T</osK()[j","ew(I*@0dA)tq0A<R","<ps&~j=W^GdJ|evJ"])) (nQU (n75 ["$C_}s<%fYc}gu1]430U","mK+lo,8)5F&:&P[3DUd","s_>3xK=[r,CN9df\\]Md"])))))
  ⟨⟨⟨⟨⟨⟨q0,q1⟩,⟨q2,q3⟩⟩,⟨⟨q4,q5⟩,⟨q6,q9⟩⟩⟩,⟨⟨⟨q10,q11⟩,⟨q12,q14⟩⟩,⟨⟨q15,q16⟩,⟨q17,⟨q18,q19⟩⟩⟩⟩⟩,⟨⟨⟨⟨q20,q22⟩,⟨q25,q26⟩⟩,⟨⟨q27,q28⟩,⟨q29,q30⟩⟩⟩,⟨⟨⟨q31,q32⟩,⟨q34,q39⟩⟩,⟨⟨q40,q41⟩,⟨q42,⟨q45,q47⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨q48,q49⟩,⟨aU,uiW⟩⟩,⟨⟨ukR,uey⟩,⟨aA,aL⟩⟩⟩,⟨⟨⟨ao,aB⟩,⟨aM,aI⟩⟩,⟨⟨uig,aT⟩,⟨aF,⟨aR,aP⟩⟩⟩⟩⟩,⟨⟨⟨⟨aH,aD⟩,⟨uj4,uju⟩⟩,⟨⟨aq,am⟩,⟨aN,av⟩⟩⟩,⟨⟨⟨aJ,aK⟩,⟨aC,ap⟩⟩,⟨⟨aQ,aw⟩,⟨aS,⟨aG,aO⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
theorem Kb7 {i b v k r e w g a z u n D m t xx0 yn H feeY:ℤ}
 (ft:Frame 5 0 i b v k r e w g a z u n D)
 (mid:Middle69 i v k r e w g a)
 (ml: -i<=m) (tl: -i<=t) (rt:t+2*xx0=r) (xx:0<=xx0)
 (yn₀:0<=yn) (yn₁:yn<=1) (factor:a+m=2*t+yn)
 (special:0<g->e=0->a=0->r<2*g->k<r->(r-k)%2=1->2<=m)
 (par:(m-w)%2=0)
 (pay:u55 i r e w g a z u D H xx0 yn)
 (tw:(e+u)%4<=1) (yl:(if 8<=(e+u)%16 then (-8:ℤ) else if 4<=(e+u)%16 then -4 else 0)<=feeY)
 (odd:u=0->n%2=1->D=n-1) (nder:u=0->n-n%2<=D)
 (ny:u=0->0<n->0<g->(D+2*e)%16=0/\max (n+e-(n+e)%16) (n+e+2-(n+e+2)%16-4)<=feeY) :
 0<=1294*i-1452*v+363*k+888*r-443*e-4*w-726*g+363*D-41*m+363*feeY:=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ms,mt,mz,ma⟩:=mid
 norm_num at gd zd ord cs
 unfold u55 at pay
 obtain ⟨_,_,_,_,qh,qlo,qodd,qrel⟩:=pay
 dsimp only at qrel
 by_contra! bd73
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·refine ai (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) (H:=H) (feeY:=feeY) (remY:=((e+u)%16)) (remN:=((n+e)%16)) (remT:=((e+u)%4)) (remO:=(n%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear * - ii;omega
  ·clear * - bi;omega
  ·clear * - bn;omega
  ·clear * - vn;omega
  ·clear * - iv;omega
  ·clear * - en;omega
  ·clear * - eu;omega
  ·clear * - rn;omega
  ·clear * - ki;omega
  ·clear * - so;omega
  ·clear * - an;omega
  ·clear * - xx;omega
  ·clear * - yn₁;omega
  ·clear * - rt;omega
  ·clear * - factor;omega
  ·clear * - ord;omega
  ·clear * - lo;omega
  ·clear * -;omega
  ·clear * -;omega
  ·clear * - ms;omega
  ·clear * - mz;by_contra! nope;have:=mz (by omega) (by omega) (by omega);omega
  ·clear * - g0;omega
  ·clear * - wi;omega
  ·clear * - z3 vn iv ii;omega
  ·clear * - z3 vn iv ii;omega
  ·clear * - zl;omega
  ·clear * -;omega
  ·clear * - tw;omega
  ·clear * - tw;omega
  ·clear * - yl;split_ifs at yl <;> omega
  ·clear * - yl;split_ifs at yl <;> omega
  ·clear * - yl;split_ifs at yl <;> omega
  ·clear * - mt g0 iv ii vn;by_contra! nope;have:=mt g0 (by omega);omega
  ·clear * - mt g0 iv ii vn;by_contra! nope;have:=mt g0 (by omega);omega
  ·clear * - bd73;omega
  ·clear * - er gd zd par qh;omega
  ·clear * - er gd zd par qh;omega
  ·clear * - er gd zd par qh;omega
  ·clear * - er gd zd par qh;omega
  ·clear * - er gd zd par qh;omega
  ·clear * - er gd zd par qh;omega
  ·clear * - er gd zd par qh;omega
  ·clear * - er gd zd par qh;omega
  ·clear * - er gd zd par qh;omega
  ·clear * - er gd zd par qh;omega
  ·clear * - er gd zd par qh;omega
  ·clear * - er gd zd par qh;omega
  ·clear * - er gd zd par qh;omega
  ·clear * - er gd zd par qh;omega
  ·clear * - er gd zd par qh;omega
  ·clear * - er gd zd par qh;omega
  ·clear * - er gd zd par qh;omega
  ·clear * - er gd zd par qh;omega
  ·clear * - er gd zd par qh;omega
 ·refine aj (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) (H:=H) (feeY:=feeY) (remY:=((e+u)%16)) (remN:=((n+e)%16)) (remT:=((e+u)%4)) (remO:=(n%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear * - ii;omega
  ·clear * - bn;omega
  ·clear * - iv;omega
  ·clear * - eu;omega
  ·clear * - so;omega
  ·clear * - an;omega
  ·clear * - xx;omega
  ·clear * - yn₁;omega
  ·clear * - rt;omega
  ·clear * - factor;omega
  ·clear * - ord;omega
  ·clear * - lo;omega
  ·clear * -;omega
  ·clear * - ge gd;omega
  ·clear * - zz;omega
  ·clear * - far;omega
  ·clear * - yl;split_ifs at yl <;> omega
  ·clear * - qlo;omega
  ·clear * - qrel;omega
  ·clear * - bd73;omega
 ·refine ak (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) (H:=H) (feeY:=feeY) (remY:=((e+u)%16)) (remN:=((n+e)%16)) (remT:=((e+u)%4)) (remO:=(n%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear * - ii;omega
  ·clear * - bi;omega
  ·clear * - bn;omega
  ·clear * - iv;omega
  ·clear * - en;omega
  ·clear * - eu;omega
  ·clear * - rn;omega
  ·clear * - so;omega
  ·clear * - an;omega
  ·clear * - zn;omega
  ·clear * - ml;omega
  ·clear * - xx;omega
  ·clear * - yn₁;omega
  ·clear * - rt;omega
  ·clear * - factor;omega
  ·clear * - ord;omega
  ·clear * - ge gd;omega
  ·clear * - zz;omega
  ·clear * - ve iv ii;omega
  ·clear * - near;omega
  ·clear * - near;omega
  ·clear * - near;omega
  ·clear * - near;omega
  ·clear * - near iv ii;omega
  ·clear * -;omega
  ·clear * -;omega
  ·clear * -;omega
  ·clear * -;omega
  ·clear * -;omega
  ·clear * -;omega
  ·clear * - tw;omega
  ·clear * - tw;omega
  ·clear * - yl;split_ifs at yl <;> omega
  ·clear * - ny near ge;obtain ⟨_,_,_,uo,np,_⟩:=near;have:=ny uo np (by omega);omega
  ·clear * - ny near ge;obtain ⟨_,_,_,uo,np,_⟩:=near;have:=ny uo np (by omega);omega
  ·clear * - nder near;obtain ⟨_,_,_,uo,_,_⟩:=near;specialize nder uo;omega
  ·clear * - odd near;obtain ⟨_,_,_,uo,_,_⟩:=near;specialize odd uo;omega
  ·clear * - qlo;omega
  ·clear * - qrel;omega
  ·clear * - bd73;omega
  ·clear * - er gd zd par qh;omega
  ·clear * - er gd zd par qh;omega
  ·clear * - er gd zd par qh ny near ge;obtain ⟨_,_,_,uo,np,_⟩:=near;have:=ny uo np (by omega);omega
  ·clear * - er gd zd par qh;omega
  ·clear * - er gd zd par qh;omega
  ·clear * - er gd zd par qh;omega
  ·clear * - er gd zd par qh;omega
  ·clear * - er gd zd par qh;omega
  ·clear * - er gd zd par qh;omega
  ·clear * - er gd zd par qh;omega
  ·clear * - er gd zd par qh;omega
  ·clear * - er gd zd par qh;omega
  ·clear * - er gd zd par qh;omega
  ·clear * - er gd zd par qh;omega
  ·clear * - er gd zd par qh;omega
 ·refine al (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) (H:=H) (feeY:=feeY) (remY:=((e+u)%16)) (remN:=((n+e)%16)) (remT:=((e+u)%4)) (remO:=(n%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear * - ii;omega
  ·clear * - bi;omega
  ·clear * - bn;omega
  ·clear * - vn;omega
  ·clear * - iv;omega
  ·clear * - en;omega
  ·clear * - eu;omega
  ·clear * - so;omega
  ·clear * - an;omega
  ·clear * - zn;omega
  ·clear * - ml;omega
  ·clear * - xx;omega
  ·clear * - yn₀;omega
  ·clear * - yn₁;omega
  ·clear * - rt;omega
  ·clear * - factor;omega
  ·clear * - ord;omega
  ·clear * - lo;omega
  ·clear * -;omega
  ·clear * - ge gd;omega
  ·clear * - zz;omega
  ·clear * - ve iv ii;omega
  ·clear * - high;omega
  ·clear * - high;omega
  ·clear * - high;omega
  ·clear * - high iv ii;omega
  ·clear * - high iv ii;omega
  ·clear * -;omega
  ·clear * - tw;omega
  ·clear * - tw;omega
  ·clear * - yl;split_ifs at yl <;> omega
  ·clear * - yl;split_ifs at yl <;> omega
  ·clear * - qlo;omega
  ·clear * - qrel;omega
  ·clear * - qrel;omega
  ·clear * - bd73;omega
  ·clear * - er gd zd par qh;omega
  ·clear * - er gd zd par qh;omega
  ·clear * - er gd zd par qh;omega
  ·clear * - er gd zd par qh;omega
  ·clear * - er gd zd par qh;omega
  ·clear * - er gd zd par qh;omega
  ·clear * - er gd zd par qh;omega
  ·clear * - er gd zd par qh;omega
  ·clear * - er gd zd par qh;omega
  ·clear * - er gd zd par qh;omega
  ·clear * - er gd zd par qh;omega
  ·clear * - er gd zd par qh;omega
  ·clear * - er gd zd par qh;omega
  ·clear * - er gd zd par qh;omega
  ·clear * - er gd zd par qh;omega
  ·clear * - er gd zd par qh;omega
  ·clear * - er gd zd par qh;omega
  ·clear * - er gd zd par qh;omega
  ·clear * - er gd zd par qh;omega
  ·clear * - er gd zd par qh;omega
  ·clear * - er gd zd par qh;omega
  ·clear * - er gd zd par qh;omega
  ·clear * - er gd zd par qh qodd qlo;omega
  ·clear * - er gd zd par qh;omega
  ·clear * - er gd zd par qh;omega
  ·clear * - er gd zd par qh;omega
  ·clear * - er gd zd par qh;omega
  ·clear * - er gd zd par qh;omega
  ·clear * - er gd zd par qh;omega
  ·clear * - er gd zd par qh;omega
  ·clear * - er gd zd par qh;omega
  ·clear * - er gd zd par qh;omega
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsZ5PayYes73
