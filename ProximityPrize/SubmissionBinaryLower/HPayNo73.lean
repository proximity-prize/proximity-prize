import ProximityPrize.SubmissionBinaryLower.IntSum73
import ProximityPrize.SubmissionBinaryLower.F3Parity73
import ProximityPrize.SubmissionBinaryLower.F3Contact73
import ProximityPrize.SubmissionBinaryLower.TMiddle69
set_option Elab.async false
set_option linter.all false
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
private theorem uDx3 {i b v k r e w g a z u n D m t xx0 yn remG remU:ℤ}
 (q0:0 <= i)
 (q2:0 <= b)
 (q4:0 <= 1-i-v)
 (q6:0 <= 1-e)
 (q7:0 <= r)
 (q8:0 <= k+i)
 (q9:0 <= 2*k-w-4*v+3*i-b)
 (q10:0 <= a)
 (q19:u <= z+k-r+w/\z+k-r+w <= u)
 (q20:0 <= D+remU)
 (q22:0 <= 1-remU)
 (q23:0 <= k-a-2*g+2*w\/0 <= 2*k-r+2*w)
 (q25:g <= 0/\0 <= g)
 (q26:0 <= r+i-w)
 (q28:0 <= -v\/0 <= r-2)
 (q30:0 <= -v\/0 <= w\/0 <= k+w-1)
 (q31:0 <= D+k-r+w\/0 <= D-k+r-w)
 (q32:0 <= D+u-z-a-2*g+w+r+e+1)
 (q33:0 <= -1-(800*i-1452*v+400*k+800*r-400*e-775*g+400*D))
 (extra34:0 <= (-2)-(r-e)\/0 <= (r-e)-(0)):False:=by
 exact ugQ.sumFalse
  (jYH i b v k r e w g a z u n D m t xx0 yn remG remU)
  jNU
  (WD 19 (nN 0x3df027) (WD 14 (WD 16 (jI 1479816 0x98f0306be3c78f1ecfc78b1e1b57e) (WD 11 (jI 1479817 0x2dd88c70a57a31c7b3f1e2c786d5c98eb) (jI 1479817 0x2b06b63c0c71e3c7b3f1e2c786d5c98eb))) (WD 15 (jI 1311373 0x27804e6653f13f04f04f09f9df49f13f3e1e5663e03b) (WD 15 (jI 1311371 0x5f0658f18f8c798f28b0c73533e198e63e03b) (jI 1610379 0x400bc8a54af895fb1e92be561cc78f739f0f1e257e03b)))))
  ⟨⟨⟨⟨q0,q2⟩,⟨q4,⟨q6,q7⟩⟩⟩,⟨⟨q8,q9⟩,⟨q10,⟨q19,q20⟩⟩⟩⟩,⟨⟨⟨q22,q23⟩,⟨q25,⟨q26,q28⟩⟩⟩,⟨⟨q30,q31⟩,⟨q32,⟨q33,extra34⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 125000000 in
private theorem uDx4 {i b v k r e w g a z u n D m t xx0 yn remG remU:ℤ}
 (q0:0 <= i)
 (q2:0 <= b)
 (q4:0 <= 1-i-v)
 (q6:0 <= 1-e)
 (q9:0 <= 2*k-w-4*v+3*i-b)
 (q10:0 <= a)
 (q19:u <= z+k-r+w/\z+k-r+w <= u)
 (q20:0 <= D+remU)
 (q22:0 <= 1-remU)
 (q25:0 <= g-16)
 (q28:0 <= r-g)
 (q34:0 <= D+u-z-a-2*g+w+r+e+1)
 (q35:0 <= -1-(800*i-1452*v+400*k+800*r-400*e-775*g+400*D)):False:=by
 exact ugQ.sumFalse
  (jYH i b v k r e w g a z u n D m t xx0 yn remG remU)
  jNV
  (jI 1474957 0x9e31fae027f13f93c4f27c3bf32ba7c8d7401)
  ⟨⟨⟨q0,⟨q2,q4⟩⟩,⟨q6,⟨q9,q10⟩⟩⟩,⟨⟨q19,⟨q20,q22⟩⟩,⟨⟨q25,q28⟩,⟨q34,q35⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 125000000 in
private theorem uDx5 {i b v k r e w g a z u n D m t xx0 yn remG remU:ℤ}
 (q0:0 <= i)
 (q1:0 <= i-b)
 (q2:0 <= b)
 (q3:0 <= v)
 (q4:0 <= 1-i-v)
 (q6:0 <= 1-e)
 (q7:0 <= r)
 (q9:0 <= 2*k-w-4*v+3*i-b)
 (q10:0 <= a)
 (q11:0 <= z)
 (q12:0 <= m+i)
 (q13:0 <= t+i)
 (q14:0 <= xx0)
 (q15:0 <= yn)
 (q16:0 <= 1-yn)
 (q17:r <= t+2*xx0/\t+2*xx0 <= r)
 (q18:a+m <= 2*t+yn/\2*t+yn <= a+m)
 (q19:u <= z+k-r+w/\z+k-r+w <= u)
 (q25:0 <= g-16)
 (q28:k <= r-w/\r-w <= k)
 (q32:u <= 0/\0 <= u)
 (q33:0 <= -v\/0 <= r-2)
 (q34:0 <= D+u-z-a-2*g+w+r+e+1)
 (q35:0 <= -1-(800*i-1452*v+400*k+800*r-400*e-775*g+400*D))
 (extra36:0 <= (0)-(r-e)\/0 <= (r-e)-(2))
 (extra37:0 <= (-2)-(m-w)\/0 <= (m-w)-(0))
 (extra38:0 <= (0)-(xx0)\/0 <= (xx0)-(1))
 (extra39:0 <= (-2)-(r-e)\/0 <= (r-e)-(0))
 (extra40:0 <= (-4)-(m-w)\/0 <= (m-w)-(-2))
 (extra41:0 <= (0)-(m)\/0 <= (m)-(1))
 (extra42:0 <= (0)-(t)\/0 <= (t)-(1))
 (extra43:0 <= (0)-(m-w)\/0 <= (m-w)-(2))
 (extra44:0 <= (-1)-(k)\/0 <= (k)-(0))
 (extra45:0 <= (0)-(i)\/0 <= (i)-(1))
 (extra46:0 <= (0)-(w)\/0 <= (w)-(1))
 (extra47:0 <= (0)-(2*k-w)\/0 <= (2*k-w)-(1))
 (extra48:0 <= (-1)-(k-w)\/0 <= (k-w)-(0))
 (extra49:0 <= (0)-(v)\/0 <= (v)-(1))
 (extra50:0 <= (2)-(r-e)\/0 <= (r-e)-(4)):False:=by
 exact ugQ.sumFalse
  (jYH i b v k r e w g a z u n D m t xx0 yn remG remU)
  jNW
  (WD 24 (WD 25 (WD 26 (WD 27 (nN 0x3d3037) (jI 1479439 0x38f563f2181c7863c98fde3c02fe3d71e288e71e79bd8fce3f9c78197)) (WD 28 (jI 529801 0x241440602c1300797e51d8) (jI 1745678 0x163c01f8302c78e3e0f0bac7d5197a4afd785c96aef3fe3e7e17b5f5c187))) (WD 29 (WD 27 (nN 0x3d3037) (WD 21 (jI 1463690 0xc7c7800c7d063e763f3c5f63f0b1f858fc76af5) (nI 0x83082ac0a))) (WD 30 (WD 26 (WD 31 (WD 27 (nN 0x3d3037) (jI 1884944 0xc35de68cbd8570353a232f017d1979aef18cb548338cb3c5e90628cbca419abbf3197c1a7)) (WD 21 (jI 1442701 0x63d818063c31f2c7ecaf2c7c31f8c7cf0763e31f808f6ac0af) (nAg 0x81a20a9078c1e))) (nHt 0x48b1579fe2e6830f)) (WD 31 (WD 32 (jI 398345 0x71a9154744787ea603cf) (WD 33 (jI 1311503 0xb1ef1f60c063cb1f98f00ff1f6c7bc7d92658f783d8f6c79c7c1e7) (jI 1610767 0x71e34af9860063f1c79b1e74afba57c56aef17e32e295f1c784c7f78f030f))) (WD 34 (WD 21 (jI 1442828 0x4c7b818131e4c7db1fb98f563f2c7dddfb1f763e047ed582af) (nI 0x82ac0a830)) (WD 33 (nCq 0x2b02870077ff02438) (jI 1614862 0x2c79c180b1e1c7c0c7f2c7c78ff74afab1fc56aef17e32e78fb71f030f))))))) (WD 33 (WD 35 (jI 1442444 0x44afb1f812895e02395e44071fd100ef64816c402363e063) (WD 36 (jI 1704588 0x615df577c0570aef011abbc465b5df0906a32ceef5df1a2608f) (WD 37 (jI 1479819 0x31e2c780300c7a31e2c7918fced7dab863d78f018f) (WD 38 (WD 34 (jI 1611019 0x1c7878f031e10611c7838f1d6ae78cbbbbf98fe663f061f) (jI 398090 0x14808798e2ac76fe3b54227)) (jI 1442444 0x895f63f02512bc0472bc63ee3f241be8c90676b63e09b))))) (jI 1442444 0x44afb1f812895e02395e31f71f920d63e78390602363e063)))
  ⟨⟨⟨⟨⟨q0,q1⟩,⟨q2,q3⟩⟩,⟨⟨q4,q6⟩,⟨q7,⟨q9,q10⟩⟩⟩⟩,⟨⟨⟨q11,q12⟩,⟨q13,⟨q14,q15⟩⟩⟩,⟨⟨q16,q17⟩,⟨q18,⟨q19,q25⟩⟩⟩⟩⟩,⟨⟨⟨⟨q28,q32⟩,⟨q33,⟨q34,q35⟩⟩⟩,⟨⟨extra36,extra37⟩,⟨extra38,⟨extra39,extra40⟩⟩⟩⟩,⟨⟨⟨extra41,extra42⟩,⟨extra43,⟨extra44,extra45⟩⟩⟩,⟨⟨extra46,extra47⟩,⟨extra48,⟨extra49,extra50⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 125000000 in
private theorem uDx6 {i b v k r e w g a z u n D m t xx0 yn remG remU:ℤ}
 (q0:0 <= i)
 (q2:0 <= b)
 (q3:0 <= v)
 (q4:0 <= 1-i-v)
 (q6:0 <= 1-e)
 (q9:0 <= 2*k-w-4*v+3*i-b)
 (q10:0 <= a)
 (q20:0 <= D+remU)
 (q22:0 <= 1-remU)
 (q25:0 <= g-16)
 (q28:w <= 2*g+a-r/\2*g+a-r <= w)
 (q29:0 <= 2*r+i-4*v-w)
 (q30:0 <= 4*g+4*r-2*e+5*i+2-5*w)
 (q31:0 <= -v\/0 <= a-1)
 (q34:0 <= -1-(800*i-1452*v+400*k+800*r-400*e-775*g+400*D))
 (extra36:0 <= (1)-(r-k)\/0 <= (r-k)-(2))
 (extra38:0 <= (0)-(e)\/0 <= (e)-(1))
 (extra39:0 <= (-1)-(2*k-w)\/0 <= (2*k-w)-(0))
 (extra40:0 <= (0)-(i)\/0 <= (i)-(1))
 (extra41:0 <= (8)-(r-e)\/0 <= (r-e)-(10))
 (extra42:0 <= (16)-(g)\/0 <= (g)-(32))
 (extra43:0 <= (0)-(r-k)\/0 <= (r-k)-(1))
 (extra44:0 <= (0)-(2*k-w)\/0 <= (2*k-w)-(1))
 (extra45:0 <= (-1)-(r-k)\/0 <= (r-k)-(0)):False:=by
 exact ugQ.sumFalse
  (jYH i b v k r e w g a z u n D m t xx0 yn remG remU)
  jNX
  (WD 15 (WD 16 (jI 1180427 0x158e31e83071e71e71e58f52658ef87e3c107) (WD 17 (WD 18 (jI 262789 0xb03ddc0047) (WD 19 (jI 1880843 0x43232eabfba96927e78fcf1afeeedf39716ef7fef7700ffe780f7) (WD 20 (jI 1610633 0xb8f0c79ad5cf7730684af88cb931f8c7807f) (jI 1180427 0x171e31f31e71e71ef1ed26f6f861e3ee3c0f7)))) (WD 21 (WD 19 (jI 1749771 0x10cda0f1609c3d44627e78fcf19c3df53ef87e3a6df38117) (WD 13 (WD 22 (WD 20 (jI 1880714 0x109b41c597cf1f3c7c33e7e4e1f15f690d6e751e043) (jI 1471244 0x11a4141b13e7257ccaf99f328ca632ea32bd7f24650147)) (WD 23 (jI 1877003 0xa3c1847915095f892bf13c8a7381f9c3d1f257ee702e20781af) (jI 1614859 0x26c1898f871f0e0c3b50ec7f7a3f7687062894bb5781af))) (jI 1471755 0x10690188104f98a5032be195f2c659e32deafe57df3e7a))) (WD 13 (jI 1442828 0x134af209432bc6578caf163e32bd58fbd7f95ee63de4181af) (jI 1573900 0x19abbc82b86bbc6bbce32c6bbc520ce32debfd77b911bd7781af))))) (jI 1311244 0x6d8f81858f58f58f58f58f58f62358f7c7b1e07b))
  ⟨⟨⟨⟨q0,⟨q2,q3⟩⟩,⟨q4,⟨q6,q9⟩⟩⟩,⟨⟨q10,⟨q20,q22⟩⟩,⟨q25,⟨q28,q29⟩⟩⟩⟩,⟨⟨⟨q30,⟨q31,q34⟩⟩,⟨extra36,⟨extra38,extra39⟩⟩⟩,⟨⟨extra40,⟨extra41,extra42⟩⟩,⟨extra43,⟨extra44,extra45⟩⟩⟩⟩⟩
  (by decide +kernel)
theorem uBRq {j:ℕ} {i b v k r e w g a z u n D m t xx0 yn:ℤ}
 (ft:Frame j 0 i b v k r e w g a z u n D)
 (hj:4<=j) (mid:Middle69 i v k r e w g a)
 (ml: -i<=m) (tl: -i<=t) (rt:t+2*xx0=r) (xx:0<=xx0)
 (yn₀:0<=yn) (yn₁:yn<=1) (factor:a+m=2*t+yn)
 (special:0<g -> e=0 -> a=0 -> r<2*g -> k<r -> (r-k)%2=1 -> 2<=m)
 (par:(m-w)%2=0) (pay:z+a+2*g-w-r-e-1<=D+u) :
 0<=800*i-1452*v+400*k+800*r-400*e-775*g+400*D:=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have gd:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have zd:8∣z:=dvd_trans (show (2:ℤ)^3∣2^j from pow_dvd_pow _ (by omega)) zd
 obtain ⟨ms,mt,mz,ma⟩:=mid
 norm_num at ord cs
 by_contra! bd73
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·refine uDx3 (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear * - ii; omega
  ·clear * - bn; omega
  ·clear * - iv; omega
  ·clear * - eu; omega
  ·clear * - rn; omega
  ·clear * - ki; omega
  ·clear * - so; omega
  ·clear * - an; omega
  ·clear * - ord; omega
  ·clear * - lo; omega
  ·clear * - ; omega
  ·clear * - ms; omega
  ·clear * - g0; omega
  ·clear * - wi; omega
  ·clear * - z3 vn iv ii; omega
  ·clear * - z3 vn iv ii; omega
  ·clear * - zl; omega
  ·clear * - pay; omega
  ·clear * - bd73; omega
  ·clear * - er gd zd par; omega
 ·refine uDx4 (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear * - ii; omega
  ·clear * - bn; omega
  ·clear * - iv; omega
  ·clear * - eu; omega
  ·clear * - so; omega
  ·clear * - an; omega
  ·clear * - ord; omega
  ·clear * - lo; omega
  ·clear * - ; omega
  ·clear * - ge gd; omega
  ·clear * - far; omega
  ·clear * - pay; omega
  ·clear * - bd73; omega
 ·refine uDx5 (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear * - ii; omega
  ·clear * - bi; omega
  ·clear * - bn; omega
  ·clear * - vn; omega
  ·clear * - iv; omega
  ·clear * - eu; omega
  ·clear * - rn; omega
  ·clear * - so; omega
  ·clear * - an; omega
  ·clear * - zn; omega
  ·clear * - ml; omega
  ·clear * - tl; omega
  ·clear * - xx; omega
  ·clear * - yn₀; omega
  ·clear * - yn₁; omega
  ·clear * - rt; omega
  ·clear * - factor; omega
  ·clear * - ord; omega
  ·clear * - ge gd; omega
  ·clear * - near; omega
  ·clear * - near; omega
  ·clear * - near iv ii; omega
  ·clear * - pay; omega
  ·clear * - bd73; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
 ·refine uDx6 (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear * - ii; omega
  ·clear * - bn; omega
  ·clear * - vn; omega
  ·clear * - iv; omega
  ·clear * - eu; omega
  ·clear * - so; omega
  ·clear * - an; omega
  ·clear * - lo; omega
  ·clear * - ; omega
  ·clear * - ge gd; omega
  ·clear * - high; omega
  ·clear * - high; omega
  ·clear * - high; omega
  ·clear * - high iv ii; omega
  ·clear * - bd73; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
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
private theorem uDyG {i b v k r e w g a z u n D m t xx0 yn remG remU H feeY remY remN remT remO:ℤ}
 (q0:0 <= i)
 (q1:0 <= i-b)
 (q2:0 <= b)
 (q3:0 <= v)
 (q4:0 <= 1-i-v)
 (q5:0 <= e)
 (q6:0 <= 1-e)
 (q7:0 <= r)
 (q8:0 <= k+i)
 (q9:0 <= 2*k-w-4*v+3*i-b)
 (q10:0 <= a)
 (q14:0 <= xx0)
 (q16:0 <= 1-yn)
 (q17:r <= t+2*xx0/\t+2*xx0 <= r)
 (q18:a+m <= 2*t+yn/\2*t+yn <= a+m)
 (q19:u <= z+k-r+w/\z+k-r+w <= u)
 (q20:0 <= D+remU)
 (q21:0 <= remU)
 (q22:0 <= 1-remU)
 (q23:0 <= k-a-2*g+2*w\/0 <= 2*k-r+2*w)
 (q24:0 <= g-1\/0 <= -g-1\/0 <= -r\/0 <= r-2\/0 <= -w\/0 <= w-2)
 (q25:g <= 0/\0 <= g)
 (q26:0 <= r+i-w)
 (q28:0 <= -v\/0 <= r-2)
 (q29:0 <= -v\/0 <= -w)
 (q31:0 <= D+k-r+w\/0 <= D-k+r-w)
 (q33:0 <= 15-remY)
 (q38:0 <= remT)
 (q39:0 <= 1-remT)
 (q40:0 <= feeY+8)
 (q41:0 <= remY-8\/0 <= feeY+4)
 (q42:0 <= remY-4\/0 <= feeY)
 (q44:0 <= -v\/0 <= k-1+2*w\/0 <= 2*k-2-r+2*w)
 (q45:0 <= -v\/0 <= 1-2*w-k\/0 <= 2*k-2-r+2*w)
 (q50:0 <= -1-(1294*i-1452*v+363*k+888*r-443*e-4*w-726*g+363*D-41*m+363*feeY))
 (uiW:0 <= (-16)-(e+u-z-remY)\/0 <= (e+u-z-remY)-(0))
 (ukR:0 <= (0)-(r-e)\/0 <= (r-e)-(2))
 (extra54:0 <= (-2)-(u-z-remU)\/0 <= (u-z-remU)-(0))
 (extra55:0 <= (12)-(remY-remT)\/0 <= (remY-remT)-(16))
 (extra56:0 <= (2)-(r-e)\/0 <= (r-e)-(4))
 (extra59:0 <= (-6)-(u-z-remU)\/0 <= (u-z-remU)-(-4))
 (uig:0 <= (0)-(w)\/0 <= (w)-(1))
 (extra61:0 <= (0)-(v)\/0 <= (v)-(1))
 (extra63:0 <= (-1)-(w)\/0 <= (w)-(0))
 (extra64:0 <= (0)-(m-w)\/0 <= (m-w)-(2))
 (extra65:0 <= (0)-(t)\/0 <= (t)-(1))
 (extra66:0 <= (0)-(i)\/0 <= (i)-(1))
 (uju:0 <= (0)-(k)\/0 <= (k)-(1))
 (extra74:0 <= (2)-(m-w)\/0 <= (m-w)-(4))
 (extra75:0 <= (-2)-(r-e)\/0 <= (r-e)-(0))
 (extra81:0 <= (0)-(yn)\/0 <= (yn)-(1))
 (extra85:0 <= (6)-(u-z-remU)\/0 <= (u-z-remU)-(8))
 (extra86:0 <= (0)-(e+u-z-remY)\/0 <= (e+u-z-remY)-(16))
 (extra87:0 <= (2)-(u-z-remU)\/0 <= (u-z-remU)-(4)):False:=by
 exact ugQ.sumFalse
  (jYA i b v k r e w g a z u n D m t xx0 yn remG remU H feeY remY remN remT remO)
  jNY
  (WD 31 (WD 35 (WD 19 (WD 38 (WD 39 (nMH 0x136a0ca678fbfb5a876a04a6642801444280a8c29739aae6b6a096aeee7dee7194cd653303fe94a826f) (WD 40 (jI 1750034 0x113c59ddecd6d49f1603ef64330066443302ccc2ba18dff2a29a716c71a18ae86ec7df7b053ead4826f) (WD 42 (jI 1610770 0x12510203fe206a5bb34408d8827a03d447a0fac27a0db8eb475c4b8d6e5d6fda3cec41ad484ef) (WD 32 (nG 0x840854) (WD 32 (WD 43 (nL8 0x136a0992f4b56b6a1da8064b21400a2214054611426d415abbd5cdd4faffe4c96a64b5490840f) (WD 33 (nG 0x842854) (WD 33 (nKX 0x8841d6f81a0821f) (jI 1573908 0xa5100742362055100d100342081e803d481e847ac41e85435df5d5435d6fd6e0999be842e8419cb042f)))) (jI 1741844 0x492204688dd440d488132204288d23d01ea23d07d613d06dc778ac568f3bc9c6c4976bf446ad11aaad4840f)))))) (nN 0x3e704d)) (WD 37 (WD 42 (WD 41 (WD 38 (jI 1467411 0x24b547db756ad4b54cb543db4a8005195011471a137ef3436eafed5c4b757db57db40ffc90826f) JA) (WD 46 (WD 47 (nBl 0x2e03a5d14014f) (WD 39 (jI 1286 0xa3c0fac6708df) (jI 1467410 0x92d501feb56a5ba65aa018a8005195011471a1259ab4363436e8fcb766d5d590cc304af))) (WD 38 (jI 1741844 0x1248811a237510352204c8810a2348f407a88f41f584f41b71de2b15a3cedc74ff62480ffa235688d03fead4826f) JA))) (WD 32 (nG 0x840854) (WD 32 (WD 43 (WD 38 (nPu 0x26d41325e96ad6d43b500c9642801444280a8c2284da82b573ab98d5cdd5faffe4c96a64b5490840f) (nN 0x3e704d)) (WD 33 (nG 0x842854) (WD 33 (nKX 0x8841d6f81a0821f) (WD 24 (nMH 0x92440ad11b2881a910264408511a47a03d447a0fac27a0db8ef15ab12e2adcbbbfa234d5a9023eb47830f) (WD 38 (nPu 0x136a0bdb74b56b6a1da80f6d21400a22140546114257ee2b573ab98d5cddafbdb55eda6921023f6e030f) JA))))) (WD 24 (nMH 0x92440ad11b2881a910264408511a47a03d447a0fac27a0db8ef15ab12e2adcbbbfa23555a901feb47830f) (WD 38 (nPu 0x136a0bdb74b56b6a1da80f6d21400a22140546114257ee2b573ab98d5cddafbdb55edaa92101ff6e030f) JA))))) (nW 0x41677ff063))) (WD 23 (WD 49 (nN 0x3a9063) (WD 30 (WD 51 (WD 20 (nG 0x828c2a) (WD 20 (jI 1733651 0x92440e9102e4409910224388fa003d65e821eb8fa0836ab822adcb9ff4b4c0df90e32438ec3cea881828f) (WD 20 (jI 1414 0x77be169134) (WD 20 (nJF 0x26d4db7056ad6d43b506d411400a221405461141d92ddcf45cf5ddfda936a6dabab21828f) (WD 20 (WD 48 (jI 1442959 0x42d4eb54993896a02d594342869cdf37833880146327464ed6ac8cb814f) (jI 1479955 0x9b51eb565b5076a06d40e5c065f165c1cbf0e5c7b90f4361a1b73ffd9036e66d44da8db5705df)) (jI 1479698 0x26d4d92115ab5b50ed41b5045002888501518450764bb3e1dcfda936a6dabab21828f)))))) (WD 52 (WD 44 (jI 1480077 0x25a86cb80b564b5016a1f1e237581bace6fed40ee8414296af7) (jI 1717267 0x249102bd2881c91022438892ee0977912ee32ef892ee2daf218bc76e67f84881329464881053f0f382ef)) (jI 1733651 0x92440e91022881a91026440890e23e800f597a087ae3e820daae08ab72e67c87154b4c12f90e3b0f382ef))) (WD 53 (WD 20 (nG 0x828c2a) (WD 20 (jI 1733907 0x972204e4408c881090e21f4003d62f4087ae1f4083355c10ab72e7fe969ec871390e212205b0f395103051f) (WD 20 (jI 1414 0x773e368d54) (WD 20 (nJF 0x5fedc15ab5b50ed41b5045002888501518450764b773d173d777f6a3da836a6dabab21828f) (WD 20 (WD 48 (jI 1442959 0xc5aa4c9c4b5016aca1a1434e5f9bc39c400a31939b2702d4d6ac8cb814f) (jI 1479955 0x195ab2da83b5036a072e032f8b2e0e5f872e3dc87a1b0d0db9ffec81b7336a1ed40da8db5705df)) (jI 1479698 0x5fe48456ad6d43b506d411400a221405461141d92ecf8773f6a3da836a6dabab21828f)))))) (WD 52 (WD 44 (jI 1479821 0x2f2e05ab4b502d47c791bac1bace5fda87ba20a1b6a35ab817f) (jI 1717523 0x23f92881a4881090e2125dc0977889770cbbe125dc2cd790c2f1db97f91021e294a2922076440b61e705df)) (jI 1733651 0x402fe4408a206a4409910224388fa003d65e821eb8fa0836ab822adcb99f21c552d3047e43889103b0f382ef))))) (WD 24 (WD 30 (nJF 0x26d4db7056ad6d43b506d411400a221405461141d92ddcf45cf5ddfda936a5dab8b2182ef) (nJF 0x5fedc15ab5b50ed41b5045002888501518450764b773d173d777f6a3da836a5dab8b2182ef)) (WD 30 (WD 36 (nI 0x848c0c82e) (nL8 0x9b5007f96ad6d43b506d411400a221405461142d6ae75731ab9bb9f3258da936a5db836a02ef)) (WD 36 (nI 0x848c0c82e) (nL8 0x33e5ab5b50ed41b5045002888501518450b5ab9d5cc6ae6ee7cc9636a3da836a5db836a02ef)))))) (WD 23 (WD 49 (nN 0x3a9063) (WD 25 (WD 44 (jI 1480074 0xbcb80b56dc78cdd673bfba105065a85b5036af7) (jI 1451281 0x656acb8786646064711918723c264614d43a0f73bf3754968e4b55659a3b4705df)) (WD 19 (WD 44 (jI 1479820 0x332ea4f051b40a265ad39dfba20a196a2da836ae69e013f) (WD 37 (WD 50 (jI 1479953 0x18258dba137410a002888a307721aff8f745a0db9bf8a19dd176a2ed41dab9f2004df) (WD 45 (jI 1573905 0x63dbbd8831083099e8d9e8ed75c6e9d4345435d3fe7a8b28e90658b558b51ad5ba71026f) (WD 48 (jI 1312017 0x604d341848302c8a96a08f436e8ede045173bf6446dd17237c18b5a96b52d9104df) (jI 1615377 0x4cd1a16d5076a83ddc0377c2ddc0eefc150686a303dd43c6a418d4ba1ff25436a8fb578ec726)))) (jI 1446930 0x19f5ab92d112d11323064723231c8f13231b63a0f73be6eb25a3a5a365ab71da382ef))) (WD 44 (jI 1479819 0xc5abccb81e066eb39dfba20a196a2da836ae69e013f) (jI 1750288 0x8cb8b6d73c073d09cf02e7b85cf025c8d2e41d3b2e77e8a6a568b3c58be2c1da3e7b4604df))))) (WD 19 (WD 32 (jI 1340689 0xcc8f2ad51ad51a802884a0128e1de09232b7539231eaf77ffd8e15aafc9678c04df) (WD 32 (WD 25 (jI 1741585 0x2019e881d16ed8b76cf40f523d0fac4f436e52985ad1eedc7624bc1e44080bf62356a4177) (jI 1750032 0x4019f716f46600cc88660599846606221514d35a3ce220ef7d77ff68c3c597c5868a682ef)) (jI 1876753 0x5019e881e91036440d9ea0f591ea3eb89ea36ea94c36b47ddba7624ddff588488180fea234177))) (WD 32 (jI 1746193 0x5662072a2063440c67a80f5847a83eb827a836e8aa619edd0eb7377ffb47c2881be88d3ac404df) (WD 32 (WD 25 (jI 1741585 0x2019e881d16ed8b76cf40f523d0fac4f436e52985ad1eedc7624bc1e44080bf62356a4177) (jI 1750032 0x4019f716f46600cc88660599846606221514d35a3ce220ef7d77ff68c3c597c5868a682ef)) (jI 1876753 0x5019e881e91036440d9ea0f591ea3eb89ea36ea94c36b47ddba7624ddff588488180fea234177))))))
  ⟨⟨⟨⟨⟨q0,⟨q1,q2⟩⟩,⟨q3,⟨q4,q5⟩⟩⟩,⟨⟨q6,⟨q7,q8⟩⟩,⟨⟨q9,q10⟩,⟨q14,q16⟩⟩⟩⟩,⟨⟨⟨q17,⟨q18,q19⟩⟩,⟨⟨q20,q21⟩,⟨q22,q23⟩⟩⟩,⟨⟨q24,⟨q25,q26⟩⟩,⟨⟨q28,q29⟩,⟨q31,q33⟩⟩⟩⟩⟩,⟨⟨⟨⟨q38,⟨q39,q40⟩⟩,⟨q41,⟨q42,q44⟩⟩⟩,⟨⟨q45,⟨q50,uiW⟩⟩,⟨⟨ukR,extra54⟩,⟨extra55,extra56⟩⟩⟩⟩,⟨⟨⟨extra59,⟨uig,extra61⟩⟩,⟨⟨extra63,extra64⟩,⟨extra65,extra66⟩⟩⟩,⟨⟨uju,⟨extra74,extra75⟩⟩,⟨⟨extra81,extra85⟩,⟨extra86,extra87⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 125000000 in
private theorem uDyH {i b v k r e w g a z u n D m t xx0 yn remG remU H feeY remY remN remT remO:ℤ}
 (q0:0 <= i)
 (q2:0 <= b)
 (q4:0 <= 1-i-v)
 (q6:0 <= 1-e)
 (q9:0 <= 2*k-w-4*v+3*i-b)
 (q10:0 <= a)
 (q14:0 <= xx0)
 (q16:0 <= 1-yn)
 (q17:r <= t+2*xx0/\t+2*xx0 <= r)
 (q18:a+m <= 2*t+yn/\2*t+yn <= a+m)
 (q19:u <= z+k-r+w/\z+k-r+w <= u)
 (q20:0 <= D+remU)
 (q22:0 <= 1-remU)
 (q25:0 <= g-32)
 (q26:z <= 0/\0 <= z)
 (q28:0 <= r-g)
 (q42:0 <= feeY+8)
 (q46:0 <= H+xx0+1)
 (q47:0 <= D+u-z-a-2*g+w+r-4*xx0+e+yn\/0 <= D+u-g-H)
 (q50:0 <= -1-(1294*i-1452*v+363*k+888*r-443*e-4*w-726*g+363*D-41*m+363*feeY)):False:=by
 exact ugQ.sumFalse
  (jYA i b v k r e w g a z u n D m t xx0 yn remG remU H feeY remY remN remT remO)
  jNZ
  (WD 18 (jI 1475346 0x14b54b25bdd1247248e5184a01449bc4dfcb78c88a0196c73223aeef6fa30127) (jI 1741332 0x2003ec4488155a96c4476b45bb45bb6c44f41ea8f45104f46dc4a61568f6dc6c497b7d88093))
  ⟨⟨⟨⟨q0,q2⟩,⟨q4,⟨q6,q9⟩⟩⟩,⟨⟨q10,q14⟩,⟨q16,⟨q17,q18⟩⟩⟩⟩,⟨⟨⟨q19,q20⟩,⟨q22,⟨q25,q26⟩⟩⟩,⟨⟨q28,q42⟩,⟨q46,⟨q47,q50⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 125000000 in
private theorem uDyI {i b v k r e w g a z u n D m t xx0 yn remG remU H feeY remY remN remT remO:ℤ}
 (q0:0 <= i)
 (q1:0 <= i-b)
 (q2:0 <= b)
 (q4:0 <= 1-i-v)
 (q5:0 <= e)
 (q6:0 <= 1-e)
 (q7:0 <= r)
 (q9:0 <= 2*k-w-4*v+3*i-b)
 (q10:0 <= a)
 (q11:0 <= z)
 (q12:0 <= m+i)
 (q14:0 <= xx0)
 (q16:0 <= 1-yn)
 (q17:r <= t+2*xx0/\t+2*xx0 <= r)
 (q18:a+m <= 2*t+yn/\2*t+yn <= a+m)
 (q19:u <= z+k-r+w/\z+k-r+w <= u)
 (q25:0 <= g-32)
 (q26:z <= 0/\0 <= z)
 (q27:0 <= -v\/0 <= e-1)
 (q28:k <= r-w/\r-w <= k)
 (q29:0 <= r+i+D-g)
 (q31:0 <= n-a-2*g+w+r\/0 <= 2*n-2*g+r+i)
 (q32:u <= 0/\0 <= u)
 (q33:0 <= -v\/0 <= r-2)
 (q34:0 <= remY)
 (q35:0 <= 15-remY)
 (q36:0 <= remN)
 (q37:0 <= 15-remN)
 (q38:0 <= remO)
 (q39:0 <= 1-remO)
 (q40:0 <= remT)
 (q41:0 <= 1-remT)
 (q42:0 <= feeY+8)
 (q46:0 <= feeY-n-e+remN)
 (q47:0 <= 13-remN\/0 <= feeY-n-e+remN-12)
 (q48:0 <= D-n+remO)
 (q49:0 <= -remO\/0 <= n-1-D)
 (q51:0 <= H+xx0+1)
 (q52:0 <= D+u-z-a-2*g+w+r-4*xx0+e+yn\/0 <= D+u-g-H)
 (q55:0 <= -1-(1294*i-1452*v+363*k+888*r-443*e-4*w-726*g+363*D-41*m+363*feeY))
 (extra56:0 <= (-2)-(n-g-remO)\/0 <= (n-g-remO)-(0))
 (extra57:0 <= (-16)-(n+e-g-remN)\/0 <= (n+e-g-remN)-(0))
 (extra58:0 <= (-16)-(D+2*e-g)\/0 <= (D+2*e-g)-(0))
 (extra59:0 <= (-2)-(m-w)\/0 <= (m-w)-(0))
 (uig:0 <= (-4)-(n-g-remO)\/0 <= (n-g-remO)-(-2))
 (extra61:0 <= (0)-(e+u-z-remY)\/0 <= (e+u-z-remY)-(16))
 (extra62:0 <= (0)-(remY-remT)\/0 <= (remY-remT)-(4))
 (extra63:0 <= (0)-(k-w)\/0 <= (k-w)-(1))
 (extra64:0 <= (0)-(i)\/0 <= (i)-(1))
 (extra67:0 <= (0)-(v)\/0 <= (v)-(1))
 (extra69:0 <= (6)-(r-e)\/0 <= (r-e)-(8))
 (extra72:0 <= (-16)-(e+u-z-remY)\/0 <= (e+u-z-remY)-(0))
 (extra73:0 <= (0)-(r-e)\/0 <= (r-e)-(2))
 (extra74:0 <= (-2)-(r-e)\/0 <= (r-e)-(0))
 (extra75:0 <= (0)-(m-w)\/0 <= (m-w)-(2)):False:=by
 exact ugQ.sumFalse
  (jYA i b v k r e w g a z u n D m t xx0 yn remG remU H feeY remY remN remT remO)
  jNa
  (WD 21 (jI 1573651 0x801fb8b33bd26b15c599de80fe9d15ded866019941984ccedd095ff69d0d16caffbba17abeb50157) (WD 38 (nHU 0xab8815c40a6d9d710202e5107a807ac52ee1977e76ce19770ad984ce834c23b370ad98d42ebb3f881021f44002af) (WD 40 (WD 36 (WD 41 (WD 34 (WD 42 (nMI 0x41fac38b446440d7d62588a3d00f508f439e81b70bd378568f0db835a7dd5fde273fac38b446440e55a9055f) (WD 18 (WD 44 (jI 1611028 0x41fac7440d7d62588a3d00f508f439e81b7136e0c0e74ffbce8c952159997d61de7473b5cd6a4b68f049f) (nW 0xb9d7fc21a2)) (WD 45 (WD 46 (WD 47 (WD 48 (WD 49 (nMV 0x41e6671c5a79980b7c984ccca6601991198733033426683a1f4ade60387330e665f882e7f57333c82b033e905556dc824f) (WD 50 JB (jI 1750038 0x58fd79e2073fec037febc411847ac0f5c47ace7ac3161cc586e7ff9fd12ee38bc47fb07fb152a77f5e7881c0cfa206ae8d824f))) (jI 1741846 0x10fd672204fd602df6227aca7a03d447a39e836e3ad1e36e3a3f5a7cfd61f5944a918b457d67ad4c0cfab52adba824f)) (WD 48 (WD 50 JB (nMV 0x51fae722067eb80b7d8a4f5ca7a81eb11ea73d436e9d68f8d5cd1a022e77d168bfae1f5ca254dfd739103033e22054a0c824f)) (jI 1611029 0x21d1c72d58e8eb5984a38a5101461144728936af74bfdc086dc0d1c1a38b8d0723e5a38fecbcbd94b437049f))) (WD 51 (jI 1797 0x20a777fe0a4) (jI 1741846 0x10fd672205579d02bec579fac6dba89e80f511e8e7a0db8eb478db86b4fb99f5e76579d712a462d15f59eb53033ead482af))) (jI 1742101 0x20fd63910315e746dba92c451e807a847a1579d09e81b70eb4786dc1ad3ee97ebce944a90c5a25f58f5a9e55a9055f)))) (nMI 0x41fac312a5e440a7d62588a3d00f508f439e81b706ef0d68f0db835a7dd7fde271fac38b446440e55a9055f)) (nMI 0x41fac312a46440d7d62588a3d00f508f439e81b7065308d68f0db835a7dd6fc8810cd523f5875a9f55a9055f)) (WD 41 (WD 34 (WD 42 (nQr 0x2c39aa73c40d59aa72162ca9aa009aa629aa071680e6a8096ec5e9bf0ad1f84b761bea8babfbc4f9e6a9cf10365102055f) (jI 901 0x76b884117)) (WD 43 (WD 42 (nCn 0x111e0e7813fcc2a7771f1bf62c1c81839cb07236d9916fd8707219e016b0bc6e2619e01d6fa1748addbbe0e79e6147985044f) (nD6 0x44f073813fdf3b3bb8f06fd91839060e6460e4db6608dfb1307224f01cb89893c075be85d0541d8d6175c1ce7be74ccc2844f)) (WD 18 (WD 42 (jI 1611027 0x365fbff41da8965f92d4565c032f8b2e3e5c79999cd6aea7f6e053d23fd06cbf3da99d90ab57049f) (jI 1873171 0x41fad385e29f5896228f403d423d0e7a06dc4dd81039d6fce2385d3797d61979d18881c95a92968f049f)) (jI 1611026 0x1b2fe70b54b2fc96a2b2e0197c5971f2e4ad5cb20d753fb706ddf2b2fc69e91da99d90ad3f049f)))) (WD 52 (nAc 0x1638819e2067ac7dec40c858b5110008811110062541910025bb1a22c4cb47e25bb39bf2f94815f88186b1f67103021f563e82af) (nHY 0x2c6440ee440ee4796a4796e440e962d51000220651006950710036eceb47e36ec758fae5fd354c0afa2e9891e59910384cf)))) (WD 41 (jI 389 0x5a76a051) (WD 18 (WD 53 (nN 0x39f06b) (WD 54 (jI 1312268 0x5ad4cad400b4c10e0958390e1c14e4ff0a016e975aade2e4) (jI 1447441 0x396a865aad166946460323846460e478a6460c4c1d07b93fcb4413755cb5412d5aed1e4))) (WD 53 (nN 0x39f06b) (WD 23 (nHH 0x83a2043440a96215620762027a00f5047a03eb0a7a036e136e075b972bfd6a574408288186d1e4ad1e4) (nMH 0x472204c881029f62558876209e80f511e83eb29e836e194c26b478db87624badf22044881043ead482ef))))))))
  ⟨⟨⟨⟨⟨q0,⟨q1,q2⟩⟩,⟨q4,⟨q5,q6⟩⟩⟩,⟨⟨q7,⟨q9,q10⟩⟩,⟨⟨q11,q12⟩,⟨q14,q16⟩⟩⟩⟩,⟨⟨⟨q17,⟨q18,q19⟩⟩,⟨⟨q25,q26⟩,⟨q27,q28⟩⟩⟩,⟨⟨q29,⟨q31,q32⟩⟩,⟨⟨q33,q34⟩,⟨q35,q36⟩⟩⟩⟩⟩,⟨⟨⟨⟨q37,⟨q38,q39⟩⟩,⟨⟨q40,q41⟩,⟨q42,q46⟩⟩⟩,⟨⟨q47,⟨q48,q49⟩⟩,⟨⟨q51,q52⟩,⟨q55,extra56⟩⟩⟩⟩,⟨⟨⟨extra57,⟨extra58,extra59⟩⟩,⟨⟨uig,extra61⟩,⟨extra62,extra63⟩⟩⟩,⟨⟨extra64,⟨extra67,extra69⟩⟩,⟨⟨extra72,extra73⟩,⟨extra74,extra75⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 125000000 in
private theorem uDyJ {i b v k r e w g a z u n D m t xx0 yn remG remU H feeY remY remN remT remO:ℤ}
 (q0:0 <= i)
 (q1:0 <= i-b)
 (q2:0 <= b)
 (q3:0 <= v)
 (q4:0 <= 1-i-v)
 (q5:0 <= e)
 (q6:0 <= 1-e)
 (q9:0 <= 2*k-w-4*v+3*i-b)
 (q10:0 <= a)
 (q11:0 <= z)
 (q12:0 <= m+i)
 (q14:0 <= xx0)
 (q15:0 <= yn)
 (q16:0 <= 1-yn)
 (q17:r <= t+2*xx0/\t+2*xx0 <= r)
 (q18:a+m <= 2*t+yn/\2*t+yn <= a+m)
 (q19:u <= z+k-r+w/\z+k-r+w <= u)
 (q20:0 <= D+remU)
 (q22:0 <= 1-remU)
 (q25:0 <= g-32)
 (q26:z <= 0/\0 <= z)
 (q27:0 <= -v\/0 <= e-1)
 (q28:w <= 2*g+a-r/\2*g+a-r <= w)
 (q29:0 <= 2*r+i-4*v-w)
 (q30:0 <= 4*g+4*r-2*e+5*i+2-5*w)
 (q31:0 <= -v\/0 <= a-1)
 (q32:0 <= -v\/0 <= 1-a)
 (q34:0 <= 15-remY)
 (q39:0 <= remT)
 (q40:0 <= 1-remT)
 (q41:0 <= feeY+8)
 (q42:0 <= remY-8\/0 <= feeY+4)
 (q45:0 <= H+xx0+1)
 (q47:0 <= z+a+2*g-w-r+4*xx0-e-yn-D-u\/0 <= z+a+g-w-r+4*xx0-e-yn-H)
 (q48:0 <= H+g-D-u\/0 <= H-g-z-a+w+r-4*xx0+e+yn)
 (q49:0 <= -1-(1294*i-1452*v+363*k+888*r-443*e-4*w-726*g+363*D-41*m+363*feeY))
 (extra50:0 <= (-2)-(3*(r-e)-2*g)\/0 <= (3*(r-e)-2*g)-(0))
 (uiW:0 <= (-4)-(3*(e+u-remT)-4*g)\/0 <= (3*(e+u-remT)-4*g)-(0))
 (ukR:0 <= (0)-(e+u-z-g-remY)\/0 <= (e+u-z-g-remY)-(16))
 (uey:0 <= (0)-(i)\/0 <= (i)-(1))
 (extra54:0 <= (0)-(r-k)\/0 <= (r-k)-(1))
 (extra55:0 <= (0)-(3*(e+u-remT)-4*g)\/0 <= (3*(e+u-remT)-4*g)-(4))
 (extra56:0 <= (0)-(e)\/0 <= (e)-(1))
 (extra57:0 <= (-4)-(3*(r-e)-2*g)\/0 <= (3*(r-e)-2*g)-(-2))
 (extra58:0 <= (0)-(remT)\/0 <= (remT)-(1))
 (extra59:0 <= (0)-(a)\/0 <= (a)-(1))
 (uig:0 <= (-1)-(r-k)\/0 <= (r-k)-(0))
 (extra62:0 <= (0)-(t)\/0 <= (t)-(1))
 (extra63:0 <= (8)-(remY-remT)\/0 <= (remY-remT)-(12))
 (extra64:0 <= (-16)-(e+u-z-g-remY)\/0 <= (e+u-z-g-remY)-(0))
 (extra67:0 <= (-8)-(3*(e+u-remT)-4*g)\/0 <= (3*(e+u-remT)-4*g)-(-4))
 (extra68:0 <= (0)-(2*k-w)\/0 <= (2*k-w)-(1))
 (extra69:0 <= (0)-(3*(r-e)-2*g)\/0 <= (3*(r-e)-2*g)-(2))
 (uj4:0 <= (-1)-(H)\/0 <= (H)-(0))
 (uju:0 <= (-2)-(H)\/0 <= (H)-(0))
 (extra72:0 <= (2)-(3*(r-e)-2*g)\/0 <= (3*(r-e)-2*g)-(4))
 (extra73:0 <= (-1)-(2*k-w)\/0 <= (2*k-w)-(0))
 (extra74:0 <= (7)-(xx0)\/0 <= (xx0)-(8))
 (extra75:0 <= xx0-8\/0 <= 6-xx0\/0 <= xx0-g\/0 <= -H-xx0-1)
 (extra76:0 <= (-8)-(H)\/0 <= (H)-(-6))
 (extra77:0 <= (32)-(g)\/0 <= (g)-(64))
 (extra78:0 <= (1)-(r-k)\/0 <= (r-k)-(2))
 (extra81:0 <= (0)-(v)\/0 <= (v)-(1))
 (extra82:0 <= (-4)-(H)\/0 <= (H)-(-2))
 (extra83:0 <= (6)-(t)\/0 <= (t)-(7))
 (extra84:0 <= (-2)-(r-k)\/0 <= (r-k)-(-1))
 (extra85:0 <= (4)-(3*(e+u-remT)-4*g)\/0 <= (3*(e+u-remT)-4*g)-(8))
 (extra86:0 <= (12)-(remY-remT)\/0 <= (remY-remT)-(16)):False:=by
 exact ugQ.sumFalse
  (jYA i b v k r e w g a z u n D m t xx0 yn remG remU H feeY remY remN remT remO)
  jNb
  (WD 34 (WD 31 (WD 36 (WD 37 (WD 39 (nBI 0x1722d7946048616c49dafc188a048f) (WD 33 (nEt 0x1c9551238a6c8b96cc0615eae2bd5c3ae844cc04cd5629862e58a3ff1b391e898d1ffbb5f8b9668367266042f) (nHU 0x392aa24714d9172d980c2bd5c57ab875d08998099aac530c5cb147fe36723d131a3ff76bf172cd06ca4cc1266042f))) (WD 40 (WD 33 (WD 41 (WD 42 (jI 2020368 0x726a88b57406a880a0c7630186f561bd5804cc21330099aca0c7777f859e77ab3ff8ca266042f) (WD 25 (WD 43 (jI 1704976 0x52440d22006bf182662fa417d202d8c96c616c785741ebf0f40ced7d57aafa4d5b1842f) (WD 44 (jI 1738002 0x224881738b636a1c413384977092ee06df44f407a98e2dbde5374ff6a1c688d848d70c7fed7a3e207065f) (WD 45 (nJa 0x113100f7a21cbb0499832ec19760c40043d003d5c794dd2fde8832ec1bfe0a2369326387a3e207065f) JC))) JD)) (WD 25 (WD 46 (jI 1705232 0x492203938260998524e1493809cc22730139a82358d3823024ad57ae8fe927c9399f103065f) (jI 1705233 0x1248803ea2bfa8a1099865d2197485d38175403aa287169e79ab07dba3fa96d29c17baa1f103065f)) (jI 1704978 0xa48806fa4922002d5d1f48213317d20be9048802b630b63c2ba1f40cee7ca6d258655b180ff5ab832f))) (WD 41 (WD 42 (jI 2012177 0x724aa26c57444aa242831db0184bd5c4bd5c13309330266b2831dddfe167997abb9fe39a660a66042f) (WD 25 (WD 43 (jI 1704977 0xa4881a4400d7e304cc5f482fa405b192d8c2d8f0ae83d7e1e819dafaaf55f496b6315b1842f) (WD 44 (jI 1738003 0x892205ce2d8da87104ce125dc24bb81b7d13d01ea638b6f794dd3fda871a2361235c31ffade817a3e207065f) (WD 45 (jI 1750291 0x226201ef4439760933065d832ec1880087a007ab8f29ba5fbd1065d837fc1446d264c50f4087a3e207065f) JC))) JD)) (WD 25 (WD 46 (jI 1750289 0x226201c9c19899829278524f04e60a73009cda235869c18c2496abdba3fa49f79cc0ce63e207065f) (jI 1705234 0x492200fa8afea2842661974865d2174e05d500ea8a1c5a79e6ac1f6e8fea5b4a705aea80baa1f103065f)) (jI 1704979 0x149100df49244005aba3e9042662fa417d20910056c616c785743e819dcf94da4b0c6b6315b180ff5ab832f)))) (WD 33 (jI 1442835 0x298806796a08a1e5126632ec65d896a10f403d72088d0d1d36accc686bb3fe8aa285c3d042f) (jI 1442836 0x14c4033cb50450f28933197632ec4b5087a01eb90446868e9b56663435d9ff455142a1e843d042f)))) (WD 25 (WD 38 (WD 37 (WD 33 (jI 1745939 0x212cc28dcec719db9b0b8ce2e33811624b802e155ce1719c511b9446ce7a776be7b87bd2ae001ff0d3832f) (jI 1745940 0x10966146e7638cedcd85c671719c08b125c0170aae70b8ce288dca23673d3bb5f3dc3de8d700ae001ff0d3832f)) (WD 47 (WD 48 (nK 0x1860e146131094c26) (WD 49 (nP 0x386dc28e1c6189094c26) (jI 1741971 0x3916af14cfcc0003cb428e35abc16af04cfc28e1a395b646d87c7f39de99f8267e028fd1f474b93819f))) (WD 33 (jI 1881364 0x104998519b53571910da985cd82aa6c2aa6c347812e00222b271925e892f443881ee87e719e72341dca291157c787065f) (jI 1885461 0x209cc20f6a4a719136a4139b0554d8554d8547811700111591c6493d124f443881ee87fc669a4682dca1c45031147c787065f)))) (jI 1745939 0x2a5103dc8811da11031440c75f09ea07ac47a8fd72e621a413480e6fb767faf8c92b9d7d6b37832f)) (WD 33 (jI 1471505 0x93103a78a14aac4ce32ee32ee1e85e803d7c97630d2e97678b2edfd517d007fd2a832f) (jI 1471506 0x93103a78a14aac4ce32ee32ee1e85e803d7c97630d2e97678b2edfd50fd07d007fd2a832f)))) (WD 33 (jI 1745937 0x8015f0a825a88415edcd85c671719c17012e00b85905789c662dcbb9c6671afbbdf5c06cc283ef) (jI 1741842 0x8015f1504b51082bd87371719c5c670b80ae00170f20af138cc5b97738cce35f777f700dc06cc283ef))) (WD 31 (WD 41 (WD 38 (WD 36 (WD 43 (WD 44 (nAq 0x46eba85114144d11a451d5fd0c19052f) (WD 37 (nAq 0xac46eba85114144d11a451d6fc5904af) (WD 40 (nAU 0x26438f42773f06060a1f) (nDf 0x850e4c46074eb7c04508025f)))) (WD 37 (WD 44 (WD 33 (nEt 0x109cc27440f639b0f19878cc08c8485c005c2a407e3103c7ca429e9d666c3e52757e80ff557c2e8a5170042f) (WD 48 (nQt 0x1616e18cff3bd516d6298e89fe744ff3a0afa92e6800e6991704d513c52f462babf5300b8a5e8dd1fa9085d5f536a42113d61245dadc3042f) (WD 49 (jI 2143253 0x585b8633fceaabea62a2da970c256f513fce89fe7415f525cd001cd322e09aa278a5e8c5757ea601714bd1ba1f57d4819f245dadc3042f) (jI 2155542 0xb0a2e18ffce7545b63fce0ff9c057d490e68039a440b81df2b23544f14bd18aeafd700b0a5e8dd0fd5361aa6ceafa9dade8322e945c3042f)))) (WD 39 (nBI 0x1722d7946048616c49dafc188a048f) (WD 42 (nCv 0x381c0cbb1faac091f) (WD 33 (jI 1614865 0x49440f68e64cc297714bb80f421e807ab3470cba578b9cba75bf0685732fcdec7a042f) (WD 50 (nAq 0x562375d4288a0a2688d228e7fc80dfc048f) (WD 45 (jI 1881364 0x20a28c3e2c7e860fdd0264c1e2c0f16078b023300332102845c5bba3fa5c272e83c58127fe13b965d686b146085f) (nEt 0x1251471f16ba0d8828e13270f16878b4633203331028adc58ae2dcdc58ea7e220705c18862f345b147042f))))))) (WD 39 (WD 40 (WD 42 (nBs 0x30c1848b043854a13ac2d) (WD 44 (nHt 0x2bba19dbfca0ce048f) (WD 51 (nIN 0x2421e3bafc7a0c420310a1f) (WD 45 (WD 46 (nAU 0x26438f42767f9224091f) (nED 0x2338f0f84205012f)) (nDd 0x2b206a75a43a5f92e0e294091f))))) (jI 262921 0x39c21ae4767d350247)) (WD 33 (jI 1750033 0x9310072ece1702800b2ec24cc32ec32ec310021e803d4053d1ff763eb9cf4579993387a042f) (WD 42 (nPu 0x42a8c6e2d3716ccffc0de28f751c985c5a2e2d17168b3019910a127439ba3bb1ff19afa2cc972ea3042f) (jI 2282517 0x1614b8631fe74f334b0b80febc1719847f9d11fe747334139a01cd220b82e63255969ce63275be3a2989331eb5cfb9a220e5c3042f)))))) (WD 50 (WD 52 (WD 39 (nBI 0xb916bca302430b624e6fd0c40afc04ef) (WD 33 (nQU 0x8499851b9d8719db9b09c67138ce022c497005c2ab9c2719c488daa1a732236e7fcf7015f929ebde9570042f) (nMq 0xb0ab8633fce88cca712d5adc6613fce89fe74066524e680e6910b81c4f422998f12cb1aa639ccb2c6e7fe218057ea74ebf0255c3042f))) (WD 25 (WD 33 (jI 1745939 0x10966146e7638cedcd85c671719c08b125c0170aae70b8ce288dca23673d3b97fef467b810fae001ff0d3832f) (WD 53 (WD 54 (WD 42 (WD 56 (WD 39 JE (jI 1573907 0x12a28e7c5bd06c828e264e3c5a3c5a6332066640a331103c5a710cbc5ae4fdc59e0b80cfc00d8a3842f)) (WD 55 (WD 57 (WD 58 (nG 0x874872) (WD 58 (jI 803853 0x20aac46841822a20f0737f64c82891021f8042f) (WD 58 (nN 0x762073) (WD 59 (WD 60 (jI 804109 0x239550e1d468260e5ff00d929028489e8df0089f) (jI 2008341 0x3a2fae1aa8987d72c9ac40c706855130aa8983d708266c0266e23d49656f09730a6af442fadee27e25def7fc351cf4c738fae085f)) (jI 2278418 0x94f16add143c5a047d7d0ac6912c0a478b43c5a3199019990a93571d8a5ccfea2823526b9b8b0437a1057e5634842f))))) (jI 1340693 0x12b542b55950d0b542b540b544a00a21581d9a86fa856aa63784ccb8ffac71dc0578fe0f65af5e089f)) (nQU 0x4954719c5be20da8a3872709c5b138b66cc833310a292222238b4c886ac8bb1751ae4fc82e82bf51c03fdc5b832f))) (WD 49 (nJn 0x585b8637f9d53329896ad4b8612d7517f9d17f9d033292e6801cd322e09998f15963959633babf72fe3e06a665207fee1807fcc73832f) (WD 45 (jI 1877269 0x915470ce2dbc5fc8d470ce2d84e2d849778599033308512e5a265a0eb7ab97fa025292ef38b552ad758a8e192ef5de97065f) (jI 1742099 0x245a386e2db906d251c1193c2e2d85c5b1e640199c4512ce2d49c5a3ea35cbfd05d6a222544363473f8b7065f)))) (nG 0x86c86a)) (jI 1479700 0x498811e2329b5a14188118810e208f407aaa921a6d160596053c4172be7a0be8696021f3d007fcf7832f))) (WD 33 (nEt 0x7255448e29b22e5b301857ab8af570eba11330133558a6347fe36723d131a3ff38b96e6fd06c087c99803fe2e5832f) (WD 61 (WD 21 (nJi 0x3828f58355120b0113289e8c9760554482aa24060221133004cd040f41d61c87dca27b941be3f70bffc095802423d63e9198ecbdea) (jI 1873428 0x20551831c5a0add1317788d930238b411c5a02dd10998033208501d64492e2dc7d686e17f77fea8f4585463d7a18e772ea)) (nAl 0x40aa306e2d07463252a364c0b8b4171681a304cc019904280eff06e2d0597a3b8b43400b85fd5caaa2d0a8c7cb9f2))))) (WD 42 (WD 37 (WD 52 (WD 44 (WD 33 (nEt 0x84e613a207b1cd878cc3c660464242e002e15203f1881e3e52799b0f949cdfba2807fa03f34f4f2abe7170042f) (WD 39 (nBI 0x116bca3024f624e6fd007fa9c2c1884af) (nMq 0x161570c67f9de4b56b71984ff3a27f9d01994939a039a442e0713d08a663c4b2c6a98e732cb1babf1994cd4e9ce2183f0255c3042f))) (WD 40 (nAU 0x264b9d0674ff2f14095f) (WD 33 (jI 1885202 0x109cc2013f479e27361e330f198507688b800b85de52799b0f949cffafbad1e79a7a73881ee8225170042f) (nMq 0xb0ab8633fce80ff1701ac0b478cc27f9d13fce8a92945cd01cd221705a5e8dcc02e297a373fe36e1b52529aeafcea89ee28b355c3042f)))) (WD 21 (WD 33 (jI 1881618 0x81266143d1e3f478173604e3382719c1a3c04b8005c239e88338ce2cbb306207b99fcba1868bd09702f1e1ea) (WD 45 (WD 40 (jI 2012437 0xe14f58655123454587a0e0b032ec12a8909544851502998099a107a3d658cb2f46197a3733f2f4318b84c98cda7ad7aa27055f) (nED 0x2b19c76f84948147)) (WD 40 (nMT 0x1ca0f59aa882c046513cc25d8aa882aa20301041330099a403d3ac386772cdc0a2f8fba7fa4664f8152009c1eb02fecbd82af) (jI 1610773 0x85518dc5a3a364a55b2617168b8b434626603322141dfe3716cd8bc5002e9fe5ceacbd3572aa2cea3042f)))) (nG 0x85482a))) (WD 48 (nK 0x18604256133850c26) (WD 49 (nP 0x385084ae1c618b86cc26) (WD 60 (nK 0x878e14e18b0c0852) (nP 0x385084ae1c613386c878))))) (WD 25 (WD 45 (WD 51 (nKo 0xb60ab53b9c80c85150127) (WD 37 (WD 52 (WD 44 (nDc 0x22d79460e1d1fa096ae884af) (WD 33 (nJa 0x113100f7a21cbb0499832ec19760c40043d003d5c794dcdfcc992f4419761a236bbfe287a3e207065f) (WD 40 (nQm 0x70a7ac32a89787a0e0b032ec12a8909544851502998099a107a665e8dcdfc5c168a835963193199cbd0ca7acfaa27065f) (nED 0x2338eef242730127)))) (WD 33 (nJa 0x11310039765bd10e5d824cc19760cbb0620021e801eae3ca6e5ff7fc33264bd11511b887a3e207065f) (jI 1750292 0x20a28c3e2c1f162f4307ee813260f16078b03c5811980199081433945b97fa7fe34b84e5d15dcb88a33f8b7065f))) (WD 33 (nJa 0x11310039765bd10e5d824cc19760cbb0620021e801eae3ca6e97ef445446d264c1bfe287a3e207065f) (jI 1750292 0x20a28c3e2c1f162f4307ee813260f16078b03c5811980199081433945ba5fe5d15dcb4a5c053ff28a33f8b7065f)))) (WD 33 (jI 1614865 0x24a207b47326614bb8a5dc07a10f403d5d2ea65d1c07dd2fe8e55cd706947a00ff78b832f) (WD 37 (WD 52 (WD 56 (WD 39 (nCQ 0x1e00727f10a7) (jI 1573907 0x12a28e7c5bd06c828e264e3c5a3c5a6332066640a37c5b3c5ae4fdc580afc442c432c00ac1728a3842f)) (nDd 0x2b216ae52c39bf91d1b0f1095f)) (jI 1877267 0x915470ce2db88369147072704e2d84e2d8d99033308512c716a645d85d46b99f905d691112910d8a8e7b8b7065f)) (WD 48 JF (WD 49 JG (nHV 0x928a38f8b5d06c8e2d0f168c664066620513c178dc59322ec5d46b9ff9770cbb96220b10c13274c171451c03fdc5b832f)))))) (WD 51 (WD 33 (jI 1443089 0x1262039a39899865d865d803d083d007aba2026200d33399f9e289735a0d287a7b47065f) (WD 37 (WD 52 (WD 56 (WD 39 JE (jI 1574163 0x1251471f16ba0d8828e13270f16878b4633203331028af8b53c5ae4fee2db8862c00960b8a28ef888065f)) (nOP 0xa6416a728b0e6ff21d1d15e32)) (jI 1877267 0x1d17d70ea89b98a493d70497786a8986a898c4cd8099b88f52f28b9e0078728bb9bfb1190ba8d8b3298fae7b335065f)) (WD 48 JF (WD 49 JG (nMT 0x3aa1eb9d513cc524551235449899a04cd901eaec479e516f0038e516e77dd463719c5c67b665049779623143d701feccd032f))))) (WD 52 (WD 40 (WD 62 (WD 33 (jI 1738256 0x2124409dd218267049770497701e813d00f538f29b83fe2079d11b0c9771c8d715e87f4b2) (nP8 0x205a3067169d1e128c0864e09c5a09c5a1e6000ccc22833945b83ff8b79ddcb0ce2d1cf45168c7dc32)) (nFE 0x1028638bfe533532)) (nP 0x20a0832433703185a868)) (WD 37 (WD 62 (WD 33 (jI 1746192 0x112440bb47193304977092ee01e821e803d5c794dc1fe2079c1a0cba8ae688f47e8e065f) (jI 1877266 0x915470ce2db88369147072704e2d84e2d8d99033308516728bb83ff16f9905d08e2d8910d8a8e79111065f)) (WD 44 (WD 33 (nEt 0xe4aa89e8b96cc0615eae2bd5c3ae844cc04cd56298d1ff8d9c8f44c68ffce2e5ba7fc536a0d9c99803fe2e5832f) (WD 48 (jI 1885206 0x7147ac6aa27a26ab480055448aa890eba11330133440f4b47fe329a3d131a3ff38b96e7ff338fd74bcce08519c7ac03fe2e5832f) (WD 49 (jI 1606677 0x85a31b8b553a316f14a3099b45c5a2e2d04e896600666450b5ff898ccd16e6bff3ba1b9df4e881ffa300ffba1832f) (jI 1573910 0x8a1466e2dd6f10e2c2e2c09d0419803324050f2006bfe263268b66bfe7742e77d2ec52edd3a34cd9c28c07fdd0832f)))) (WD 40 (WD 33 (jI 1885202 0x494400ea1b38b4c26614bb0a5d836f840f400f556a1a5103bc05b757f11a347fea8d6707a00ffe2d032f) (jI 1872916 0x85518c7168add1c5de2d9308e2d11c5a0b7449980cc8850759132e2ddf5a1babf3b966effd47a2ba8c03fd7a1832f)) (WD 33 (nJa 0x1131013400424cc19760cbb07c2821e801ea77160596d1e1a0f8b1c3fe2e5baaa2d0013c5cad0f4085f) (jI 1742101 0x4154619c5af1406d2d872609c5a138b42c898598066421416bd0869191a8b235e85c3ffa29b90b6b644cfd14b546085f))))) (WD 40 (WD 44 (WD 33 (jI 1885458 0x225100ee2d0f50c2133052ec14bb036f8207a003d54440e780b6e9ffa861c46828d60a3ff683d1fc5a065f) (WD 55 (nBm 0x41c3cecbf1585019db2) (jI 1873170 0x20aa30c716b91e228c1c98238b4238b46cc033210a11716e7d686e47e3d172772c638b5aa33d70065f))) (WD 26 (WD 33 (jI 1738001 0x4491033e904267092ee125dc2dc0bd01eae3ca6e5fe4b9bfa43446c63d1953477a36207069f) (nQm 0x70a7ac32a89787a0e0b032ec12a8909544851502998099a107a665e8dcbfcbd0de8a83596319319945c0e7acdaa27069f)) (WD 46 (WD 33 (jI 1885458 0x2251001d43338b43d43084cc14bb052ec0dbe081e800f5511039e02dba3fa3ff3c46828d6783d1fc5a065f) (jI 1873172 0x105518638b42b7458bbc46b2245930471684716816e88998066421422e2dcfad0dd1fddff9cee5847a2bd467af43065f)) (nCq 0x41871dbf85831855a)))) (WD 33 (jI 1611026 0x225102352abd4aa199829770a5dc295f09e807a9c8810a1a4e88119335cbffc6bc784bb81cf4085f) (nQZ 0x38a7ac6aa24d76fd87a1b2b71976155122aa24576f8a6604cd107a5aa8914c72eaa24cc02b97f25ce05fecb4afcf39eb042f)))))))))) (WD 33 (jI 1336338 0x12b56e60a75051f0c9c5938a151a0028f1478de19def78e7fbb3f4cf340d3383ef) (jI 2151446 0x164ab871bfcec570e95bb85929a0f2cb87f9d8bfcec526be2e690734c42e14be23c75ec1c2f5bebd87b00f75be3d72aa9be570e3553783ef))) (WD 38 (WD 43 (WD 33 (jI 1881106 0x24c401cbb49e5302d5e92ec24cc32ec32ec310021e803d585abce4efad74775fe494ccc9807f87a042f) (WD 63 (WD 64 (WD 57 (nMH 0x136a1da9250d80e7a96a0992e36a0da836a08a028d788a123c798c96ae8bb85f494f635f03fe78052f) (jI 1749908 0x516a8ad5450de2d505aa0b54028826a23c79c670f1e3590ae8bce17526473d54d2c06f55823c5b9e8117)) (WD 58 (nL8 0x4da876a4a86c0e7a96a1da836a0da8228026442849e3cf25ebd1770be475ccc077cc96678052f) (WD 58 (jI 1873172 0x14c4f8ed41da89143603fba436ea131fe1b5036a06d408a0028886134e1e3d2745dc8ffcebf430d8cf07989f085f) (WD 58 (nBs 0xc1d1c1d7031880215a426) (WD 59 (WD 60 (jI 398476 0xf0486002e2049c6f02407f90022f) (jI 2143253 0x585b8633fceaabea62a2da970c67f9d13fce82bea4b9a0039a645c13544f14bd18aeafd4c02e297a3717e56f5043e48bb957d4cdc3042f)) (jI 1873172 0x26d41da89143603fba436ea131fe1b5036a06d408a0028886134e1e3d2745dc7ffceb8709bf430d8cf07989f085f)))))) (nL8 0x26d43b525436078f4c984b01b506d41b50450028b0f1e784d5e8bb87f14013f986ccf001fe28042f))) (WD 42 (WD 33 (jI 1573906 0x5288069772bfe045a8976226629762976288020f401eb845b2df6b252eafe5c4464c07f83d042f) (WD 65 (jI 1741842 0x21546338b74f45041951461c984e2d138b4d980cc8850942de445f58d15bef9c5a0b7d005023ea3042f) (WD 52 (jI 2143508 0x70a7ac315448d37f294bd1843d069fd10cbb045512115448537f214cc04cd083d27b467707f38b7e46ba73b6c38467faf3d6085f) (jI 1881365 0x1c29eb0d5448d76fa5544843d06cadc32ec155121551215dbe14cc04cd083d2bb4643b465bffd15324b9e698e43f3cf3d6085f)))) (WD 25 (WD 51 (WD 45 (nKo 0xb60ab53b9cac14100414f) (WD 36 (WD 33 (jI 2020626 0x7135440ef563bca42716f25eac1301837ab06f560d5101133004cd41fafdd8fdc5bce7e325efa28998faa27065f) (WD 39 (nBs 0xa13a85af031848b0b4c30) (nAc 0x22291ec66341331a0bbb945ccc21b0e45616131a0898d044c682259a02cd4411e3bffef58f29a38450d99af647b00ffc683832f))) (WD 33 (nPz 0x894408e84e79747a138533052ee14bb8666211e803d4e46c946ce77fe3a7ad93ac8a3d1f927065f) (jI 2147605 0x2c1570c33fce8e664a726638c5c039f56878cc13fce84ff3a1999285cd00e69085c0bbd526f54e77e716f999985263432ae19f9fc7065f)))) (WD 45 (WD 46 (WD 66 (WD 44 (WD 33 (nP8 0x1092204e716c6099c125dc125dc06df427a01ea29a8705c5b3de536f7f91af3c7fe1b50e1a2368bd0f881f2) (nDx 0x102a8c19c5a75de2364c09c5a09c5a05ba21330066410a03d9120de867e516deff3d167effc3b7443772d1518fe2df2)) (WD 33 (nJa 0x113100f7a21cbb0499832ec19760c40043d003d5c794dd2fde8832ec1bfe0a2361326787a3e207065f) (WD 65 (nDx 0x102a8c19c5a0dba265de2364c09c5a09c5a05ba21330066410a03d9120de867e516deff3d141effed772d1518fe2df2) (nED 0x119c73bc04fc201014f)))) (WD 67 (nK 0x1886e146131108c26) (nN 0x3af087))) (nED 0x2b19c787c221014f)) (WD 36 (WD 33 (jI 2012432 0x7125512b1e5315c399b01825eae12f5702660933013350c5c374bf17ab5dc39c519bca998faa27065f) (WD 46 (jI 1742098 0x20aa30ce2d594362ceac8a3072609c5a138b46cc033210a0da3ddd7fce2d0e7fb13c34aa33f8b7065f) (nP 0x20b8c2d42d2123818866))) (WD 33 (nMZ 0x10499851e8f3f4782e6c138ce138ce1a3c09700170b96bedccfde8a2719c28bc92e8652e07e617065f) (nHa 0xb052e1867f9d1e668b0b807f5e05c6609fe7427f9d0e668139a00e69082e0cf1badccfe6328a663c288824e8a652e19ffe77065f))))) (WD 36 (WD 39 (nEH 0x290677bfc152b32) (WD 33 (nB4 0xe4d51077ab38f44f7ab0980c37ab0deac35440899804cd014f5513bb1f9448600e13f18e372f6266042f) (jI 1881108 0x428a31f161f16394518281fba09930f160f160f1608cc01991028011f716eec7f1686fd852e0ef43d8a3042f))) (WD 26 (WD 33 (nD9 0x3935441deace3d13deac26030deac37ab0d510226601334073dc5bdd5fc01c27e34ca24a2666d513834f) (WD 40 (nHY 0x38a7ac6551268a961e8705832ec255122551228a82998133441e8067e5e8dd5facb188b809319b97a1a9eb6d513834f) (jI 2417684 0x3414d731929c533ba9af6588c35c19f8351848c24a714494e289dd4d1434010d08835c019f4cd0eeb7c4f8c88b38771a756a6b9b6538b834f))) (WD 62 (WD 33 (jI 1750034 0x126200e5dade88e5d8499865d865d8620043d007a80e7bca6e0fe20704fe88d89934dff287a6bd1034f) (jI 1750036 0x851463e2c3e2cbd0c3f7413261e2c1e2c1e2c119803322050033f945b83fe2dc13fbb96297129ffa8a36e5d034f)) (WD 33 (jI 1574418 0x1128801a5d92bfe0116889760899829760a5d82880083d001ea84b897252e0ff6fba464cf07a3c8b72) (WD 63 (WD 57 (WD 58 (nG 0x874872) (WD 58 (nHI 0x172506b5035a84bfe03b608921075502b5015a80ad40428002884bf0be1a707fca61fc6708f03f251e5cb2) (WD 58 (nN 0x762073) (WD 59 (WD 60 (nOB 0x3921006041c9fc025822) (nP 0x385184c42970d90f1c38)) (nHI 0x95a81ad425ff01db0449083aa815a80ad4056a02140014425f85f0d383fe530be3306fcf08f03f251e5cb2))))) (jI 1340436 0x95aa6b565ff860227535aa2b5456a8a80511586eabbc36e07d78653cac703ffe1abc047cb9832f)) (nBb 0x4ad50d6a92ffc02e6232706c015aa0ad5056a82a0051217e4bc36e07f500653d3e07a81e5cf2))))))))) (WD 33 (jI 1336338 0x12b56e60a75051f0c9c5938a151a0028f1478de19def78e7fbb3f4cf340d3383ef) (nJn 0xe95eb8d544ee1f851bc41360d1eb8d544c5544c4e33c666804cdc87aa53dbc788061fcdf880e4dbdd9f9c67cbd719c6783ef)))) (WD 33 (jI 1745937 0x8015f0a825a88415edcd85c671719c17012e00b85905789c662dcbb9c6671afbbdf5c06cc283ef) (nQU 0x1d2fae01fe8b85544866c34f5c24bbc6a898d5133133604cdc8f54e8af1551236f0dd5449fa2f77bfeb8ea8983ef))))
  ⟨⟨⟨⟨⟨⟨q0,q1⟩,⟨q2,q3⟩⟩,⟨⟨q4,q5⟩,⟨q6,q9⟩⟩⟩,⟨⟨⟨q10,q11⟩,⟨q12,q14⟩⟩,⟨⟨q15,q16⟩,⟨q17,⟨q18,q19⟩⟩⟩⟩⟩,⟨⟨⟨⟨q20,q22⟩,⟨q25,q26⟩⟩,⟨⟨q27,q28⟩,⟨q29,q30⟩⟩⟩,⟨⟨⟨q31,q32⟩,⟨q34,q39⟩⟩,⟨⟨q40,q41⟩,⟨q42,⟨q45,q47⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨q48,q49⟩,⟨extra50,uiW⟩⟩,⟨⟨ukR,uey⟩,⟨extra54,extra55⟩⟩⟩,⟨⟨⟨extra56,extra57⟩,⟨extra58,extra59⟩⟩,⟨⟨uig,extra62⟩,⟨extra63,⟨extra64,extra67⟩⟩⟩⟩⟩,⟨⟨⟨⟨extra68,extra69⟩,⟨uj4,uju⟩⟩,⟨⟨extra72,extra73⟩,⟨extra74,extra75⟩⟩⟩,⟨⟨⟨extra76,extra77⟩,⟨extra78,extra81⟩⟩,⟨⟨extra82,extra83⟩,⟨extra84,⟨extra85,extra86⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
theorem uBSr {i b v k r e w g a z u n D m t xx0 yn H feeY:ℤ}
 (ft:Frame 5 0 i b v k r e w g a z u n D)
 (mid:Middle69 i v k r e w g a)
 (ml: -i<=m) (tl: -i<=t) (rt:t+2*xx0=r) (xx:0<=xx0)
 (yn₀:0<=yn) (yn₁:yn<=1) (factor:a+m=2*t+yn)
 (special:0<g -> e=0 -> a=0 -> r<2*g -> k<r -> (r-k)%2=1 -> 2<=m)
 (par:(m-w)%2=0)
 (pay:u55 i r e w g a z u D H xx0 yn)
 (tw:(e+u)%4<=1) (yl:(if 8 <= (e+u)%16 then (-8:ℤ) else if 4 <= (e+u)%16 then -4 else 0) <= feeY)
 (odd:u=0 -> n%2=1 -> D=n-1) (nder:u=0 -> n-n%2<=D)
 (ny:u=0 -> 0<n -> 0<g -> (D+2*e)%16=0 /\ max (n+e-(n+e)%16) (n+e+2-(n+e+2)%16-4) <= feeY) :
 0<=1294*i-1452*v+363*k+888*r-443*e-4*w-726*g+363*D-41*m+363*feeY:=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ms,mt,mz,ma⟩:=mid
 norm_num at gd zd ord cs
 unfold u55 at pay
 obtain ⟨_,_,_,_,qh,qlo,qodd,qrel⟩:=pay
 dsimp only at qrel
 by_contra! bd73
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·refine uDyG (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) (H:=H) (feeY:=feeY) (remY:=((e+u)%16)) (remN:=((n+e)%16)) (remT:=((e+u)%4)) (remO:=(n%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear * - ii; omega
  ·clear * - bi; omega
  ·clear * - bn; omega
  ·clear * - vn; omega
  ·clear * - iv; omega
  ·clear * - en; omega
  ·clear * - eu; omega
  ·clear * - rn; omega
  ·clear * - ki; omega
  ·clear * - so; omega
  ·clear * - an; omega
  ·clear * - xx; omega
  ·clear * - yn₁; omega
  ·clear * - rt; omega
  ·clear * - factor; omega
  ·clear * - ord; omega
  ·clear * - lo; omega
  ·clear * - ; omega
  ·clear * - ; omega
  ·clear * - ms; omega
  ·clear * - mz; by_contra! nope; have :=mz (by omega) (by omega) (by omega); omega
  ·clear * - g0; omega
  ·clear * - wi; omega
  ·clear * - z3 vn iv ii; omega
  ·clear * - z3 vn iv ii; omega
  ·clear * - zl; omega
  ·clear * - ; omega
  ·clear * - tw; omega
  ·clear * - tw; omega
  ·clear * - yl; split_ifs at yl <;> omega
  ·clear * - yl; split_ifs at yl <;> omega
  ·clear * - yl; split_ifs at yl <;> omega
  ·clear * - mt g0 iv ii vn; by_contra! nope; have :=mt g0 (by omega); omega
  ·clear * - mt g0 iv ii vn; by_contra! nope; have :=mt g0 (by omega); omega
  ·clear * - bd73; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
 ·refine uDyH (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) (H:=H) (feeY:=feeY) (remY:=((e+u)%16)) (remN:=((n+e)%16)) (remT:=((e+u)%4)) (remO:=(n%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear * - ii; omega
  ·clear * - bn; omega
  ·clear * - iv; omega
  ·clear * - eu; omega
  ·clear * - so; omega
  ·clear * - an; omega
  ·clear * - xx; omega
  ·clear * - yn₁; omega
  ·clear * - rt; omega
  ·clear * - factor; omega
  ·clear * - ord; omega
  ·clear * - lo; omega
  ·clear * - ; omega
  ·clear * - ge gd; omega
  ·clear * - zz; omega
  ·clear * - far; omega
  ·clear * - yl; split_ifs at yl <;> omega
  ·clear * - qlo; omega
  ·clear * - qrel; omega
  ·clear * - bd73; omega
 ·refine uDyI (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) (H:=H) (feeY:=feeY) (remY:=((e+u)%16)) (remN:=((n+e)%16)) (remT:=((e+u)%4)) (remO:=(n%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear * - ii; omega
  ·clear * - bi; omega
  ·clear * - bn; omega
  ·clear * - iv; omega
  ·clear * - en; omega
  ·clear * - eu; omega
  ·clear * - rn; omega
  ·clear * - so; omega
  ·clear * - an; omega
  ·clear * - zn; omega
  ·clear * - ml; omega
  ·clear * - xx; omega
  ·clear * - yn₁; omega
  ·clear * - rt; omega
  ·clear * - factor; omega
  ·clear * - ord; omega
  ·clear * - ge gd; omega
  ·clear * - zz; omega
  ·clear * - ve iv ii; omega
  ·clear * - near; omega
  ·clear * - near; omega
  ·clear * - near; omega
  ·clear * - near; omega
  ·clear * - near iv ii; omega
  ·clear * - ; omega
  ·clear * - ; omega
  ·clear * - ; omega
  ·clear * - ; omega
  ·clear * - ; omega
  ·clear * - ; omega
  ·clear * - tw; omega
  ·clear * - tw; omega
  ·clear * - yl; split_ifs at yl <;> omega
  ·clear * - ny near ge; obtain ⟨_,_,_,uo,np,_⟩:=near; have:=ny uo np (by omega); omega
  ·clear * - ny near ge; obtain ⟨_,_,_,uo,np,_⟩:=near; have:=ny uo np (by omega); omega
  ·clear * - nder near; obtain ⟨_,_,_,uo,_,_⟩:=near; specialize nder uo; omega
  ·clear * - odd near; obtain ⟨_,_,_,uo,_,_⟩:=near; specialize odd uo; omega
  ·clear * - qlo; omega
  ·clear * - qrel; omega
  ·clear * - bd73; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh ny near ge; obtain ⟨_,_,_,uo,np,_⟩:=near; have:=ny uo np (by omega); omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
 ·refine uDyJ (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) (H:=H) (feeY:=feeY) (remY:=((e+u)%16)) (remN:=((n+e)%16)) (remT:=((e+u)%4)) (remO:=(n%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear * - ii; omega
  ·clear * - bi; omega
  ·clear * - bn; omega
  ·clear * - vn; omega
  ·clear * - iv; omega
  ·clear * - en; omega
  ·clear * - eu; omega
  ·clear * - so; omega
  ·clear * - an; omega
  ·clear * - zn; omega
  ·clear * - ml; omega
  ·clear * - xx; omega
  ·clear * - yn₀; omega
  ·clear * - yn₁; omega
  ·clear * - rt; omega
  ·clear * - factor; omega
  ·clear * - ord; omega
  ·clear * - lo; omega
  ·clear * - ; omega
  ·clear * - ge gd; omega
  ·clear * - zz; omega
  ·clear * - ve iv ii; omega
  ·clear * - high; omega
  ·clear * - high; omega
  ·clear * - high; omega
  ·clear * - high iv ii; omega
  ·clear * - high iv ii; omega
  ·clear * - ; omega
  ·clear * - tw; omega
  ·clear * - tw; omega
  ·clear * - yl; split_ifs at yl <;> omega
  ·clear * - yl; split_ifs at yl <;> omega
  ·clear * - qlo; omega
  ·clear * - qrel; omega
  ·clear * - qrel; omega
  ·clear * - bd73; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh qodd qlo; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
  ·clear * - er gd zd par qh; omega
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsZ5PayYes73
