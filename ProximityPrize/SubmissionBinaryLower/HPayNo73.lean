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
private abbrev JA:=(nN 0x3e704d)
private abbrev JB:=(nIs 0x469ac092)
private abbrev JC:=(nHt 0x2c8e79e37ce0ce048f)
private abbrev JD:=(nBm 0x4641c3cf3bf018715b2)
private abbrev JE:=(nCQ 0x1e00727f10a7)
private abbrev JF:=(nK 0x1c28c306131094c26)
private abbrev JG:=(nP 0x3851c36c31212b870c26)
set_option maxRecDepth 22000
set_option maxHeartbeats 125000000 in
private theorem uDx3 {i b v k r e w g a z u n D m t xx0 yn remG remU:ℤ}
 (q0:0 ≤ i)
 (q2:0 ≤ b)
 (q4:0 ≤ 1-i-v)
 (q6:0 ≤ 1-e)
 (q7:0 ≤ r)
 (q8:0 ≤ k+i)
 (q9:0 ≤ 2*k-w-4*v+3*i-b)
 (q10:0 ≤ a)
 (q19:u ≤ z+k-r+w∧z+k-r+w ≤ u)
 (q20:0 ≤ D+remU)
 (q22:0 ≤ 1-remU)
 (q23:0 ≤ k-a-2*g+2*w∨0 ≤ 2*k-r+2*w)
 (q25:g ≤ 0∧0 ≤ g)
 (q26:0 ≤ r+i-w)
 (q28:0 ≤ -v∨0 ≤ r-2)
 (q30:0 ≤ -v∨0 ≤ w∨0 ≤ k+w-1)
 (q31:0 ≤ D+k-r+w∨0 ≤ D-k+r-w)
 (q32:0 ≤ D+u-z-a-2*g+w+r+e+1)
 (q33:0 ≤ -1-(800*i-1452*v+400*k+800*r-400*e-775*g+400*D))
 (extra34:0 ≤ (-2)-(r-e)∨0 ≤ (r-e)-(0)):False:=by
 exact ugQ.sumFalse
  (jYH i b v k r e w g a z u n D m t xx0 yn remG remU)
  jNU
  (WD 19 (nN 0x3df027) (WD 14 (WD 16 (jI 1479816 0x98f0306be3c78f1ecfc78b1e1b57e) (WD 11 (jI 1479817 0x2dd88c70a57a31c7b3f1e2c786d5c98eb) (jI 1479817 0x2b06b63c0c71e3c7b3f1e2c786d5c98eb))) (WD 15 (jI 1311373 0x27804e6653f13f04f04f09f9df49f13f3e1e5663e03b) (WD 15 (jI 1311371 0x5f0658f18f8c798f28b0c73533e198e63e03b) (jI 1610379 0x400bc8a54af895fb1e92be561cc78f739f0f1e257e03b)))))
  ⟨⟨⟨⟨q0,q2⟩,⟨q4,⟨q6,q7⟩⟩⟩,⟨⟨q8,q9⟩,⟨q10,⟨q19,q20⟩⟩⟩⟩,⟨⟨⟨q22,q23⟩,⟨q25,⟨q26,q28⟩⟩⟩,⟨⟨q30,q31⟩,⟨q32,⟨q33,extra34⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 125000000 in
private theorem uDx4 {i b v k r e w g a z u n D m t xx0 yn remG remU:ℤ}
 (q0:0 ≤ i)
 (q2:0 ≤ b)
 (q4:0 ≤ 1-i-v)
 (q6:0 ≤ 1-e)
 (q9:0 ≤ 2*k-w-4*v+3*i-b)
 (q10:0 ≤ a)
 (q19:u ≤ z+k-r+w∧z+k-r+w ≤ u)
 (q20:0 ≤ D+remU)
 (q22:0 ≤ 1-remU)
 (q25:0 ≤ g-16)
 (q28:0 ≤ r-g)
 (q34:0 ≤ D+u-z-a-2*g+w+r+e+1)
 (q35:0 ≤ -1-(800*i-1452*v+400*k+800*r-400*e-775*g+400*D)):False:=by
 exact ugQ.sumFalse
  (jYH i b v k r e w g a z u n D m t xx0 yn remG remU)
  jNV
  (jI 1474957 0x9e31fae027f13f93c4f27c3bf32ba7c8d7401)
  ⟨⟨⟨q0,⟨q2,q4⟩⟩,⟨q6,⟨q9,q10⟩⟩⟩,⟨⟨q19,⟨q20,q22⟩⟩,⟨⟨q25,q28⟩,⟨q34,q35⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 125000000 in
private theorem uDx5 {i b v k r e w g a z u n D m t xx0 yn remG remU:ℤ}
 (q0:0 ≤ i)
 (q1:0 ≤ i-b)
 (q2:0 ≤ b)
 (q3:0 ≤ v)
 (q4:0 ≤ 1-i-v)
 (q6:0 ≤ 1-e)
 (q7:0 ≤ r)
 (q9:0 ≤ 2*k-w-4*v+3*i-b)
 (q10:0 ≤ a)
 (q11:0 ≤ z)
 (q12:0 ≤ m+i)
 (q13:0 ≤ t+i)
 (q14:0 ≤ xx0)
 (q15:0 ≤ yn)
 (q16:0 ≤ 1-yn)
 (q17:r ≤ t+2*xx0∧t+2*xx0 ≤ r)
 (q18:a+m ≤ 2*t+yn∧2*t+yn ≤ a+m)
 (q19:u ≤ z+k-r+w∧z+k-r+w ≤ u)
 (q25:0 ≤ g-16)
 (q28:k ≤ r-w∧r-w ≤ k)
 (q32:u ≤ 0∧0 ≤ u)
 (q33:0 ≤ -v∨0 ≤ r-2)
 (q34:0 ≤ D+u-z-a-2*g+w+r+e+1)
 (q35:0 ≤ -1-(800*i-1452*v+400*k+800*r-400*e-775*g+400*D))
 (extra36:0 ≤ (0)-(r-e)∨0 ≤ (r-e)-(2))
 (extra37:0 ≤ (-2)-(m-w)∨0 ≤ (m-w)-(0))
 (extra38:0 ≤ (0)-(xx0)∨0 ≤ (xx0)-(1))
 (extra39:0 ≤ (-2)-(r-e)∨0 ≤ (r-e)-(0))
 (extra40:0 ≤ (-4)-(m-w)∨0 ≤ (m-w)-(-2))
 (extra41:0 ≤ (0)-(m)∨0 ≤ (m)-(1))
 (extra42:0 ≤ (0)-(t)∨0 ≤ (t)-(1))
 (extra43:0 ≤ (0)-(m-w)∨0 ≤ (m-w)-(2))
 (extra44:0 ≤ (-1)-(k)∨0 ≤ (k)-(0))
 (extra45:0 ≤ (0)-(i)∨0 ≤ (i)-(1))
 (extra46:0 ≤ (0)-(w)∨0 ≤ (w)-(1))
 (extra47:0 ≤ (0)-(2*k-w)∨0 ≤ (2*k-w)-(1))
 (extra48:0 ≤ (-1)-(k-w)∨0 ≤ (k-w)-(0))
 (extra49:0 ≤ (0)-(v)∨0 ≤ (v)-(1))
 (extra50:0 ≤ (2)-(r-e)∨0 ≤ (r-e)-(4)):False:=by
 exact ugQ.sumFalse
  (jYH i b v k r e w g a z u n D m t xx0 yn remG remU)
  jNW
  (WD 24 (WD 25 (WD 26 (WD 27 (nN 0x3d3037) (jI 1479439 0x38f563f2181c7863c98fde3c02fe3d71e288e71e79bd8fce3f9c78197)) (WD 28 (jI 529801 0x241440602c1300797e51d8) (jI 1745678 0x163c01f8302c78e3e0f0bac7d5197a4afd785c96aef3fe3e7e17b5f5c187))) (WD 29 (WD 27 (nN 0x3d3037) (WD 21 (jI 1463690 0xc7c7800c7d063e763f3c5f63f0b1f858fc76af5) (nI 0x83082ac0a))) (WD 30 (WD 26 (WD 31 (WD 27 (nN 0x3d3037) (jI 1884944 0xc35de68cbd8570353a232f017d1979aef18cb548338cb3c5e90628cbca419abbf3197c1a7)) (WD 21 (jI 1442701 0x63d818063c31f2c7ecaf2c7c31f8c7cf0763e31f808f6ac0af) (nAg 0x81a20a9078c1e))) (nHt 0x48b1579fe2e6830f)) (WD 31 (WD 32 (jI 398345 0x71a9154744787ea603cf) (WD 33 (jI 1311503 0xb1ef1f60c063cb1f98f00ff1f6c7bc7d92658f783d8f6c79c7c1e7) (jI 1610767 0x71e34af9860063f1c79b1e74afba57c56aef17e32e295f1c784c7f78f030f))) (WD 34 (WD 21 (jI 1442828 0x4c7b818131e4c7db1fb98f563f2c7dddfb1f763e047ed582af) (nI 0x82ac0a830)) (WD 33 (nCq 0x2b02870077ff02438) (jI 1614862 0x2c79c180b1e1c7c0c7f2c7c78ff74afab1fc56aef17e32e78fb71f030f))))))) (WD 33 (WD 35 (jI 1442444 0x44afb1f812895e02395e44071fd100ef64816c402363e063) (WD 36 (jI 1704588 0x615df577c0570aef011abbc465b5df0906a32ceef5df1a2608f) (WD 37 (jI 1479819 0x31e2c780300c7a31e2c7918fced7dab863d78f018f) (WD 38 (WD 34 (jI 1611019 0x1c7878f031e10611c7838f1d6ae78cbbbbf98fe663f061f) (jI 398090 0x14808798e2ac76fe3b54227)) (jI 1442444 0x895f63f02512bc0472bc63ee3f241be8c90676b63e09b))))) (jI 1442444 0x44afb1f812895e02395e31f71f920d63e78390602363e063)))
  ⟨⟨⟨⟨⟨q0,q1⟩,⟨q2,q3⟩⟩,⟨⟨q4,q6⟩,⟨q7,⟨q9,q10⟩⟩⟩⟩,⟨⟨⟨q11,q12⟩,⟨q13,⟨q14,q15⟩⟩⟩,⟨⟨q16,q17⟩,⟨q18,⟨q19,q25⟩⟩⟩⟩⟩,⟨⟨⟨⟨q28,q32⟩,⟨q33,⟨q34,q35⟩⟩⟩,⟨⟨extra36,extra37⟩,⟨extra38,⟨extra39,extra40⟩⟩⟩⟩,⟨⟨⟨extra41,extra42⟩,⟨extra43,⟨extra44,extra45⟩⟩⟩,⟨⟨extra46,extra47⟩,⟨extra48,⟨extra49,extra50⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 125000000 in
private theorem uDx6 {i b v k r e w g a z u n D m t xx0 yn remG remU:ℤ}
 (q0:0 ≤ i)
 (q2:0 ≤ b)
 (q3:0 ≤ v)
 (q4:0 ≤ 1-i-v)
 (q6:0 ≤ 1-e)
 (q9:0 ≤ 2*k-w-4*v+3*i-b)
 (q10:0 ≤ a)
 (q20:0 ≤ D+remU)
 (q22:0 ≤ 1-remU)
 (q25:0 ≤ g-16)
 (q28:w ≤ 2*g+a-r∧2*g+a-r ≤ w)
 (q29:0 ≤ 2*r+i-4*v-w)
 (q30:0 ≤ 4*g+4*r-2*e+5*i+2-5*w)
 (q31:0 ≤ -v∨0 ≤ a-1)
 (q34:0 ≤ -1-(800*i-1452*v+400*k+800*r-400*e-775*g+400*D))
 (extra36:0 ≤ (1)-(r-k)∨0 ≤ (r-k)-(2))
 (extra38:0 ≤ (0)-(e)∨0 ≤ (e)-(1))
 (extra39:0 ≤ (-1)-(2*k-w)∨0 ≤ (2*k-w)-(0))
 (extra40:0 ≤ (0)-(i)∨0 ≤ (i)-(1))
 (extra41:0 ≤ (8)-(r-e)∨0 ≤ (r-e)-(10))
 (extra42:0 ≤ (16)-(g)∨0 ≤ (g)-(32))
 (extra43:0 ≤ (0)-(r-k)∨0 ≤ (r-k)-(1))
 (extra44:0 ≤ (0)-(2*k-w)∨0 ≤ (2*k-w)-(1))
 (extra45:0 ≤ (-1)-(r-k)∨0 ≤ (r-k)-(0)):False:=by
 exact ugQ.sumFalse
  (jYH i b v k r e w g a z u n D m t xx0 yn remG remU)
  jNX
  (WD 15 (WD 16 (jI 1180427 0x158e31e83071e71e71e58f52658ef87e3c107) (WD 17 (WD 18 (jI 262789 0xb03ddc0047) (WD 19 (jI 1880843 0x43232eabfba96927e78fcf1afeeedf39716ef7fef7700ffe780f7) (WD 20 (jI 1610633 0xb8f0c79ad5cf7730684af88cb931f8c7807f) (jI 1180427 0x171e31f31e71e71ef1ed26f6f861e3ee3c0f7)))) (WD 21 (WD 19 (jI 1749771 0x10cda0f1609c3d44627e78fcf19c3df53ef87e3a6df38117) (WD 13 (WD 22 (WD 20 (jI 1880714 0x109b41c597cf1f3c7c33e7e4e1f15f690d6e751e043) (jI 1471244 0x11a4141b13e7257ccaf99f328ca632ea32bd7f24650147)) (WD 23 (jI 1877003 0xa3c1847915095f892bf13c8a7381f9c3d1f257ee702e20781af) (jI 1614859 0x26c1898f871f0e0c3b50ec7f7a3f7687062894bb5781af))) (jI 1471755 0x10690188104f98a5032be195f2c659e32deafe57df3e7a))) (WD 13 (jI 1442828 0x134af209432bc6578caf163e32bd58fbd7f95ee63de4181af) (jI 1573900 0x19abbc82b86bbc6bbce32c6bbc520ce32debfd77b911bd7781af))))) (jI 1311244 0x6d8f81858f58f58f58f58f58f62358f7c7b1e07b))
  ⟨⟨⟨⟨q0,⟨q2,q3⟩⟩,⟨q4,⟨q6,q9⟩⟩⟩,⟨⟨q10,⟨q20,q22⟩⟩,⟨q25,⟨q28,q29⟩⟩⟩⟩,⟨⟨⟨q30,⟨q31,q34⟩⟩,⟨extra36,⟨extra38,extra39⟩⟩⟩,⟨⟨extra40,⟨extra41,extra42⟩⟩,⟨extra43,⟨extra44,extra45⟩⟩⟩⟩⟩
  (by decide +kernel)

theorem uBRq {j:ℕ} {i b v k r e w g a z u n D m t xx0 yn:ℤ}
 (ft:Frame j 0 i b v k r e w g a z u n D)
 (hj:4≤j) (mid:Middle69 i v k r e w g a)
 (ml: -i≤m) (tl: -i≤t) (rt:t+2*xx0=r) (xx:0≤xx0)
 (yn₀:0≤yn) (yn₁:yn≤1) (factor:a+m=2*t+yn)
 (special:0<g → e=0 → a=0 → r<2*g → k<r → (r-k)%2=1 → 2≤m)
 (par:(m-w)%2=0) (pay:z+a+2*g-w-r-e-1≤D+u) :
 0≤800*i-1452*v+400*k+800*r-400*e-775*g+400*D:=by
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
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh

set_option maxHeartbeats 1500000 in
theorem uZ5low76 {i b v k r e w g a z u n D m t xx0 yn H feeY:ℤ}
 (ft:Frame 5 0 i b v k r e w g a z u n D)
 (mid:Middle69 i v k r e w g a)
 (ml: -i≤m) (tl: -i≤t) (rt:t+2*xx0=r) (xx:0≤xx0)
 (yn₀:0≤yn) (yn₁:yn≤1) (factor:a+m=2*t+yn)
 (special:0<g → e=0 → a=0 → r<2*g → k<r → (r-k)%2=1 → 2≤m)
 (par:(m-w)%2=0)
 (pay:u55 i r e w g a z u D H xx0 yn)
 (tw:(e+u)%4≤1) (yl:(if 8 ≤ (e+u)%16 then (-8:ℤ) else if 4 ≤ (e+u)%16 then -4 else 0) ≤ feeY)
 (odd:u=0 → n%2=1 → D=n-1) (nder:u=0 → n-n%2≤D)
 (ny:u=0 → 0<n → 0<g → (D+2*e)%16=0 ∧ max (n+e-(n+e)%16) (n+e+2-(n+e+2)%16-4) ≤ feeY)
 (lowAt:-4≤feeY) :
 0≤28*i-54*v+14*k+32*r-16*e-28*g+14*D-m+14*feeY:=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ms,_,mz,_⟩:=mid
 norm_num at gd zd ord cs
 unfold u55 at pay
 obtain ⟨_,_,_,_,_,qlo,qodd,qrel⟩:=pay
 dsimp only at qrel
 have Dlo:-1≤D:=by clear * - lo;omega
 have mhi:m≤2*r+1:=by clear * - an rt factor xx yn₁;omega
 have payEq : a+4*xx0-yn=2*r-m := by clear * - rt factor;omega
 have payOrd :
    (D+u=z+2*g+r-w-e-m ∧ D+u≤H+g) ∨
    (H+g=D+u ∧ D+u≤z+2*g+r-w-e-m) ∨
    (H+g=z+2*g+r-w-e-m ∧ z+2*g+r-w-e-m≤D+u) := by
  rwa[show z+a+2*g-w-r+4*xx0-e-yn=z+2*g+r-w-e-m by linarith only[payEq]] at qrel
 have fee0 : (e+u)%16<4 → 0≤feeY := by
  intro h
  have no8 : ¬8≤(e+u)%16 := by clear * - h;omega
  simpa only[ite_eq_right no8, ite_eq_right (not_le_of_gt h)] using yl
 by_contra! bad
 rcases cs with ⟨g0,wi,_,z3,_⟩|⟨ge,zz,ve,far|near|high⟩
 ·have pos:0≤k+w:=by clear * - ms g0 so iv rn vn bn an;omega
  let B:=e+k-r+w
  have turn:B%4≤1:=by
   clear * - tw zd ord B
   unfold B at *
   omega
  have rebate:B%16<4→0≤feeY:=by
   intro h
   apply fee0
   clear * - h zd ord B
   unfold B at *
   omega
  have dpar:-((B-e)%2)≤D:=by
   clear * - lo zd ord B
   unfold B at *
   omega
  by_cases hv:v=0
  ·have r2:r≤2:=by clear * - hv g0 ii ki en eu Dlo mhi lowAt bad;omega
   have k5:k≤5:=by clear * - hv g0 ii rn en eu er Dlo mhi lowAt bad;omega
   have bounds:-2≤B ∧ B≤7:=by
    clear * - hv iv en eu wi pos r2 k5 B
    unfold B
    omega
   have alt:B=0∨B=1∨B=4∨B=5:=by clear * - turn bounds;omega
   have rf:r=0∨r=1∨r=2:=by clear * - rn r2;omega
   have nog:r≠1∨w≠1:=by
    by_cases hr:r=1
    ·exact Or.inr (mz g0 hr)
    ·exact Or.inl hr
   have fees:B≤1→0≤feeY:=by
    intro h
    exact rebate (by clear * - h bounds turn;omega)
   clear * - B g0 hv ii iv er en eu ki wi par mhi bad dpar Dlo lowAt fees nog rf alt
   have ed:e=r%2:=by clear * - er en eu;omega
   rcases rf with rr|rr|rr <;> rcases alt with bb|bb|bb|bb <;>
     rw[rr] at ed <;> norm_num at ed <;>
     rw[bb,ed] at dpar <;> norm_num at dpar
   all_goals
    try have f0:=fees (by clear * - bb;omega)
    omega
  have h1:v=1:=by clear * - hv vn ii iv;omega
  obtain ⟨rv,wv,_⟩:=z3 h1
  have i0:i=0:=by clear * - ii iv h1;omega
  have k2:2≤k:=by clear * - h1 i0 pos so bn;omega
  have rb:r≤3:=by clear * - g0 h1 i0 rv k2 eu Dlo mhi lowAt bad;omega
  have kb:k≤4:=by clear * - g0 h1 i0 rv rb er en eu Dlo mhi lowAt bad;omega
  have bounds:-2≤B ∧ B≤2:=by
   clear * - rv rb er en eu pos wv kb B
   unfold B
   omega
  have f0:=rebate (by clear * - bounds turn;omega)
  clear * - g0 h1 i0 rv rb k2 en eu Dlo mhi bad f0
  omega
 ·obtain ⟨rg,wb,_,_,_⟩:=far
  have big:32≤g:=by clear * - gd ge;omega
  rcases wb with gw|gr
  ·clear * - ii bn vn iv eu so Dlo mhi lowAt bad rg gw big
   omega
  ·clear * - ii vn iv eu ki Dlo mhi lowAt bad gr big
   omega
 ·obtain ⟨kr,lg,vr,uz,np,opts⟩:=near
  have g32:32≤g:=by clear * - ge gd;omega
  obtain ⟨nc,nf⟩:=ny uz np (by clear * - ge;omega)
  have fl:=le_trans (le_max_left _ _) nf
  have fr:=le_trans (le_max_right _ _) nf
  have fee13:n+e-13≤feeY:=by clear * - fl fr;omega
  have dn:n≤D+1:=by have h:=nder uz;clear * - h;omega
  have ks:3*k≥r+4*v-3*i+b:=by clear * - kr so;omega
  have me:m≤2*r+1-a:=by clear * - payEq xx yn₁;omega
  have bc:28*i-54*v+14*k+30*r-16*e-28*g+14*D+14*feeY+a-1<0:=by
   clear * - me bad;omega
  have rg:r≤11 ∧ 2*g-r-i≤2*n:=by
   rcases opts with na|na
   ·have na':a+2*g+k-2*r≤n:=by clear * - na kr;omega
    exfalso
    by_cases hr:r≤g
    ·linarith only[ii,iv,vn,eu,en,an,bn,g32,bc,ks,fee13,dn,na',hr]
    ·linarith only[ii,iv,vn,eu,en,an,bn,g32,bc,ks,fee13,dn,np,hr]
   refine ⟨?_,by clear * - na;omega⟩
   by_contra! hr
   linarith only[ii,iv,vn,eu,en,an,bn,bc,ks,fee13,dn,na,
     show 12≤r by omega]
  have gg:g≤D+2*e:=by clear * - gd nc dn rg ii iv vn en;omega
  have gf:g-16≤feeY:=by clear * - gd fl rg ii iv vn en;omega
  have f0:g≤n+e→g≤feeY:=by
   intro h
   clear * - h gd fl
   omega
  have f4:g-2≤n+e→g-4≤feeY:=by
   intro h
   clear * - h gd fr
   omega
  have ev:v≤e:=by
   by_cases hv:v=1
   ·have he:=ve hv
    clear * - hv he;omega
   clear * - hv ii iv vn en
   omega
  by_cases first:r≤1
  ·have fp:=f0 (by clear * - first rg ii iv vn er en eu rn;omega)
   have vv:v=0:=by
    by_contra! hv
    have h1:v=1:=by clear * - hv ii iv vn;omega
    have hv':=vr h1
    clear * - hv' first
    omega
   by_cases hh:D≥g
   ·clear * - first fp hh ks kr ii bn vv iv rn en eu er mhi par bad
    omega
   have de:D=g-2*e:=by clear * - hh gg nc gd en eu;omega
   have dev:r=0∨r=1:=by clear * - first rn;omega
   rcases dev with dev|dev
   ·clear * - dev de hh en eu er
    omega
   have splitD:D+u<z+2*g+r-w-e-m:=by clear * - dev de g32 zz uz kr ks ii iv vn en eu bn mhi;omega
   have step:1≤xx0:=by
    clear * - payOrd splitD qlo gg de uz dev er eu en
    omega
   have tight:m≤ -1:=by clear * - step dev payEq an yn₁;omega
   clear * - dev tight de fp ks ii bn vn iv vr rn en eu ev er bad
   omega
  by_cases low:r≤5
  ·have fp:=f4 (by clear * - low rg ii iv vn er en eu;omega)
   by_cases hot:r=3 ∧ v=1
   ·have fl':=f0 (by clear * - hot rg ii iv vn ev eu;omega)
    clear * - hot fl' gg ks ii bn vn iv ev en eu an bc
    omega
   clear * - low first hot fp gg ks ii bn iv vn ev en eu er an bc
   omega
  by_cases six:r=6
  ·have e0:e=0:=by clear * - six er en eu;omega
   have ne:g-2≤n:=by
    by_contra! h
    have nn:n=g-3:=by clear * - h six rg ii iv vn;omega
    have dv:=odd uz (by clear * - nn gd;omega)
    clear * - dv nn gg e0
    omega
   have f6:=f4 (by clear * - ne e0;omega)
   clear * - six e0 f6 gg ks ii bn vn ev an bc
   omega
  by_cases seven:r=7
  ·by_cases i0:i=0
   ·have f7:=f4 (by clear * - i0 seven rg er en eu;omega)
    clear * - seven i0 f7 gg ks ii bn vn iv ev en eu an bc
    omega
   have unit:i=1 ∧ v=0 ∧ e=1:=by clear * - i0 seven ii iv vn er en eu;omega
   by_cases de:D=g-2
   ·have splitD:D+u<z+2*g+r-w-e-m:=by clear * - seven de unit g32 zz uz kr ks bn mhi;omega
    have qx:1≤xx0:=by clear * - payOrd splitD qlo de uz;omega
    have tight:m≤11:=by clear * - qx seven payEq an yn₁;omega
    clear * - seven de tight unit gf ks bn bad
    omega
   have Dlarge:g+14≤D:=by clear * - de gg nc gd unit;omega
   clear * - seven gf Dlarge unit ks bn an bc
   omega
  clear * - seven six low gf gg ks ii bn vn iv ev en eu er an bc
  omega
 ·obtain ⟨wm,wv,wp,va⟩:=high
  have big:32≤g:=by clear * - ge gd;omega
  by_cases many:64≤g
  ·by_cases large:96≤g
   ·clear * - large wm wv wp so an bn ii vn iv eu Dlo mhi lowAt bad
    omega
   have g64:g=64:=by clear * - many large gd;omega
   have rlo:43≤r:=by clear * - g64 wm wv an ii iv vn;omega
   by_cases r43:r=43
   ·have v0:v=0:=by clear * - r43 g64 wm wv an ii iv vn;omega
    clear * - r43 g64 wm wv so an bn ii iv v0 eu Dlo mhi lowAt bad
    omega
   have r44:44≤r:=by clear * - rlo r43;omega
   linarith only[g64,wm,wv,so,an,bn,ii,vn,iv,eu,Dlo,mhi,lowAt,bad,r44]
  have g32:g=32:=by clear * - big many gd;omega
  have rb:r≤24:=by clear * - g32 wm wv so an bn ii vn iv eu Dlo mhi lowAt bad;omega
  have rl:21≤r:=by clear * - wm wv g32 an ii iv vn;omega
  have u35:35≤u:=by
   clear * - g32 wm ord zz rb so bn ii vn iv an
   omega
  have small:D+u≤z+2*g+r-w-e-m→8≤xx0:=by
   intro h
   have de:D+u≤4*xx0-yn-e:=by clear * - h wm payEq zz;omega
   clear * - de u35 Dlo yn₀ en
   omega
  have xc:8≤xx0:=by
   rcases payOrd with ⟨heq,_⟩|⟨_,hb⟩|⟨heq,_⟩
   ·exact small heq.le
   ·exact small hb
   have hh:H=4*xx0-yn-e-32:=by clear * - heq g32 wm payEq zz;omega
   have x7:7≤xx0:=by clear * - hh qlo yn₀ en;omega
   by_contra! h
   have value:xx0=7:=by clear * - x7 h;omega
   have q:=qodd (by rw[value];decide) (by rw[value,g32];decide) (by rw[value];decide)
   clear * - q hh x7 h yn₁ eu
   omega
  have mm:m≤2*r-31:=by clear * - payEq xc an yn₁;omega
  by_cases b21:r=21
  ·have z1:i=1 ∧ v=0 ∧ e=1 ∧ a=0 ∧ w=43:=by clear * - b21 g32 wm wv ii iv vn en eu er an;omega
   have kl:21≤k:=by clear * - z1 g32 zz b21 ord so bn tw;omega
   clear * - b21 g32 z1 kl mm Dlo lowAt bad
   omega
  by_cases b22:r=22
  ·clear * - b22 g32 wm wv ii iv vn en eu er ve an so bn mm Dlo lowAt bad
   omega
  clear * - b21 b22 rl rb g32 wm wv ii iv vn en eu er an so bn mm Dlo lowAt bad
  omega

set_option maxRecDepth 6600 in
set_option maxHeartbeats 4000000 in
theorem uZ5high76 {i b v k r e w g a z u n D m t xx0 yn H feeY:ℤ}
 (ft:Frame 5 0 i b v k r e w g a z u n D)
 (mid:Middle69 i v k r e w g a)
 (ml: -i≤m) (tl: -i≤t) (rt:t+2*xx0=r) (xx:0≤xx0)
 (yn₀:0≤yn) (yn₁:yn≤1) (factor:a+m=2*t+yn)
 (special:0<g → e=0 → a=0 → r<2*g → k<r → (r-k)%2=1 → 2≤m)
 (par:(m-w)%2=0)
 (pay:u55 i r e w g a z u D H xx0 yn)
 (tw:(e+u)%4≤1) (yl:(if 8 ≤ (e+u)%16 then (-8:ℤ) else if 4 ≤ (e+u)%16 then -4 else 0) ≤ feeY)
 (odd:u=0 → n%2=1 → D=n-1) (nder:u=0 → n-n%2≤D)
 (ny:u=0 → 0<n → 0<g → (D+2*e)%16=0 ∧ max (n+e-(n+e)%16) (n+e+2-(n+e+2)%16-4) ≤ feeY) (mod8At:(e+u)%8≤1) :
 0≤14*i-33*v+7*k+24*r-11*e-4*w-13*g+7*D-3*m+6*feeY:=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ms,mt,mz,ma⟩:=mid
 norm_num at gd zd ord cs
 unfold u55 at pay
 obtain ⟨_,_,_,_,qh,qlo,qodd,qrel⟩:=pay
 dsimp only at qrel
 have fy:-8≤feeY:=by clear * - yl;split_ifs at yl<;>omega
 have hn:-1≤D:=by clear * - lo;omega
 have me:m≤2*r+1-a:=by clear * - factor rt yn₁ xx;omega
 have cap:g=0∨32≤g:=by clear * - gd cs;rcases cs with h|h <;> omega
 by_contra! bd73
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·have mx:=mz g0
  have law:(e+k-r+w≤ -7 ∨ 8≤e+k-r+w) ∨ (0≤e+k-r+w ∧ e+k-r+w≤1 ∧ 0≤feeY):=by
   clear * - mod8At yl zd ord
   split_ifs at yl <;>omega
  have pos:0≤k+w:=by clear * - ms g0 so iv rn vn bn an;omega
  have one:v=0 ∨ (v=1 ∧ 2≤r ∧ w≤0):=by
   clear * - ii iv vn z3
   by_cases h:v=1
   ·exact .inr ⟨h,(z3 h).1,(z3 h).2.1⟩
   left;omega
  have d0:k+w=0 → r=0 → 0≤D:=by clear * - lo ord zd;omega
  clear * - d0 ii vn iv en eu er rn so bn an par g0 wi one mx me hn fy law pos bd73
  have ep:e≤r ∧ (2≤r → e≤r-2):=by omega
  have wm:w≤ i → 11*w+3*m≤6*r+14*i:=by
   intro he
   by_cases h:w=0
   ·have ht:m≤2*r:=by omega
    omega
   omega
  rcases law with (neg|big)|⟨d00,d1,yp⟩
  ·omega
  ·by_cases hr:r=0
   ·have h:=wm (by omega)
    omega
   by_cases ho:r=1
   ·by_cases hi:w≤ i
    ·omega
    have we:w=2:=by have h:w≠1:=mx ho;omega
    have me2:m≤2:=by omega
    omega
   rcases one with v0|vv <;>omega
  ·rcases one with v0|vv
   ·by_cases hr:2≤r
    ·omega
    by_cases hr1:r=1
    ·have h:w≠1:=mx hr1
     have he:=wm (by omega)
     omega
    have hr0:r=0:=by omega
    have he:=wm (by omega)
    have dx:k+w=0 → 0≤D:=fun q=>d0 q hr0
    by_cases h0:k+w=0
    ·have:=dx h0;omega
    omega
   ·omega
 ·obtain ⟨gr,_,_,_,wr⟩:=far
  clear * - ge cap gr wr ii bn iv so eu an me hn fy bd73
  omega
 ·obtain ⟨kw,gd0,vr,uu,np,alt⟩:=near
  obtain ⟨dy,hfy⟩:=ny uu np (by clear * - ge;omega)
  have dn:=nder uu
  have fl:=le_trans (le_max_left _ _) hfy
  have fr:=le_trans (le_max_right _ _) hfy
  have ag:32≤g:=by clear * - cap ge;omega
  have cp:n+e-13≤feeY:=by clear * - fl fr;omega
  have sn:n≤D+1:=by clear * - dn;omega
  have bw:3*w≤2*r+3*i-4*v:=by clear * - kw so bn;omega
  have sh:14*i-33*v+25*r-11*w-11*e-13*g+7*D-3+6*feeY<0:=by clear * - kw an me bd73;omega
  have rg:r≤11 ∧ 2*g-r-i≤2*n:=by
   clear * - ii iv vn eu en rn ag cp sn bw sh alt an np
   rcases alt with ha|hb <;>omega
  have gg:g≤D+2*e:=by clear * - gd dy sn rg ii iv vn en;omega
  have gf:g-16≤feeY:=by clear * - gd fl rg ii iv vn en;omega
  have gm:r=7 → v=1 → g-4≤feeY:=by clear * - gd fr rg ii iv vn en er;omega
  have fs:2≤r → r≤5 → g-4≤feeY:=by clear * - gd fr rg ii iv vn en er;omega
  have ft:r≤1 ∨ r=3 ∧ v=1 → g≤feeY:=by clear * - gd fl rg ii iv vn en er;omega
  have ev:v=0 ∨ (2≤r ∧ e=1):=by
   clear * - vr ve ii iv vn
   by_cases h:v=1
   ·exact .inr ⟨vr h,ve h⟩
   left;omega
  clear * - ii vn iv en eu rn er par an kw me bw sh gg gf gm fs ft ev bd73
  by_cases hr:r≤1
  ·have wm:11*w+3*m≤6*r+14*i:=by
    have wi:w≤ i:=by omega
    by_cases h:w=0
    ·have ht:m≤2*r:=by omega
     omega
    omega
   have he:=ft (.inl hr)
   omega
  by_cases h5:r≤5
  ·have he:=fs (by omega) h5
   by_cases h3:r=3 ∧ v=1
   ·have he':=ft (.inr h3)
    omega
   omega
  by_cases h7:r=7 ∧ v=1
  ·have he:=gm h7.1 h7.2
   omega
  omega
 ·obtain ⟨hw,wr,w5,av⟩:=high
  have g32:32≤g:=by clear * - cap ge;omega
  have cr:2*g+a-i+4*v≤3*r:=by clear * - wr hw;omega
  have cw:6*g+5*a+2*e-5*i-2≤9*r:=by clear * - w5 hw;omega
  have cu:6*g+3*a-5*r+4*v-3*i≤2*u:=by clear * - hw so bn ord zz;omega
  have lh:14*i-33*v+7*(D+u)+36*r-11*e-35*g-8*a+12*xx0-3*yn-48<0:=by
   clear * - bd73 ord zz hw rt factor fy
   omega
  have qt:4*xx0-e-yn<D+u:=by
   linarith only [ii,iv,vn,eu,en,an,g32,cr,cu,lh,hn,yn₀,yn₁]
  have q:H+g=4*xx0-e-yn:=by clear * - qrel hw zz qt;omega
  have ye:yn=e:=by clear * - q qh gd yn₀ yn₁ eu en;omega
  have xl:g+2*e-1≤5*xx0:=by clear * - qlo q ye;omega
  have x8:g=32 → 8≤xx0:=by
   clear * - q qodd xl ye eu en
   intro h
   by_contra! bad
   have he:=qodd (by omega) (by omega) (by omega)
   omega
  have ls:7*i-38*v+37*r-28*g+5*a+24*xx0-28*e-110<0:=by clear * - cu lh hn ye;omega
  have la: -16*i+34*v-10*g+52*a+72*xx0-84*e-330<0:=by clear * - cr ls;omega
  have cap:g=32∨g=64:=by
   clear * - ii vn iv an en eu gd g32 la xl
   by_cases h:g≤96
   ·by_cases he:e=1 <;>omega
   omega
  have vl:v≤e:=by
   clear * - ii iv vn en ve
   by_cases hv:v=1
   ·have:=ve hv;omega
   omega
  rw[ye] at lh
  clear * - ii vn iv en eu er an cr cw cu lh hn xl x8 ls cap vl mod8At
  rcases cap with gg|gg
  ·have lw:e+u≤41 ∨ 48≤e+u:=by clear * - mod8At;omega
   have xg:=x8 gg
   have rr:r=21∨r=22∨r=23∨r=24:=by clear * - gg ii vn iv an cr ls xg eu;omega
   clear * - gg rr ii iv vn en eu er an cr cw cu lh hn xg vl lw
   rcases rr with rr|rr|rr|rr <;>omega
  ·have lw:e+u≤81 ∨ 88≤e+u:=by clear * - mod8At;omega
   have xg:13≤xx0:=by clear * - gg en xl;omega
   have rr:r=43∨r=44:=by clear * - gg ii vn iv an cr ls xg eu;omega
   clear * - gg rr ii iv vn en eu er an cr cw cu lh hn xg vl lw
   rcases rr with rr|rr <;>omega

set_option maxHeartbeats 5000000 in
theorem uZ5high78 {i b v k r e w g a z u n D m t xx0 yn H feeY:ℤ}
 (ft:Frame 5 0 i b v k r e w g a z u n D)
 (mid:Middle69 i v k r e w g a)
 (ml: -i≤m) (tl: -i≤t) (rt:t+2*xx0=r) (xx:0≤xx0)
 (yn₀:0≤yn) (yn₁:yn≤1) (factor:a+m=2*t+yn)
 (special:0<g → e=0 → a=0 → r<2*g → k<r → (r-k)%2=1 → 2≤m)
 (par:(m-w)%2=0)
 (pay:u55 i r e w g a z u D H xx0 yn)
 (tw:(e+u)%4≤1) (yl:(if 8 ≤ (e+u)%16 then (-8:ℤ) else if 4 ≤ (e+u)%16 then -4 else 0) ≤ feeY)
 (odd:u=0 → n%2=1 → D=n-1) (nder:u=0 → n-n%2≤D)
 (ny:u=0 → 0<n → 0<g → (D+2*e)%16=0 ∧ max (n+e-(n+e)%16) (n+e+2-(n+e+2)%16-4) ≤ feeY) (mod8At:(e+u)%8≤1) :
 0≤14*i-34*v+7*k+24*r-11*e-4*w-13*g+7*D-3*m+6*feeY:=by
 have old:=uZ5high76 ft mid ml tl rt xx yn₀ yn₁ factor special par pay tw yl odd nder ny mod8At
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 norm_num at gd zd ord cs
 by_cases vv:v=1
 swap
 ·clear * - ii iv vv old;omega
 have iz:i=0:=by clear * - vv ii iv;omega
 have sk:4≤2*k-w:=by clear * - so vv iz bn;omega
 have hn:-1≤D:=by clear * - lo;omega
 have fy:-8≤feeY:=by clear * - yl;split_ifs at yl<;>omega
 have me:m≤2*r+1-a:=by clear * - factor rt yn₁ xx;omega
 by_contra! bad
 have eq:7*k+24*r-11*e-4*w-13*g+7*D-3*m+6*feeY=33:=by
  clear * - iz vv old bad;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·have law:(e+k-r+w≤ -7 ∨ 8≤e+k-r+w) ∨ (0≤e+k-r+w ∧ e+k-r+w≤1 ∧ 0≤feeY):=by
   clear * - mod8At yl zd ord
   split_ifs at yl <;>omega
  obtain ⟨hr,hw,_⟩:=z3 vv
  have pos:0≤k+w:=by
   by_cases neg:w<0
   ·have p:=zero neg
    clear * - p;omega
   ·clear * - neg sk;omega
  have ep:e≤r-2:=by clear * - eu en er hr;omega
  rcases law with (h|h)|⟨h,_,pay0⟩
  ·linarith only [eq,hn,me,an,fy,g0,hw,eu,en,pos,h]
  ·linarith only [eq,hn,me,an,fy,g0,hw,hr,ep,h]
  ·linarith only [eq,hn,me,an,pay0,g0,hw,hr,ep,h]
 ·obtain ⟨gr,_,_,_,wr⟩:=far
  have g32:32≤g:=by clear * - gd ge;omega
  have ev:=ve vv
  clear * - g32 gr wr iz sk an me fy hn eq ev
  omega
 ·obtain ⟨kw,gd0,vr,uu,np,alt⟩:=near
  have ev:=ve vv
  have hr:=vr vv
  obtain ⟨dy,hfy⟩:=ny uu np (by clear * - ge;omega)
  have dn:=nder uu
  have fl:=le_trans (le_max_left _ _) hfy
  have fr:=le_trans (le_max_right _ _) hfy
  have cp:n-12≤feeY:=by clear * - fl fr ev;omega
  have sn:n≤D+1:=by clear * - dn;omega
  have bw:3*w≤2*r-4:=by clear * - sk kw;omega
  have sh:25*r-11*w-13*g+7*D+6*feeY≤47:=by clear * - kw an me ev eq;omega
  have h1:25*r-11*w-13*g+13*n≤126:=by clear * - cp sn sh;omega
  have g32:32≤g:=by clear * - gd ge;omega
  have rg:r≤9 ∧ 2*g-r≤2*n:=by
   clear * - g32 bw h1 alt iz an np
   rcases alt with ha|hb <;>omega
  have gg:g≤D+2:=by clear * - gd dy ev sn rg;omega
  have ro:r%2=1:=by clear * - ev er;omega
  by_cases h3:r≤3
  ·have he:g≤feeY:=by clear * - gd fl ev rg h3;omega
   clear * - gg bw hr ro sh he;omega
  by_cases h7:r≤7
  ·have he:g-4≤feeY:=by clear * - gd fr ev rg h7;omega
   clear * - gg bw ro h3 sh he;omega
  have he:g-16≤feeY:=by clear * - rg cp;omega
  have r9:9≤r:=by clear * - ro h7;omega
  linarith only [gg,bw,r9,sh,he]
 ·obtain ⟨hw,wr,w5,av⟩:=high
  have ev:=ve vv
  have av1:=av vv
  have g32:32≤g:=by clear * - gd ge;omega
  have cr:2*g+5≤3*r:=by clear * - wr hw iz vv av1;omega
  have cu:6*g+7-5*r≤2*u:=by clear * - hw av1 sk ord zz;omega
  have lh:7*(D+u)+36*r-35*g+12*xx0-3*yn≤100:=by
   clear * - eq ord zz hw rt factor fy ev av1;omega
  have qt:4*xx0-1-yn<D+u:=by linarith only [g32,cr,cu,lh,hn]
  unfold u55 at pay
  obtain ⟨_,_,_,_,qh,qlo,qodd,qrel⟩:=pay
  dsimp only at qrel
  have q:H+g=4*xx0-1-yn:=by clear * - qrel hw zz qt ev;omega
  have xl:g≤5*xx0:=by clear * - qlo q yn₀;omega
  have ls:37*r-28*g+24*xx0≤171:=by clear * - cu lh hn yn₁;omega
  have gg:g=32 ∨ g=64:=by clear * - g32 gd cr ls xl;omega
  have rr:g=32 ∧ r=23:=by
   clear * - gg cr ls xl er ev
   rcases gg with gg|gg <;>omega
  have uu:47≤u:=by clear * - rr cu mod8At ev;omega
  clear * - rr uu hn lh xl yn₁;omega

end ProximityPrize.SubmissionBinaryLower.T60
end ProofsZ5PayYes73
