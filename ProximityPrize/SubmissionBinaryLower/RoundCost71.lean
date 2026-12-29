import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Round71
import ProximityPrize.SubmissionBinaryLower.TMiddle69
import ProximityPrize.SubmissionBinaryLower.TerminalCompanion6407
set_option Elab.async false
set_option linter.all false
open ProximityPrize.SubmissionBinaryLower.CutSumF
private abbrev _q0:=(_p (_s _v11 (_m 4 _v2)))
private abbrev _q1:=(_p (_s (_s (_a (_s (_s (_m 2 _v0) _v7) (_m 4 _v8)) (_m 3 _v1)) _v10) (_m 3 _v2)))
private abbrev _q2:=(_p (_a _v5 (_n 2)))
private abbrev _q3:=(_p (_s (_s (_n 1) _v1) _v8))
private abbrev _q4:=(_p (_s (_a (_s (_s (_m 2 _v0) _v7) (_m 4 _v8)) (_m 3 _v1)) _v10))
private abbrev _q5:=(_p (_a (_s (_a _v9 (_a (_a (_s _v0 _v3) _v7) _v4)) (_m 4 _v12)) _v4))
private abbrev _q6:=(_p (_s (_a (_s (_a _v9 (_n 2)) (_a (_a (_s _v0 _v3) _v7) _v4)) (_m 4 _v12)) _v4))
private abbrev _q7:=(_p (_s (_a _v5 (_m 2 (_a (_a (_s _v0 _v3) _v7) _v4))) (_m 8 _v12)))
private abbrev _q8:=(_p (_s (_n 1) _v4))
private abbrev _q9:=(_p (_s _v6 (_n 32)))
private abbrev _q10:=(_p (_s (_n (-1)) (_a (_s (_a (_a (_s (_a (_s (_s (_s (_a (_m 38 _v0) (_m 24 _v3)) (_m 10 _v4)) (_m 6 _v7)) (_m 32 _v6)) (_m 75 _v1)) (_m 75 _v8)) (_m 13 _v9)) (_m 5 _v5)) (_m 75 _v2)) (_m 15 _v14))))
private abbrev _q11:=(_p (_s (_a _v0 _v1) (_m 2 _v2)))
private abbrev _q12:=(_p (_a (_s (_a _v0 _v1) (_m 3 _v2)) (_m 2 _v13)))
private abbrev _q13:=(_p (_a (_s (_s (_a (_s (_s (_m 2 _v0) _v7) (_m 4 _v8)) (_m 3 _v1)) _v10) (_m 4 _v2)) (_m 2 _v13)))
private abbrev _q14:=(_al (_p (_g _v2)) (_p (_g _v8)))
private abbrev _q15:=(_p (_s (_n (-1)) (_s (_a (_a (_s (_s (_a (_s (_s (_s (_a (_m 359 _v0) (_m 122 _v3)) (_m 43 _v4)) (_m 68 _v7)) (_m 219 _v6)) (_m 662 _v1)) (_m 160 _v10)) (_m 578 _v8)) (_m 79 _v9)) (_m 140 _v5)) (_m 1003 _v2))))
private abbrev _q16:=(_p (_s (_s _v3 _v4) (_m 2 _v16)))
private abbrev _q17:=(_p (_g (_s (_s _v3 _v4) (_m 2 _v16))))
private abbrev _q18:=(_p (_a (_s (_n 1) (_a (_a (_s _v0 _v3) _v7) _v4)) (_m 4 _v12)))
private abbrev _q19:=(_p (_s (_s (_a (_s _v3 (_m 3 _v2)) _v2) (_m 2 _v13)) _v4))
private abbrev _q20:=(_al (_p (_s (_s (_a _v0 _v1) (_m 2 _v2)) (_n 1))) (_p (_s (_s (_m 2 _v2) _v0) _v1)))
private abbrev _q21:=(_al (_p (_g _v8)) (_p (_s _v4 (_n 1))))
private abbrev _q22:=(_p (_a (_s (_n 5) (_a (_a (_s _v0 _v3) _v7) _v4)) (_m 8 _v15)))
private abbrev _q23:=(_p (_s (_a _v14 (_a (_a (_s _v0 _v3) _v7) _v4)) (_m 8 _v15)))
private abbrev _q24:=(_p (_a (_s (_a _v14 (_a (_a (_s _v0 _v3) _v7) _v4)) (_m 4 _v12)) (_n 4)))
private abbrev _q25:=(_al (_p (_a (_s (_s _v0 _v11) (_m 2 _v6)) (_m 2 _v7))) (_p (_a (_s (_m 2 _v0) _v3) (_m 2 _v7))))
private abbrev _q26:=(_al (_p (_g _v8)) (_bo (_p (_s _v3 (_n 2))) (_p (_g _v7))))
private abbrev _q27:=(_al (_p (_a (_s (_a _v9 _v0) _v3) _v7)) (_p (_s (_a (_s _v9 _v0) _v3) _v7)))
private abbrev _q28:=(_al (_p (_g _v8)) (_al (_bo (_p (_a (_s _v0 (_n 1)) (_m 2 _v7))) (_p (_s (_s (_n 1) _v0) (_m 2 _v7)))) (_p (_a (_s (_s (_m 2 _v0) (_n 2)) _v3) (_m 2 _v7)))))
private abbrev _q29:=(_p (_s (_s (_s (_a (_s (_m 3 _v0) _v3) (_m 3 _v1)) (_m 4 _v8)) _v10) (_m 3 _v2)))
private abbrev _q30:=(_p (_a (_s (_s (_s (_a (_s (_m 3 _v0) _v3) (_m 3 _v1)) (_m 4 _v8)) _v10) (_m 4 _v2)) (_m 2 _v13)))
private abbrev _q31:=(_al (_p (_a (_s _v5 _v6) (_m 2 _v4))) (_p (_s (_a (_s _v5 (_m 2 _v9)) _v6) (_m 2 _v4))))
private abbrev _q32:=(_al (_p (_a (_a (_s (_s _v17 _v11) (_m 2 _v6)) _v7) _v3)) (_p (_a (_a (_s (_s (_m 2 _v17) (_m 2 _v6)) (_m 3 _v2)) _v3) _v1)))
private abbrev _q33:=(_p (_s (_a (_a (_s (_a (_m 4 _v6) (_m 4 _v3)) (_m 2 _v4)) (_m 5 _v1)) (_n 2)) (_m 5 _v7)))
private abbrev _q34:=(_al (_p (_s (_m 2 _v13) _v2)) (_p (_s (_s _v2 (_m 2 _v13)) (_n 1))))
private abbrev _q35:=(_p (_a (_s (_a (_s _v3 (_m 3 _v2)) _v4) _v2) (_m 2 _v13)))
private abbrev _q36:=(_al (_p (_a (_g (_a (_a (_s _v0 _v3) _v7) _v4)) (_m 4 _v12))) (_p (_a (_s (_n 1) (_a (_a (_s _v0 _v3) _v7) _v4)) (_m 8 _v15))))
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.T60
set_option maxHeartbeats 9000000
set_option maxRecDepth 9000
variable {i b v k r e w g a z u n D c y zh : ℤ}
theorem uAsV (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%4 <= 1) (yl: -2*((e+u)%2) <= y)
 (ny:u=0 -> 0<n -> 0<g -> n-n%2 <= D /\ D-8 <= y /\ (g-2*e <= y \/ 2*D-g+2*e <= y))
 (no:0<g -> i<=e) (ca:4*c+c%2<=a) (cn:0<=c) (ck:2*c+c%2<=k+i) (cw:3*c+c%2<=2*k-w+3*i-b-4*v)
 (cr:3*c<=r) (cv:c=0\/v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g -> r+i<2*g+3*c -> w+r<a+2*g -> u=0 /\ 0<n /\
   (a+2*g-w-r<=n \/ 2*g+3*c-r-i<=2*n))
 (site:g=0 -> i+v>0 -> e=0)
 (zr:Z5.usl false (e+u) (zh+(e+u)))
 (sn:u=0 -> 0<n -> 0<g -> Z5.usl false (e+n) (zh+e)) :
 75*c <= 38*k+24*r-10*e-6*w-32*g+75*i-75*v+13*D+5*y+15*zh:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord cs gd zd
 have shift:=mid.shift
 have three:=mid.three
 have large:=mid.large
 simp [Z5.usl] at zr
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz0,ve,ht⟩
 .have h0 : 0 <= i := by clear * - ii;omega
  have h2 : 0 <= b := by clear * - bn;omega
  have h3 : 0 <= v := by clear * - vn;omega
  have h4 : 0 <= 1-i-v := by clear * - iv;omega
  have h5 : 0 <= e := by clear * - en;omega
  have h6 : 0 <= 1-e := by clear * - eu;omega
  have h8 : 0 <= k+i := by clear * - ki;omega
  have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 <= a := by clear * - an;omega
  have h12 : 0 <= a-4*c := by clear * - ca;omega
  have h13 : 0 <= k+i-2*c := by clear * - ck;omega
  have h14 : 0 <= r-3*c := by clear * - cr;omega
  have h15 : 0 <= 2*k-w-4*v+3*i-b-3*c := by clear * - cw;omega
  have h16 : 0 <= r-e-2*((r-e)/2) /\ 0 <= -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h17 : 0 <= r-e := by clear * - er rn en eu;omega
  have h18 : 0 <= c-2*(c/2) /\ 0 <= 1-c+2*(c/2) := by clear * - cn;omega
  have h19 : 0 <= k+i-3*c+2*(c/2) := by clear * - ck;omega
  have h21 : 0 <= 2*k-w-4*v+3*i-b-4*c+2*(c/2) := by clear * - cw;omega
  have h22 : 0 <= -c \/ 0 <= -v := by clear * - cv;omega
  have h23 : 0 <= -c \/ 0 <= k+i-3 \/ 0 <= c-2 := by clear * - ck;omega
  have h25 : 0 <= (k-r+w+e)-4*((k-r+w+e)/4) /\ 0 <= 1-(k-r+w+e)+4*((k-r+w+e)/4) := by clear * - tw ord zd;omega
  have h26 : 0 <= (k-r+w+e)-8*((k-r+w+e)/8) /\ 0 <= 5-(k-r+w+e)+8*((k-r+w+e)/8) := by clear * - tw ord zd;omega
  have h28 : 0 <= D+(k-r+w+e)-4*((k-r+w+e)/4)+e /\ 0 <= D+2-(k-r+w+e)+4*((k-r+w+e)/4)-e := by clear * - lo tw ord zd en eu;omega
  have h29 : 0 <= y+2*(k-r+w+e)-8*((k-r+w+e)/4) := by clear * - yl tw ord zd;omega
  have h30 : 0 <= y+2 := by clear * - yl;omega
  have h31 : 0 <= zh+(k-r+w+e)-8*((k-r+w+e)/8) := by clear * - zr ord zd;omega
  have h32 : 0 <= zh+5 := by clear * - zr tw ord zd;omega
  have h33 : 0 <= zh+(k-r+w+e)-4*((k-r+w+e)/4)+4 := by clear * - zr tw ord zd;omega
  have h34 : 0 <= k-a-2*g+2*w \/ 0 <= 2*k-r+2*w := by clear * - shift;omega
  have h36 : 0 <= g /\ 0 <= -(g) := by clear * - g0;omega
  have h37 : 0 <= r+i-w := by clear * - wi;omega
  have h39 : 0 <= -v \/ 0 <= r-2 /\ 0 <= -w := by clear * - z3 vn iv ii;omega
  have h41 : 0 <= D+k-r+w \/ 0 <= D-k+r-w := by clear * - zl;omega
  have h42 : 0 <= -v \/ 0 <= k-1+2*w /\ 0 <= 1-k-2*w \/ 0 <= 2*k-2-r+2*w := by clear * - three g0 vn iv ii;omega
  by_contra! bad71
  have bad : 0 <= -1-(38*k+24*r-10*e-6*w-32*g+75*i-75*v+13*D+5*y-75*c+15*zh) := by clear * - bad71;omega
  exact _goL 16 6 [k,i,c,r,e,y,g,w,v,D,b,a,((k-r+w+e)/4),(c/2),zh,((k-r+w+e)/8),((r-e)/2)] [_q10,(_p _v1),(_p _v11),_q0,_q11,(_p (_s _v3 (_m 3 _v2))),_q1,_q16,_q17,(_p (_s _v3 _v4)),(_p (_s _v2 (_m 2 _v13))),_q12,(_p _v10),_q13,_q14,(_al (_p (_g _v2)) (_al (_p (_s (_a _v0 _v1) (_n 3))) (_p (_s _v2 (_n 2))))),_q18,(_p (_s (_a (_a (_s _v0 _v3) _v7) _v4) (_m 8 _v15))),_q22,_q5,_q6,_q7,(_p _v8),_q2,_q23,(_p (_a _v14 (_n 5))),_q24,_q25,(_p _v6),(_p (_g _v6)),(_p (_s (_a _v3 _v1) _v7)),_q26,_q3,_q27,_q28,(_p _v4),_q8,(_p (_a _v0 _v1)),_q4] (_C 15 (-1) (_C 7 0 (_C 16 1 (_J 27 (_W 0x4201915c2011c13ca2) (_W 0x4246981f823844f047)) (_C 12 (-2) (_J 27 (_W 0xaff97184723592c7024a59ef1ca78ef3c7449e5b12b2e8959692871b438c91c0d0) (_W 0x8d7979d94f25f1cf318e22cdd9490ee2ac505671a3828)) (_C 8 0 (_J 15 (_W 0x29438971c3d8e22a15690b4690e694387fa5528700) (_J 15 (_W 0x1951daf8e27ed352312903c3a0297309ed40b969008) (_W 0x1951daf8e27ed352312903c3a029428e27b50571d69008))) (_J 34 (_Z 34 43) (_J 34 (_J 14 (_W 0xb08eddfcb71638c31e09f96e547344b786f0ef1db88e74c7ba63c711c010) (_Z 14 43)) (_W 0x5afcb73638851cb08eafc76b239524ec1d86b8f55c7aae38d262365888)))))) (_W 0x8b1961dfcb338390252484fcb72a39a270238ef1cc08eebc7b5e396e1d810)) (_J 33 (_C 5 (-1) (_J 15 (_J 31 (_C 0 0 (_C 3 0 (_C 12 (-1) (_W 0x14bc95e0087) (_W 0x451cb12238d20ac3bc7a84654712a38da8a49f85f831dd1408)) (_W 0x1b21a47bc7b97b51480288741107f4496951508)) (_W 0x951771e94a50e0e82d4164d00538a8b32ba600)) (_W 0x2245dc742c8a1984115a82c9a00a47202a0513c700)) (_J 15 (_J 14 (_J 31 (_W 0x7bc70fe54710436a2920206c0ae48418f149c5e9008) (_W 0x3040a3bc7474e54709a39da8a48382149212a38cffa3808)) (_W 0x251de3a3aacc36a2920e0851683c8e6b6a219e9008)) (_W 0x39e3a1e73c97c75d0041090b0769903a8ab14184771a3828))) (_C 13 0 (_C 0 0 (_W 0x16d1c9501df2c194aa59c1fc79942fa50e98c755c25989048) (_J 31 (_J 15 (_W 0x162251de3d0a32a38b21b514954094951eb507ebe3808) (_J 15 (_W 0x4e81504f1c3ffb1c1907f1d5110274c06ea390a01594c76f63848) (_W 0x59c70041ea853473b48f8b59f4b91c910220c56c9e9008))) (_J 14 (_W 0x539343b8e8f9070b615456a0b09f945b5b1c8700) (_W 0x1622541a1dc747c838b715a82c27a50e80a8b3de00)))) (_W 0x23225868cf1d0f39e4be3a262848083b07f147207714184771a3828))) (_C 0 0 (_C 12 (-1) (_W 0x149c95e0087) (_W 0x114b2c500e0efcbac83bff1e3b8e9e8974a8e8474b52a38c8d64ac38c8)) (_C 12 0 (_J 31 (_J 15 (_W 0xa50860ee3d0e2943802d4160dd50943d220fd24700) (_J 15 (_W 0x2d47bc74fc908bc8e76a29002dd1ccab6a219e9008) (_W 0x22ce5ab644c678af8f238348102a9903a8ab1418476b83828))) (_J 14 (_W 0x22ce5ab644c278308e57c791c1a4081555c1cc558a91a3828) (_W 0xd921672d472e9541caf8f2390b052bc0388e6c13475243828))) (_W 0xb18f069070362d0b485a34470e44c838053b200))))) 39 ⟨bad,h0,h10,h12,h13,h14,h15,h16.1,h16.2,h17,h18.1,h19,h2,h21,h22,h23,h25.2,h26.1,h26.2,h28.1,h28.2,h29,h3,h30,h31,h32,h33,h34,h36.1,h36.2,h37,h39,h4,h41,h42,h5,h6,h8,h9⟩ (by decide +kernel)
 have gp:0<g:=by omega
 have payT (kn:k=r-w) (lg:g-D<=r+i) (vr:v=1 -> 2<=r) (un:u=0) (np:0<n) :
     75*c <= 38*k+24*r-10*e-6*w-32*g+75*i-75*v+13*D+5*y+15*zh:=by
  have near:=ny un np gp
  have sn:=sn un np gp
  simp [Z5.usl] at sn
  have ch : a+2*g-w-r<=n \/ 2*g+3*c-r-i<=2*n:=by
   by_cases h:2*g+3*c<=r+i
   .right;omega
   by_cases hp:a+2*g<=w+r
   .left;omega
   exact (strong gp (by omega) (by omega)).2.2
  have h0 : 0 <= i := by clear * - ii;omega
  have h2 : 0 <= b := by clear * - bn;omega
  have h3 : 0 <= v := by clear * - vn;omega
  have h4 : 0 <= 1-i-v := by clear * - iv;omega
  have h5 : 0 <= e := by clear * - en;omega
  have h6 : 0 <= 1-e := by clear * - eu;omega
  have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 <= a := by clear * - an;omega
  have h11 : 0 <= c := by clear * - cn;omega
  have h12 : 0 <= a-4*c := by clear * - ca;omega
  have h15 : 0 <= 2*k-w-4*v+3*i-b-3*c := by clear * - cw;omega
  have h17 : 0 <= r-e := by clear * - er rn en eu;omega
  have h18 : 0 <= c-2*(c/2) /\ 0 <= 1-c+2*(c/2) := by clear * - cn;omega
  have h19 : 0 <= k+i-3*c+2*(c/2) := by clear * - ck;omega
  have h21 : 0 <= 2*k-w-4*v+3*i-b-4*c+2*(c/2) := by clear * - cw;omega
  have h24 : 0 <= r-3*c+c-2*(c/2)-e := by clear * - cr er en eu;omega
  have h26 : 0 <= k+i-2*c-1 \/ 0 <= 2*c-k-i := by clear * - ki;omega
  have h36 : 0 <= y+2 := by clear * - yl;omega
  have h42 : 0 <= g-32 := by clear * - ge gd;omega
  have h44 : 0 <= -v \/ 0 <= e-1 := by clear * - ve vn iv ii;omega
  have h45 : 0 <= e-i := by clear * - no ge;omega
  have h46 : 0 <= k-r+w /\ 0 <= -(k-r+w) := by clear * - kn;omega
  have h47 : 0 <= r+i-g+D := by clear * - lg;omega
  have h49 : 0 <= 3*k-r+3*i-4*v-b-3*c := by clear * - kn cw;omega
  have h50 : 0 <= k+i-e := by clear * - kn so bn vn ki er eu en rn;omega
  have h51 : 0 <= k+i-3*v := by clear * - kn so bn vn ki er eu en rn vr ii iv ve;omega
  have h57 : 0 <= 3*k-r+3*i-4*v-b-4*c+2*(c/2) := by clear * - kn cw;omega
  have h60 : 0 <= y-g+2*e \/ 0 <= y-2*D+g-2*e := by clear * - near;omega
  have h62 : 0 <= D+1-n := by clear * - near;omega
  have h65 : 0 <= n-a-2*g+w+r \/ 0 <= 2*n-2*g-3*c+r+i := by clear * - ch;omega
  have h74 : 0 <= zh+e := by clear * - zr un en eu;omega
  have h75 : 0 <= zh+5-n := by clear * - sn;omega
  have h76 : 0 <= g-n-e-1 \/ 0 <= zh+e-g+0 := by clear * - sn gd;omega
  have h77 : 0 <= g-n-e-3 \/ 0 <= zh+e-g+4 := by clear * - sn gd;omega
  by_contra! bad71
  have bad : 0 <= -1-(38*k+24*r-10*e-6*w-32*g+75*i-75*v+13*D+5*y-75*c+15*zh) := by clear * - bad71;omega
  exact _goL 16 6 [k,i,c,r,e,y,g,w,v,D,b,a,(0:ℤ),(c/2),zh,(0:ℤ),(0:ℤ),n] [_q10,(_p _v1),(_p _v11),(_p _v2),_q0,_q1,(_p (_s _v3 _v4)),(_p (_a (_s (_n 1) _v2) (_m 2 _v13))),_q12,(_p _v10),_q13,_q19,_q20,(_p _v8),_q2,_q3,_q9,_q21,(_p (_s _v4 _v1)),(_p (_a (_s _v0 _v3) _v7)),(_p (_g (_a (_s _v0 _v3) _v7))),(_p (_a (_s (_a _v3 _v1) _v6) _v9)),_q29,(_p _v4),(_p (_s (_a _v0 _v1) _v4)),(_p (_s (_a _v0 _v1) (_m 3 _v8))),_q30,_q8,_q31,(_p (_s (_a _v9 (_n 1)) _v17)),_q32,(_p (_a _v14 _v4)),(_p (_s (_a _v14 (_n 5)) _v17)),(_al (_p (_s (_s (_s _v6 _v17) _v4) (_n 1))) (_p (_a (_s (_a _v14 _v4) _v6) (_n 0)))),(_al (_p (_s (_s (_s _v6 _v17) _v4) (_n 3))) (_p (_a (_s (_a _v14 _v4) _v6) (_n 4)))),_q4] (_J 30 (_W 0xc18e29c7030e581032c8b79795c771e39631c618ec69cb634e58be229c58e31c150) (_J 12 (_J 34 (_J 28 (_W 0xdf0991ca50e64871bc0f94f1b268c9bafaf11c868) (_W 0x628288e638b08e3b80b4511da12289eb157b8c5028)) (_J 28 (_J 33 (_W 0x13e09438ae1d2e0e0181f29e48c2ca375f36bc868) (_W 0x528787c170708c279ef46cea0a42f8830128b23868)) (_J 33 (_J 17 (_W 0x80580b22606c1a1fb57b01bf22ed10a00) (_W 0xdf04a1c590ea4870e4383e53d518b38e1bafaf11c868)) (_W 0xa50e8883503e07c0a84f2a84e1e365105217c1fe1068)))) (_J 33 (_W 0x10a30064482a04f) (_J 28 (_W 0x6cc7994660730c3a9b1e05313f2c083163e8700e1c8994d71c050) (_W 0x7bc75d04413c7396390642ba5c1a79c38e41c1f012b2dfb3881c0d0))))) 36 ⟨bad,h0,h10,h11,h12,h15,h17,h18.2,h19,h2,h21,h24,h26,h3,h36,h4,h42,h44,h45,h46.1,h46.2,h47,h49,h5,h50,h51,h57,h6,h60,h62,h65,h74,h75,h76,h77,h9⟩ (by decide +kernel)
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .by_cases away:2*g+3*c<=r+i \/ a+2*g<=w+r
  case neg =>
   obtain ⟨un,np,_⟩:=strong gp (by omega) (by omega)
   have lo1:=ny un np gp
   exact payT (by clear * - un ord zz0;omega) (by clear * - gr ii lo1 np;omega) (by clear * - ge gr;omega) un np
  have ne:=away
  have h0 : 0 <= i := by clear * - ii;omega
  have h2 : 0 <= b := by clear * - bn;omega
  have h3 : 0 <= v := by clear * - vn;omega
  have h4 : 0 <= 1-i-v := by clear * - iv;omega
  have h6 : 0 <= 1-e := by clear * - eu;omega
  have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h12 : 0 <= a-4*c := by clear * - ca;omega
  have h13 : 0 <= k+i-2*c := by clear * - ck;omega
  have h14 : 0 <= r-3*c := by clear * - cr;omega
  have h15 : 0 <= 2*k-w-4*v+3*i-b-3*c := by clear * - cw;omega
  have h27 : 0 <= D+1 := by clear * - lo;omega
  have h28 : 0 <= D+(k-r+w+e)-4*((k-r+w+e)/4)+e /\ 0 <= D+2-(k-r+w+e)+4*((k-r+w+e)/4)-e := by clear * - lo tw ord zd en eu;omega
  have h29 : 0 <= y+2*(k-r+w+e)-8*((k-r+w+e)/4) := by clear * - yl tw ord zd;omega
  have h30 : 0 <= y+2 := by clear * - yl;omega
  have h32 : 0 <= zh+5 := by clear * - zr tw ord zd;omega
  have h36 : 0 <= g-32 := by clear * - ge gd;omega
  have h40 : 0 <= r-g := by clear * - gr;omega
  have h41 : 0 <= w+r-2*g \/ 0 <= r+i-2*g := by clear * - far;omega
  have h46 : 0 <= r+i-2*g-3*c \/ 0 <= w+r-a-2*g \/ 0 <= D+1-a-2*g+w+r \/ 0 <= 2*D+2-2*g+r+i-3*c := by clear * - ne;omega
  by_contra! bad71
  have bad : 0 <= -1-(38*k+24*r-10*e-6*w-32*g+75*i-75*v+13*D+5*y-75*c+15*zh) := by clear * - bad71;omega
  exact _goL 16 5 [k,i,c,r,e,y,g,w,v,D,b,a,((k-r+w+e)/4),(0:ℤ),zh] [_q10,(_p _v1),_q0,_q11,(_p (_s _v3 (_m 3 _v2))),_q1,(_p _v10),(_p (_a _v9 (_n 1))),_q5,_q6,_q7,(_p _v8),_q2,(_p (_a _v14 (_n 5))),_q9,_q3,(_p (_s _v3 _v6)),(_al (_p (_s (_a _v7 _v3) (_m 2 _v6))) (_p (_s (_a _v3 _v1) (_m 2 _v6)))),(_al (_p (_s (_s (_a _v3 _v1) (_m 2 _v6)) (_m 3 _v2))) (_al (_p (_s (_s (_a _v7 _v3) _v11) (_m 2 _v6))) (_al (_p (_a (_a (_s (_s (_a _v9 (_n 1)) _v11) (_m 2 _v6)) _v7) _v3)) (_p (_s (_a (_a (_s (_a (_m 2 _v9) (_n 2)) (_m 2 _v6)) _v3) _v1) (_m 3 _v2)))))),_q8,_q4] (_J 17 (_J 18 (_W 0x1da30c38981d5f8e2cc7594224704478071403989531c050) (_J 18 (_W 0xf40f032204148840102a310e41c97435008) (_J 18 (_W 0x310441884512a1940a120783124b1c258e8887d048) (_W 0x101500e0843a4d829002018e41b99b008)))) (_W 0x30a391312c258e16474a43b874b506a00426c722ca5888)) 21 ⟨bad,h0,h12,h13,h14,h15,h2,h27,h28.1,h28.2,h29,h3,h30,h32,h36,h4,h40,h41,h46,h6,h9⟩ (by decide +kernel)
 .exact payT kn (by clear * - lg;omega) vr un np
 .have h0 : 0 <= i := by clear * - ii;omega
  have h2 : 0 <= b := by clear * - bn;omega
  have h3 : 0 <= v := by clear * - vn;omega
  have h4 : 0 <= 1-i-v := by clear * - iv;omega
  have h5 : 0 <= e := by clear * - en;omega
  have h6 : 0 <= 1-e := by clear * - eu;omega
  have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 <= a := by clear * - an;omega
  have h12 : 0 <= a-4*c := by clear * - ca;omega
  have h15 : 0 <= 2*k-w-4*v+3*i-b-3*c := by clear * - cw;omega
  have h16 : 0 <= r-e-2*((r-e)/2) /\ 0 <= -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h22 : 0 <= -c \/ 0 <= -v := by clear * - cv;omega
  have h25 : 0 <= (k-r+w+e)-4*((k-r+w+e)/4) /\ 0 <= 1-(k-r+w+e)+4*((k-r+w+e)/4) := by clear * - tw ord zd;omega
  have h26 : 0 <= (k-r+w+e)-8*((k-r+w+e)/8) /\ 0 <= 5-(k-r+w+e)+8*((k-r+w+e)/8) := by clear * - tw ord zd;omega
  have h27 : 0 <= D+1 := by clear * - lo;omega
  have h28 : 0 <= D+(k-r+w+e)-4*((k-r+w+e)/4)+e /\ 0 <= D+2-(k-r+w+e)+4*((k-r+w+e)/4)-e := by clear * - lo tw ord zd en eu;omega
  have h29 : 0 <= y+2*(k-r+w+e)-8*((k-r+w+e)/4) := by clear * - yl tw ord zd;omega
  have h30 : 0 <= y+2 := by clear * - yl;omega
  have h31 : 0 <= zh+(k-r+w+e)-8*((k-r+w+e)/8) := by clear * - zr ord zd;omega
  have h32 : 0 <= zh+5 := by clear * - zr tw ord zd;omega
  have h33 : 0 <= zh+(k-r+w+e)-4*((k-r+w+e)/4)+4 := by clear * - zr tw ord zd;omega
  have h36 : 0 <= g-32 := by clear * - ge gd;omega
  have h37 : 0 <= g-32*(g/32) /\ 0 <= -(g-32*(g/32)) := by clear * - gd;omega
  have h38 : 0 <= -v \/ 0 <= e-1 := by clear * - ve vn iv ii;omega
  have h39 : 0 <= e-i := by clear * - no ge;omega
  have h40 : 0 <= w-2*g-a+r /\ 0 <= -(w-2*g-a+r) := by clear * - wm;omega
  have h41 : 0 <= 2*r+i-4*v-w := by clear * - wv;omega
  have h42 : 0 <= 4*g+4*r-2*e+5*i+2-5*w := by clear * - wp;omega
  by_contra! bad71
  have bad : 0 <= -1-(38*k+24*r-10*e-6*w-32*g+75*i-75*v+13*D+5*y-75*c+15*zh) := by clear * - bad71;omega
  exact _goL 19 6 [k,i,c,r,e,y,g,w,v,D,b,a,((k-r+w+e)/4),(0:ℤ),zh,((k-r+w+e)/8),((r-e)/2),(0:ℤ),(g/32)] [_q10,(_p _v1),(_p _v11),_q0,_q1,_q16,_q17,(_p _v10),_q14,(_p (_s (_a (_a (_s _v0 _v3) _v7) _v4) (_m 4 _v12))),_q18,_q22,(_p (_a _v9 (_n 1))),_q5,_q6,_q7,(_p _v8),_q2,_q23,(_p (_a _v14 (_n 5))),_q24,_q9,(_p (_s _v6 (_m 32 _v18))),(_p (_g (_s _v6 (_m 32 _v18)))),_q21,(_p (_s _v4 _v1)),_q3,(_p (_a (_s (_s _v7 (_m 2 _v6)) _v11) _v3)),(_p (_s (_s (_a (_m 2 _v3) _v1) (_m 4 _v8)) _v7)),_q33,(_p _v4),_q8,_q4] (_C 12 7 (_W 0x22be581a72e0c39763c7225659571c618e028378e64c7834e5b1762c0f0e31c150) (_C 15 3 (_W 0x1c8495e104f) (_C 16 11 (_C 15 4 (_W 0x11a0048056505919581606b2a) (_C 6 33 (_C 18 1 (_C 2 0 (_C 7 43 (_C 12 10 (_W 0xb0797257cb11c61cbb1e3a12b2c318e30c72de39931c88996869cb434e58be029c58e31c150) (_C 16 10 (_W 0x9db96097cb13ca6cb4256587b1ebb8e3299c1960a9552aa43b65a4a1c4f148) (_W 0x461cb04ee58ba02f8581fff3c4f4c1e7f8e9dc78f4208e94fe38638fe425e58c8))) (_W 0x973960e48b157fe79a0f2c3d5971c4d0f157cb4e44504b4ee381262c0f51262c1511262d9d0)) (_W 0x4844b7aa3bba2446687a9a38161949a0f86f65e1c350e57871343a68)) (_W 0xad00770b7)) (_C 18 1 (_W 0xad006f0bf) (_W 0x1bf1d113a90b435c6b44feb6a)))) (_C 7 40 (_C 12 8 (_W 0x160f2d4af97861cbb1e3a12b2c318e30c737238491d08996869cb434e58be029c58e31c150) (_J 24 (_C 5 (-1) (_W 0x1f6097e581f52c159961fca8e895cb5141dc78dc38f60bc1f8ac96654724ae58c8) (_C 6 32 (_W 0x2d238b6061e581112c150961fbd0e85f0b7483dba0ac3d6e1c8a8161b870f4391eb2c030) (_W 0x22de5925f2c0d3973cc77ee3a12b2de542a35427a50e2b0702565848))) (_C 5 (-1) (_C 9 (-1) (_W 0x84037844700477) (_C 8 0 (_W 0x11692c268e07816f960494b039e5b0a6be3e591e4b07e6479c706417c722fe5888) (_C 0 21 (_W 0xc4091064a506c45703f090d) (_J 8 (_C 18 1 (_W 0x13ff2c2110e73423d31120b4c58b447be11274229ac700) (_W 0x120ff3d55118f2c09296d08458ef0c71863b1072ce542a0fd09a50e1e0703425848)) (_Z 8 40))))) (_C 6 32 (_W 0x19a054168bf8e1fbd00a3d4f2ad56fa3b43e8170260be3848) (_W 0x443cb09e385a186388e30e5a7a7ae383a99e3e12b2d09596128702785812b2c0d0))))) (_C 0 20 (_C 1 0 (_W 0x12808183fa44703f) (_C 18 1 (_W 0x124bf3c192168a74b043e5e5c1c3c0e04dcb224a5a8e0de38ea49438c21f7d0e4538b1f4385c1d0b0) (_W 0x11ff2c9946c3a0140a86894052be0d01d9491f13a20))) (_C 12 8 (_W 0x289e58651c5f159f2cda0f2fc711ecc71948e8c18e7ec75c03a8a17e39e01c050) (_C 16 12 (_C 12 9 (_W 0xa4048033c66) (_C 15 4 (_W 0x1c849ce104f) (_C 18 1 (_W 0x2497e7821f2e94e971d074b838781d09296e7071d412879843cfa1c8a7163e870b8391ec2c0b0) (_W 0xdf8e8883fa90b435c6b44feb6a)))) (_C 6 33 (_W 0x45a4b04f2585a2f03d8c1d250e1ff78e53c77918e3c12b2c89e1604acb0943912b2c0d0) (_C 18 1 (_W 0xad00870bf) (_C 7 84 (_W 0x4c81ff9637cd45a4a4820081518c724e43a1d835008) (_C 12 20 (_W 0xaf8e1184fc29341fc711614c62578912ee40c26891028) (_C 3 42 (_W 0xb28e6c84f927ac268f674352fe1c0b076d7c8184d228) (_C 0 42 (_W 0x6382f06a15f6a4d62208c928702c1db250e8184d228) (_C 18 2 (_C 7 85 (_C 8 0 (_W 0x1b41c5b15b1c1d10f341fc73160a47b0190309a37e3828) (_W 0xd35289f24c284d07f1cc58291ecbe40c268c1028)) (_W 0x8f05bf2cbb10fd724d49040102a318e49c874b5008)) (_W 0x97f96439911572e1d210d2c990221d421c72c23c1552d0aa961407020c58d51c110))))))))))))))) 33 ⟨bad,h0,h10,h12,h15,h16.1,h16.2,h2,h22,h25.1,h25.2,h26.2,h27,h28.1,h28.2,h29,h3,h30,h31,h32,h33,h36,h37.1,h37.2,h38,h39,h4,h40.1,h41,h42,h5,h6,h9⟩ (by decide +kernel)
theorem uAsW (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%4 <= 1) (yl: -2*((e+u)%2) <= y)
 (ny:u=0 -> 0<n -> 0<g -> n-n%2 <= D /\ D-8 <= y /\ (g-2*e <= y \/ 2*D-g+2*e <= y))
 (no:0<g -> i<=e) (ca:4*c+c%2<=a) (cn:0<=c) (ck:2*c+c%2<=k+i) (cw:3*c+c%2<=2*k-w+3*i-b-4*v)
 (cr:3*c<=r) (cv:c=0\/v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g -> r+i<2*g+3*c -> w+r<a+2*g -> u=0 /\ 0<n /\
   (a+2*g-w-r<=n \/ 2*g+3*c-r-i<=2*n))
 (site:g=0 -> i+v>0 -> e=0)
 (zr:Z5.usl true (e+u) (zh+(e+u)))
 (sn:u=0 -> 0<n -> 0<g -> Z5.usl true (e+n) (zh+e)) :
 1003*c <= 359*k+122*r-43*e-68*w-219*g+662*i-160*b-578*v+79*D+140*y:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord cs gd zd
 have shift:=mid.shift
 have three:=mid.three
 have large:=mid.large
 simp [Z5.usl] at zr
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz0,ve,ht⟩
 .have h0 : 0 <= i := by clear * - ii;omega
  have h1 : 0 <= i-b := by clear * - bi;omega
  have h2 : 0 <= b := by clear * - bn;omega
  have h3 : 0 <= v := by clear * - vn;omega
  have h4 : 0 <= 1-i-v := by clear * - iv;omega
  have h5 : 0 <= e := by clear * - en;omega
  have h6 : 0 <= 1-e := by clear * - eu;omega
  have h10 : 0 <= a := by clear * - an;omega
  have h12 : 0 <= a-4*c := by clear * - ca;omega
  have h13 : 0 <= k+i-2*c := by clear * - ck;omega
  have h14 : 0 <= r-3*c := by clear * - cr;omega
  have h15 : 0 <= 2*k-w-4*v+3*i-b-3*c := by clear * - cw;omega
  have h17 : 0 <= r-e := by clear * - er rn en eu;omega
  have h18 : 0 <= c-2*(c/2) /\ 0 <= 1-c+2*(c/2) := by clear * - cn;omega
  have h19 : 0 <= k+i-3*c+2*(c/2) := by clear * - ck;omega
  have h21 : 0 <= 2*k-w-4*v+3*i-b-4*c+2*(c/2) := by clear * - cw;omega
  have h22 : 0 <= 2*(c/2)-c \/ 0 <= c-2*(c/2)-1 := by clear * - cn;omega
  have h24 : 0 <= r-3*c+c-2*(c/2)-e := by clear * - cr er en eu;omega
  have h25 : 0 <= r-3*c+e-c+2*(c/2) := by clear * - cr er en eu;omega
  have h26 : 0 <= k+i-2*c-1 \/ 0 <= 2*c-k-i := by clear * - ki;omega
  have h28 : 0 <= -c \/ 0 <= -v := by clear * - cv;omega
  have h30 : 0 <= -c \/ 0 <= r-4 \/ 0 <= e-1 := by clear * - cr er en eu;omega
  have h31 : 0 <= (k-r+w+e)-4*((k-r+w+e)/4) /\ 0 <= 1-(k-r+w+e)+4*((k-r+w+e)/4) := by clear * - tw ord zd;omega
  have h33 : 0 <= D+1 := by clear * - lo;omega
  have h34 : 0 <= D+(k-r+w+e)-4*((k-r+w+e)/4)+e /\ 0 <= D+2-(k-r+w+e)+4*((k-r+w+e)/4)-e := by clear * - lo tw ord zd en eu;omega
  have h35 : 0 <= y+2*(k-r+w+e)-8*((k-r+w+e)/4) := by clear * - yl tw ord zd;omega
  have h36 : 0 <= y+2 := by clear * - yl;omega
  have h37 : 0 <= -(k-r+w+e)+4*((k-r+w+e)/4) \/ 0 <= 1-(k-r+w+e)+8*((k-r+w+e)/8) := by clear * - zr tw ord zd;omega
  have h38 : 0 <= 4*((k-r+w+e)/4)-8*((k-r+w+e)/8) /\ 0 <= 4-4*((k-r+w+e)/4)+8*((k-r+w+e)/8) := by clear * - tw ord zd;omega
  have h39 : 0 <= k-a-2*g+2*w \/ 0 <= 2*k-r+2*w := by clear * - shift;omega
  have h41 : 0 <= g /\ 0 <= -(g) := by clear * - g0;omega
  have h42 : 0 <= r+i-w := by clear * - wi;omega
  have h44 : 0 <= -v \/ 0 <= r-2 /\ 0 <= -w := by clear * - z3 vn iv ii;omega
  have h46 : 0 <= D+k-r+w \/ 0 <= D-k+r-w := by clear * - zl;omega
  have h47 : 0 <= -v \/ 0 <= k-1+2*w /\ 0 <= 1-k-2*w \/ 0 <= 2*k-2-r+2*w := by clear * - three g0 vn iv ii;omega
  have h49 : 0 <= -i-v \/ 0 <= -e := by clear * - site g0 ii vn;omega
  by_contra! bad71
  have bad : 0 <= -1-(359*k+122*r-43*e-68*w-219*g+662*i-160*b-578*v+79*D+140*y-1003*c) := by clear * - bad71;omega
  exact _goL 19 6 [k,i,c,r,e,y,g,w,v,D,b,a,((k-r+w+e)/4),(c/2),(0:ℤ),((k-r+w+e)/8)] [_q15,(_p _v1),(_p (_s _v1 _v10)),(_p _v11),_q0,_q11,(_p (_s _v3 (_m 3 _v2))),_q1,(_p (_s _v3 _v4)),(_p (_s _v2 (_m 2 _v13))),_q12,(_p _v10),_q13,_q34,_q19,_q35,_q20,_q14,(_p _v8),(_al (_p (_g _v2)) (_al (_p (_s _v3 (_n 4))) (_p (_s _v4 (_n 1))))),_q18,(_p (_a _v9 (_n 1))),_q5,_q6,_q7,_q2,_q36,(_p (_s (_m 4 _v12) (_m 8 _v15))),_q25,_q3,(_p (_g _v6)),(_p (_s (_a _v3 _v1) _v7)),_q26,_q27,_q28,(_al (_p (_s (_g _v1) _v8)) (_p (_g _v4))),(_p _v4),_q8] (_J 16 (_J 32 (_C 3 0 (_W 0xa88f520cb10e381b52e760e2183c8e1aa9669627de8ec4fcb12a3808) (_C 7 0 (_W 0x30e38b2a906591b52e760e2183c8e1aa9669627de8ec4fcb023a5808) (_J 13 (_J 19 (_W 0xb58f520cb10e381b52e760e2182a8e7e891c968b34b1bc4fcb12a3808) (_J 19 (_C 12 0 (_W 0x4cbcb0fdb14b25205c1a32ca48e6887102380e4a0058941eca0f877cb1c03828) (_W 0x7afcb0ff3c709a38a432e2931605a0b3ba382d52e8a1961f54b2d22589fda38a152c050)) (_W 0x4a5cb01c06d4b990384e1c4e8ec4b8b43ae59e61c358e1e8713f10702205808))) (_C 12 0 (_W 0xd58e03b0d49676878f2382209c3e1452c270e5d070e427bc8e18c700) (_W 0x3d7e587f9e384d1c521970b74b0762583b32c3f38c2c2c6161244b0d22589fda38a152c050))))) (_J 17 (_C 8 0 (_W 0xa419621c7be6391b52e760e2183c8e1aa11c960b34b1bc4fcb023a5808) (_J 33 (_W 0x1721def0e0930b25205842633858a812ad7e589e3545cae054a5828) (_J 35 (_W 0x4621e1) (_J 34 (_Z 34 39) (_J 34 (_W 0x2e23b860b6384e1c431da1e458e1f8f197439d60f638700) (_W 0x30038e51c760e0598b252058426346587ed7e589e3545cae054a5828)))))) (_W 0x30e3db2236a5cec1c430791c3544832c1669627de8ec4fcb023a5808))) (_C 12 (-1) (_J 28 (_W 0x5e7cb0fd44723185a22f2d09d964c8cb19c904b22e45817f2c070d203c05848) (_J 17 (_W 0xd01964630ba36a5918c2d08b96a747263c5a48c2c0708e2405c56036c5808) (_C 15 (-1) (_J 26 (_W 0x13972c3f2902c87151a2c8d1967b078d8a5a871dc38ec3823c16877cb1c03828) (_W 0xf2f9623a90965088e5960d1cb3d838ec1e6c5967247b923a5f1c500968efcb03825888)) (_W 0xe424570df)))) (_W 0x221a6787e5205d1a32cf60ef4f4b352c595952ca80160c80b128390ec5805828))) 38 ⟨bad,h0,h1,h10,h12,h13,h14,h15,h17,h18.1,h19,h2,h21,h22,h24,h25,h26,h28,h3,h30,h31.2,h33,h34.1,h34.2,h35,h36,h37,h38.1,h39,h4,h41.2,h42,h44,h46,h47,h49,h5,h6⟩ (by decide +kernel)
 have gp:0<g:=by omega
 have payT (kn:k=r-w) (lg:g-D<=r+i) (vr:v=1 -> 2<=r) (un:u=0) (np:0<n) :
     1003*c <= 359*k+122*r-43*e-68*w-219*g+662*i-160*b-578*v+79*D+140*y:=by
  have near:=ny un np gp
  have sn:=sn un np gp
  simp [Z5.usl] at sn
  have ch : a+2*g-w-r<=n \/ 2*g+3*c-r-i<=2*n:=by
   by_cases h:2*g+3*c<=r+i
   .right;omega
   by_cases hp:a+2*g<=w+r
   .left;omega
   exact (strong gp (by omega) (by omega)).2.2
  have g32:g=32*(g/32):=by clear * - gd;omega
  have h0 : 0 <= i := by clear * - ii;omega
  have h1 : 0 <= i-b := by clear * - bi;omega
  have h2 : 0 <= b := by clear * - bn;omega
  have h3 : 0 <= v := by clear * - vn;omega
  have h4 : 0 <= 1-i-v := by clear * - iv;omega
  have h5 : 0 <= e := by clear * - en;omega
  have h6 : 0 <= 1-e := by clear * - eu;omega
  have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 <= a := by clear * - an;omega
  have h11 : 0 <= c := by clear * - cn;omega
  have h12 : 0 <= a-4*c := by clear * - ca;omega
  have h15 : 0 <= 2*k-w-4*v+3*i-b-3*c := by clear * - cw;omega
  have h16 : 0 <= r-e-2*((r-e)/2) /\ 0 <= -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h18 : 0 <= c-2*(c/2) /\ 0 <= 1-c+2*(c/2) := by clear * - cn;omega
  have h19 : 0 <= k+i-3*c+2*(c/2) := by clear * - ck;omega
  have h21 : 0 <= 2*k-w-4*v+3*i-b-4*c+2*(c/2) := by clear * - cw;omega
  have h22 : 0 <= 2*(c/2)-c \/ 0 <= c-2*(c/2)-1 := by clear * - cn;omega
  have h24 : 0 <= r-3*c+c-2*(c/2)-e := by clear * - cr er en eu;omega
  have h25 : 0 <= r-3*c+e-c+2*(c/2) := by clear * - cr er en eu;omega
  have h26 : 0 <= k+i-2*c-1 \/ 0 <= 2*c-k-i := by clear * - ki;omega
  have h28 : 0 <= -c \/ 0 <= -v := by clear * - cv;omega
  have h36 : 0 <= y+2 := by clear * - yl;omega
  have h41 : 0 <= g-32 := by clear * - ge gd;omega
  have h42 : 0 <= g-32*(g/32) /\ 0 <= -(g-32*(g/32)) := by clear * - gd;omega
  have h43 : 0 <= -v \/ 0 <= e-1 := by clear * - ve vn iv ii;omega
  have h44 : 0 <= e-i := by clear * - no ge;omega
  have h45 : 0 <= k-r+w /\ 0 <= -(k-r+w) := by clear * - kn;omega
  have h46 : 0 <= r+i-g+D := by clear * - lg;omega
  have h47 : 0 <= -v \/ 0 <= r-2 := by clear * - vr vn iv ii;omega
  have h48 : 0 <= 3*k-r+3*i-4*v-b-3*c := by clear * - kn cw;omega
  have h49 : 0 <= k+i-e := by clear * - kn so bn vn ki er eu en rn;omega
  have h50 : 0 <= k+i-3*v := by clear * - kn so bn vn ki er eu en rn vr ii iv ve;omega
  have h51 : 0 <= y+2*e := by clear * - yl un en eu;omega
  have h52 : 0 <= -v \/ 0 <= v-1 := by clear * - vn;omega
  have h53 : 0 <= -e \/ 0 <= e-1 := by clear * - en;omega
  have h54 : 0 <= -i \/ 0 <= i-1 := by clear * - ii;omega
  have h56 : 0 <= 3*k-r+3*i-4*v-b-4*c+2*(c/2) := by clear * - kn cw;omega
  have h57 : 0 <= r+i-3*c-2 \/ 0 <= D-g \/ 0 <= D+1-2*g+w+r-4*c := by clear * - ch ca near gd;omega
  have h58 : 0 <= y-D+8 := by clear * - near;omega
  have h59 : 0 <= y-g+2*e \/ 0 <= y-2*D+g-2*e := by clear * - near;omega
  have h61 : 0 <= D+1-n := by clear * - near;omega
  have h62 : 0 <= D-2*(n/2) := by clear * - near;omega
  have h63 : 0 <= n-2*(n/2) /\ 0 <= 1-n+2*(n/2) := by clear * - np;omega
  have h64 : 0 <= n-a-2*g+w+r \/ 0 <= 2*n-2*g-3*c+r+i := by clear * - ch;omega
  have h65 : 0 <= D+1-2*g+w+r-4*c \/ 0 <= 2*D+2-2*g+r+i-3*c := by clear * - ch ca near;omega
  have h67 : 0 <= D+1-2*g+w+r-4*c \/ 0 <= r+i-3*c-6 \/ 0 <= D-g+2 := by clear * - ch ca near gd;omega
  have h68 : 0 <= D+1-2*g+w+r-4*c \/ 0 <= r+i-3*c-10 \/ 0 <= D-g+4 := by clear * - ch ca near gd;omega
  have h70 : 0 <= D+1-2*g+w+r-4*c \/ 0 <= r+i-3*c-18 \/ 0 <= D-g+8 := by clear * - ch ca near gd;omega
  have h71 : 0 <= n+e-8*((n+e)/8) /\ 0 <= 7-n-e+8*((n+e)/8) := by clear * - np;omega
  have h73 : 0 <= e-1 \/ 0 <= 2*(n/2)-n \/ 0 <= 1-n-e+8*((n+e)/8) := by clear * - sn en eu;omega
  have h74 : 0 <= D-g \/ 0 <= g-n-2 \/ 0 <= e-1 := by clear * - sn gd near en eu;omega
  by_contra! bad71
  have bad : 0 <= -1-(359*k+122*r-43*e-68*w-219*g+662*i-160*b-578*v+79*D+140*y-1003*c) := by clear * - bad71;omega
  exact _goL 20 7 [k,i,c,r,e,y,g,w,v,D,b,a,(0:ℤ),(c/2),(0:ℤ),(0:ℤ),((r-e)/2),n,(g/32),(n/2),((n+e)/8)] [_q15,(_le _v6 (_m 32 _v18)),(_le (_m 32 _v18) _v6),(_p _v1),(_p (_s _v1 _v10)),(_p _v11),(_p _v2),_q0,_q1,_q16,_q17,(_p (_s _v2 (_m 2 _v13))),_q12,(_p _v10),_q13,_q34,_q19,_q35,_q20,_q14,(_p _v8),_q2,_q3,_q9,_q21,(_p (_s _v4 _v1)),(_p (_a (_s _v0 _v3) _v7)),(_p (_g (_a (_s _v0 _v3) _v7))),(_p (_a (_s (_a _v3 _v1) _v6) _v9)),(_al (_p (_g _v8)) (_p (_s _v3 (_n 2)))),_q29,(_p (_s (_a _v0 _v1) _v4)),(_p _v4),(_p (_s (_a _v0 _v1) (_m 3 _v8))),(_p (_a _v5 (_m 2 _v4))),(_al (_p (_g _v8)) (_p (_s _v8 (_n 1)))),(_al (_p (_g _v4)) (_p (_s _v4 (_n 1)))),(_al (_p (_g _v1)) (_p (_s _v1 (_n 1)))),_q30,(_al (_p (_s (_s (_a _v3 _v1) (_m 3 _v2)) (_n 2))) (_al (_p (_s _v9 _v6)) (_p (_s (_a (_a (_s (_a _v9 (_n 1)) (_m 2 _v6)) _v7) _v3) (_m 4 _v2))))),(_p (_a (_s _v5 _v9) (_n 8))),_q31,_q8,(_p (_s (_a _v9 (_n 1)) _v17)),(_p (_s _v9 (_m 2 _v19))),(_p (_a (_s (_n 1) _v17) (_m 2 _v19))),_q32,(_al (_p (_s (_a (_a (_s (_a _v9 (_n 1)) (_m 2 _v6)) _v7) _v3) (_m 4 _v2))) (_p (_s (_a (_a (_s (_a (_m 2 _v9) (_n 2)) (_m 2 _v6)) _v3) _v1) (_m 3 _v2)))),(_al (_p (_s (_a (_a (_s (_a _v9 (_n 1)) (_m 2 _v6)) _v7) _v3) (_m 4 _v2))) (_al (_p (_s (_s (_a _v3 _v1) (_m 3 _v2)) (_n 6))) (_p (_a (_s _v9 _v6) (_n 2))))),(_al (_p (_s (_a (_a (_s (_a _v9 (_n 1)) (_m 2 _v6)) _v7) _v3) (_m 4 _v2))) (_al (_p (_s (_s (_a _v3 _v1) (_m 3 _v2)) (_n 10))) (_p (_a (_s _v9 _v6) (_n 4))))),(_al (_p (_s (_a (_a (_s (_a _v9 (_n 1)) (_m 2 _v6)) _v7) _v3) (_m 4 _v2))) (_al (_p (_s (_s (_a _v3 _v1) (_m 3 _v2)) (_n 18))) (_p (_a (_s _v9 _v6) (_n 8))))),(_p (_s (_a _v17 _v4) (_m 8 _v20))),(_p (_a (_s (_s (_n 7) _v17) _v4) (_m 8 _v20))),(_al (_p (_s _v4 (_n 1))) (_al (_p (_s (_m 2 _v19) _v17)) (_p (_a (_s (_s (_n 1) _v17) _v4) (_m 8 _v20))))),(_al (_p (_s _v9 _v6)) (_al (_p (_s (_s _v6 _v17) (_n 2))) (_p (_s _v4 (_n 1))))),_q4] (_J 41 (_J 15 (_J 18 (_J 29 (_J 46 (_W 0x7a075d0381e22c660e128711c39833e81d089979ca0b2963a077d83a08) (_W 0xb78eb7c70746581a32c5f6c52c070cb1c475002cb706e15c77cb0c63a28)) (_C 16 0 (_W 0x846f067097057) (_J 19 (_W 0x290658de818582bb2c3f4242d45918a2c47b592c4f2412c0a996d80705545a68) (_J 46 (_W 0x7a075d0381e22c660e128711c39833e81d089979ca0b2963a077d83a08) (_W 0x6a84fec1d0ec961ce8b068e58de32e587fb1658a012ce70cea850efcb1a83a88))))) (_J 39 (_W 0x800fc84c9891046f) (_J 39 (_W 0x88b96674703085e0e15cebcb25ba592782c358e21c7198389e3aa5a08) (_W 0x11e22c660e12871d0387e1cc19f40e844cbce50594b9d83a08)))) (_J 46 (_W 0x7a075d0381e22c660e128711c39833e81d089979ca0b2963a077d83a08) (_J 19 (_J 29 (_W 0xc58e278a1164774b09c38860fcd94b7640f8a707f0c382e40) (_W 0xb27160aecb42d45c4264825818a2c47b592d95f16054cb13d80705545a68)) (_W 0x2de3adf1c1d196068cb19c38658e1fb62969b826d969400b0fc77cb0c63a28)))) (_J 15 (_J 18 (_J 46 (_E (_s _v3 (_m 3 _v2)) 33 (_W 0x17e72c4fa432d52196080cb2d1e58ce6b65ba432d6a3978a5cb942e58a1c2cbb1bf1d050) (_J 36 (_W 0x694713d484b4a425a16d2de23965484b63427b3797b84790a2584fa2cbb15e12d050) (_C 16 16 (_W 0x2100de1fe32e) (_E (_s (_a _v0 _v1) (_m 2 _v2)) 11 (_W 0x1290cf04f4e06f) (_E (_s (_s (_a (_s (_s (_m 2 _v0) _v7) (_m 3 _v2)) (_m 3 _v1)) _v10) (_m 4 _v8)) 0 (_J 35 (_E (_s _v9 _v6) (-27) (_E (_s _v19 (_m 16 _v18)) (-14) (_E (_s _v20 (_m 4 _v18)) (-5) (_W 0x2f8e5ede5f03d6e62d2f696062cb229858cfad5b98b11625e1432e531161b98b6dba58f81c8b0) (_C 16 17 (_W 0x2a0e591e72d2e796840cb11c8bcb1e63913b2c1979793dcb0fc8ecba45e58ae5065a1022c8961605ecb3e63948) (_C 7 24 (_W 0x250161052bc1911c21c8103) (_E (_s (_a _v0 _v1) (_m 2 _v2)) 12 (_J 37 (_C 13 0 (_W 0x210101ae10e9a006f) (_C 18 1 (_W 0x179f2c2107f8238be9c3a4e1c436a11c3f86b16389e1c99c709c3aba0c639ce00) (_W 0x236be784203f2592fb43ada1c4318b1c4f601c4f3bd2f6f8e43908f163687634368720))) (_W 0x1aa95438be5205a2902c738e6d8745e0589f3d4a40b04a65eba6840fdcb05205e88)) (_C 18 1 (_W 0x116df3c12296278708fd83aec1c400f8794b0fe007a34658ce25458ec1d538e04acb36c3828) (_W 0x3b9be7b2f6f3f6f35ed2e37316b350b10e4598332c67d6d1625e1432e531161b98b6dba58f81c8b0)))))) (_W 0x2100fe2ae1)) (_W 0x948162b870dcc5a0e19e00723465c94d2c3f16d2cb72812c6b228)) (_W 0x604715dafcb4d7e582432c90f1721f4b0fdb9d50e5850b0fc4d8b7bc2a58b0d7e5b7042d0b0)) (_W 0x252658a51c5f1b52d0da962ac72f238cf4546d4b028e5e2aa350590e23ea5a48)))))) (_J 39 (_J 36 (_J 54 (_W 0x21c05420f19e0ccb36cc5d4d1c6f1165100b2bcfb8b62445813a2d0b0) (_J 54 (_J 53 (_Z 36 53) (_J 53 (_W 0x8701c42c0a841fad98b22a107a8332c3f4d1c6f1165100b2bcfb8b62445813a2d0b0) (_J 48 (_W 0xad0f9868b2bda5abdb2d5bd96ce18ba40c5e61a2d3b697a54796a65c73d2d170) (_J 48 (_E (_s _v9 _v6) (-4) (_E (_s _v20 (_m 4 _v18)) (-1) (_E (_s (_a _v0 _v1) (_m 2 _v2)) 4 (_W 0x4a0698703784844e0570a) (_J 24 (_J 50 (_W 0xad0f1868b6bda5abdb2d5bd96ce18ba40c5e61a2d3b697a54796a65c73d2d170) (_J 50 (_W 0x50a10416ca40b4a425a3472d8809746f4bb543f8be96da470fa3a88) (_W 0x4d54b0fc420b6d63ad71cc30ec1c67871d2419647a1113f2c41208))) (_Z 24 36))) (_W 0xe4100fcc22e1)) (_W 0x2868580ec4985e1a32c472c62cef0e1fa10df7c3bae0b03a28)) (_W 0x4380b669f45420f36cc5c8332c3f4d1c6f1165100b2bcfb8b62445813a2d0b0))))) (_Z 36 54))) (_C 16 0 (_W 0x195b2c771172c92596bb0b70b459a58871e24196de070fd2b4ba27e5b08) (_J 48 (_W 0x5687cc34595ed2d5ed960e18b36f6589e40c5e61a2d3b697a54796a65c73d2d170) (_J 48 (_J 37 (_C 16 2 (_W 0x42239481ae32e) (_C 0 2 (_W 0x4a02423ca013ca9c304f) (_E (_s (_s (_a (_s (_s (_m 2 _v0) _v7) (_m 3 _v2)) (_m 3 _v1)) _v10) (_m 4 _v8)) 0 (_E (_s _v7 _v2) 4 (_C 3 7 (_J 19 (_J 49 (_W 0x13482c3d0970d88baf90587e54c58a01da2596278d1969f20b25d70709fa5a88) (_J 49 (_W 0x846505f12f) (_W 0xa4c961fa1a161f8d197144cbbbc387e849afcb13c930b1963bae054a5a28))) (_W 0x2120289e14e07e91dc03)) (_C 16 3 (_W 0x1080970ff057) (_C 13 0 (_W 0x428249414a70908de9c9a1808b) (_J 19 (_W 0x855f03f05f) (_W 0xcd8e3bb20e50d0b50d2593472e2c69746f4b15ea83f4d1d0cb96da470fa3a88))))) (_W 0x628870be2cc5a2cd2c88b970764bae4389e742fd98ecf85b208)) (_W 0x9aa966a8474a1ca1a16a1a4b268e5c5a72c4f1bd2dd50ce851a471963a88)))) (_W 0x285990728685a8692c9a396ec470b1a5d1bd2c3faa1bc5f4b6d23b88)) (_J 19 (_W 0x5e64b0fdc08bc5765c86d2d21216a2c57b592c4f3cc2c0a996d807086a5a68) (_W 0x1420fcc28b3283a1292c8d1970b4cb11f2c70fdb14b0a00588e1d077cb0963a28)))))) (_J 39 (_W 0x517cb366e5daa02b45923c2c5f0e0c185d60c2d10f96e8870d685ac8) (_W 0x2b4388ebda5abdb2c1c3166decb0c34588e40c5e61a2d3b697a54796a65c73d2d170)))) (_J 39 (_W 0x800fc84c9891046f) (_J 39 (_W 0xc1996453ecfa9a382882ca201643857b592edac968fecb624458c942d0b0) (_W 0x438675e13405ccb0580588e2a45e2c02d65c965b74b85fe5c37f2c3f28)))) (_J 47 (_W 0x92617358738238ce5cd48723f2582e52e1c5960e2cb0d63ede44925a68) (_J 39 (_J 24 (_J 36 (_J 54 (_W 0x8704342c671a32c926163787a58c587e84238ce962f8713eb86b228) (_J 54 (_J 46 (_W 0xad0e1faf6961868b4c345ab7b2d9c3174818bcc345a76d2f4a8f2d4cb0c345b73d2d170) (_J 53 (_Z 36 53) (_J 53 (_W 0x590708685e24c2ca1a16868cb5bc3d2c62c3f4211c6a8b196387eec6b86b228) (_J 48 (_W 0x5687cc34585ed2f5bd96ce18ba40c5e61a2d3b697a54796a65c73d2d170) (_J 48 (_E (_s _v20 (_m 4 _v18)) (-1) (_W 0x2c9e5ac91ea1a161907868e5a1bd2eb2b961fd508e6aa581972c3f4d1cb48e1f471923988) (_W 0x90d39f10d0b44985c4342c8d196b78722da58be84238d51632c70fdd8d70d628685828)) (_W 0x29325d4342c92617068cb5bc3d2c62c3f4211c6a8b196387eec6b86b228)))))) (_Z 36 54))) (_W 0x484cba346598a1bc392c62c3f0e684238d51632c713eb86b228)) (_W 0x69f4bb06659db1c22017134781cf788b11e0f0b07f6589e2445813a2d0b0)) (_J 39 (_W 0x60ccb229f6784402e268e0a20b61c2bdac9644e58f07f6589e24458c942d0b0) (_W 0x15a1c3f5ed2e1c3166decb0c34588e40c5e61a2d3b697a54796a65c73d2d170)))))) 56 ⟨bad,(le_of_eq g32),(le_of_eq (g32).symm),h0,h1,h10,h11,h12,h15,h16.1,h16.2,h18.1,h19,h2,h21,h22,h24,h25,h26,h28,h3,h36,h4,h41,h43,h44,h45.1,h45.2,h46,h47,h48,h49,h5,h50,h51,h52,h53,h54,h56,h57,h58,h59,h6,h61,h62,h63.2,h64,h65,h67,h68,h70,h71.1,h71.2,h73,h74,h9⟩ (by decide +kernel)
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .by_cases away:2*g+3*c<=r+i \/ a+2*g<=w+r
  case neg =>
   obtain ⟨un,np,_⟩:=strong gp (by omega) (by omega)
   have lo1:=ny un np gp
   exact payT (by clear * - un ord zz0;omega) (by clear * - gr ii lo1 np;omega) (by clear * - ge gr;omega) un np
  have ne:=away
  have h0 : 0 <= i := by clear * - ii;omega
  have h1 : 0 <= i-b := by clear * - bi;omega
  have h2 : 0 <= b := by clear * - bn;omega
  have h3 : 0 <= v := by clear * - vn;omega
  have h4 : 0 <= 1-i-v := by clear * - iv;omega
  have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h12 : 0 <= a-4*c := by clear * - ca;omega
  have h13 : 0 <= k+i-2*c := by clear * - ck;omega
  have h15 : 0 <= 2*k-w-4*v+3*i-b-3*c := by clear * - cw;omega
  have h28 : 0 <= D+(k-r+w+e)-4*((k-r+w+e)/4)+e /\ 0 <= D+2-(k-r+w+e)+4*((k-r+w+e)/4)-e := by clear * - lo tw ord zd en eu;omega
  have h29 : 0 <= y+2*(k-r+w+e)-8*((k-r+w+e)/4) := by clear * - yl tw ord zd;omega
  have h30 : 0 <= y+2 := by clear * - yl;omega
  have h34 : 0 <= r+i-w \/ 0 <= r+2*g+2*i-2*w-e \/ 0 <= 8*r+8*g+10*i+4-10*w-4*e := by clear * - large;omega
  have h35 : 0 <= g-32 := by clear * - ge gd;omega
  have h39 : 0 <= r-g := by clear * - gr;omega
  have h44 : 0 <= r+i-2*g-3*c \/ 0 <= w+r-a-2*g := by clear * - away;omega
  by_contra! bad71
  have bad : 0 <= -1-(359*k+122*r-43*e-68*w-219*g+662*i-160*b-578*v+79*D+140*y-1003*c) := by clear * - bad71;omega
  exact _goL 21 5 [k,i,c,r,e,y,g,w,v,D,b,a,((k-r+w+e)/4)] [_q15,(_p _v1),(_p (_s _v1 _v10)),_q0,_q11,_q1,(_p _v10),_q5,_q6,_q7,(_p _v8),_q2,(_al (_p (_s (_a _v3 _v1) _v7)) (_al (_p (_s (_s (_a (_a _v3 (_m 2 _v6)) (_m 2 _v1)) (_m 2 _v7)) _v4)) (_p (_s (_s (_a (_a (_a (_m 8 _v3) (_m 8 _v6)) (_m 10 _v1)) (_n 4)) (_m 10 _v7)) (_m 4 _v4))))),_q9,(_p (_s _v3 _v6)),_q3,(_al (_p (_s (_s (_a _v3 _v1) (_m 2 _v6)) (_m 3 _v2))) (_p (_s (_s (_a _v7 _v3) _v11) (_m 2 _v6)))),_q4] (_J 16 (_W 0x50816d961cacb32a392c62cc00e05b4b0d63917d2c29c96489cb0f525888) (_J 12 (_W 0x1020af05aad1c6b058d2c347960404b05b658d71c748e217cb2af05958a2c050) (_J 12 (_W 0x1e832cb88e0614b09238ef42c08bf9e0a28b0ef4582642c13796059bcf3d0659edb2c2d0) (_W 0x124493cd68e0ea4b0dc09544f0577e7866d2c09629e17a4b0c2e5838173c92249e49494f09e38)))) 18 ⟨bad,h0,h1,h12,h13,h15,h2,h28.1,h28.2,h29,h3,h30,h34,h35,h39,h4,h44,h9⟩ (by decide +kernel)
 .exact payT kn (by clear * - lg;omega) vr un np
 .have h0 : 0 <= i := by clear * - ii;omega
  have h2 : 0 <= b := by clear * - bn;omega
  have h3 : 0 <= v := by clear * - vn;omega
  have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 <= a := by clear * - an;omega
  have h12 : 0 <= a-4*c := by clear * - ca;omega
  have h15 : 0 <= 2*k-w-4*v+3*i-b-3*c := by clear * - cw;omega
  have h27 : 0 <= D+1 := by clear * - lo;omega
  have h28 : 0 <= D+(k-r+w+e)-4*((k-r+w+e)/4)+e /\ 0 <= D+2-(k-r+w+e)+4*((k-r+w+e)/4)-e := by clear * - lo tw ord zd en eu;omega
  have h29 : 0 <= y+2*(k-r+w+e)-8*((k-r+w+e)/4) := by clear * - yl tw ord zd;omega
  have h30 : 0 <= y+2 := by clear * - yl;omega
  have h31 : 0 <= -(k-r+w+e)+4*((k-r+w+e)/4) \/ 0 <= 1-(k-r+w+e)+8*((k-r+w+e)/8) := by clear * - zr tw ord zd;omega
  have h32 : 0 <= 4*((k-r+w+e)/4)-8*((k-r+w+e)/8) /\ 0 <= 4-4*((k-r+w+e)/4)+8*((k-r+w+e)/8) := by clear * - tw ord zd;omega
  have h35 : 0 <= g-32 := by clear * - ge gd;omega
  have h39 : 0 <= w-2*g-a+r /\ 0 <= -(w-2*g-a+r) := by clear * - wm;omega
  have h41 : 0 <= 4*g+4*r-2*e+5*i+2-5*w := by clear * - wp;omega
  by_contra! bad71
  have bad : 0 <= -1-(359*k+122*r-43*e-68*w-219*g+662*i-160*b-578*v+79*D+140*y-1003*c) := by clear * - bad71;omega
  exact _goL 21 5 [k,i,c,r,e,y,g,w,v,D,b,a,((k-r+w+e)/4),(0:ℤ),(0:ℤ),((k-r+w+e)/8)] [_q15,(_p _v1),(_p _v11),_q0,_q1,(_p _v10),(_p (_a _v9 (_n 1))),_q5,_q6,_q7,(_p _v8),_q2,_q36,(_p (_s (_m 4 _v12) (_m 8 _v15))),_q9,(_p (_a (_s (_s _v7 (_m 2 _v6)) _v11) _v3)),_q33,_q4] (_J 12 (_W 0x14e05c20fcb18a3910d33cceb96275cb0868581582c8af163204b107e598452c110) (_C 15 5 (_W 0x94f96a4ccb029659531c4b5962e5cb0306583072c9919606bcb1c5e588f22c6f09272c150) (_W 0x2ade59811c10009e0864b15a39203a3c12759e1830b16d659a2d2c27e960c2f4f0400279203f3c790))) 18 ⟨bad,h0,h10,h12,h15,h2,h27,h28.1,h28.2,h29,h3,h30,h31,h32.1,h35,h39.1,h41,h9⟩ (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.T60
