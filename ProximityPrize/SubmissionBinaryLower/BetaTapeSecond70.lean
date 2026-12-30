import ProximityPrize.SubmissionBinaryLower.BetaReceiptDefs76
import ProximityPrize.SubmissionBinaryLower.TerminalCompanion6407
import ProximityPrize.SubmissionBinaryLower.BetaLocal0Step63
import ProximityPrize.SubmissionBinaryLower.BetaReceiptFourPlain76
import ProximityPrize.SubmissionBinaryLower.BetaTapeOne70
set_option Elab.async false
set_option linter.all false
private def _x0 (a s d:Nat):Nat:=Nat.xor a (Nat.shiftLeft d s)
private def _x2 (a s1 d1 s2 d2:Nat):Nat:=Nat.xor (Nat.xor a (Nat.shiftLeft d1 s1)) (Nat.shiftLeft d2 s2)
private def _xL (a k s d:Nat):Nat:=Nat.xor (Nat.shiftLeft a k) (Nat.shiftLeft d s)
private def _xR (a k s d:Nat):Nat:=Nat.xor (Nat.shiftRight a k) (Nat.shiftLeft d s)
private def _h0:=0xa6614038702df0cc012040a81551049604780b00125605c04039101b8c9c412380c8d76d048b447d930e5e9237403883019
private def _h1:=0x1687d6038706389ba012040c0f440049609aec2801254062a65b4491010e22c0123827aebae448b447d930e5c059222604886819
private def _h2:=0x2d0fac387c713740e0581e880396d55e300e54e78b80391f8ed5a0e3e08f9e038e0123c6c0122cb2444c3880d19
private def _h3:=0x3775c2870f50440e045f564039603933c0e45bc3e0838f2ad8380e383a6028c0824d00e2c0db67c3880119
private def _h4:=0x150df00e98b38e003b359c7000ecb775c2891671c00e189708103832ce3800e7459c70038004d2e80e60467b603a216693e0e4c0db67c38a0120
private def _h5:=0x1671c00ed02697403b3ddd70a2429f57038317d5900e78134ba038104d2e80e5859a4f839304d2e80e440db67c38a0120
private def _h6:=0xe071803aaddd70a2422082880f50440e0c5f564039e0204b00e5c1671c039604d2e80e440db67c38a0120
private def _h7:=0x1ea0880129c0beac8004a50264816012a03775c03897394300e178071b039f017d59001277d4110038141f9e10e507d66f0392d2c8ac0e3cdb67c038a1020
private def _h8:=0x59c7000e985437c03a5ddd70a2459c7003860f50440e10b38e0039b0452f00e90970810394119ed80e9c59a4f839104d2e80e380db67c38a0123
private def _h9:=0x17d5900e97775c2890f50440e10114bc03a40f50440e5059a4f839104d2e80e3c134ba038e1671c00e340db67c38a0123
private def _ha:=0x59a4f83a82ce3800e9c5f56403a5ddd70a2459c7003860f50440e10134ba03960452f00e90970810394119ed80e400db67c38a0123
private def _hb:=0x3dc37283a8772bd00e941154cc3897038c00e19324550384e071800e843396a0396159eb00e90050dd25049401388bb8124044906c38a0523
private def _hc:=0x150df00129c04e9e4a04aa0ddd700e24059c7000486f504400e12fab2003a29d3c940e6107e784396452f000e929a48d039401fa09ec1240db67c038a1023
private def _hd:=0x2ce3800e53775c2841671c00e0c3d411038117d5900e3c59c70038e119ed80e5459a4f838c04d2e80e240db67c3850113
private def _he:=0xde1f040e5b775c2840f50440e045f56403900e4cf00e38ab60e038b03a1d40e2459c7003886f0f820e180db67c3850113
open ProximityPrize.SubmissionBinaryLower.CutSumF
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
set_option maxRecDepth 7000
set_option maxHeartbeats 12500000
private theorem uDJg {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=1) :
 0  ≤  316136*((8*a+20*ρ-8*τ))+1470912*(H)+316136*(y)-1468734*(τ)+1562000*(φ)+56791*(i)+224671*(m)-1003588*((a%2))+6291243:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol⟩:=s.z rfl
 have floor0:=info.floor.second lev
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ ∧ 0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f1 : 0 ≤ (a+y+ρ-2*τ)-a-y-ρ+2*τ ∧ 0 ≤ -((a+y+ρ-2*τ)-a-y-ρ+2*τ) := by omega
 have f2 : 0 ≤ (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ) ∧ 0 ≤ -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)) := by omega
 have f4 : 0 ≤ (a%2) ∧ 0 ≤ 1-(a%2) := by omega
 have f5 : 0 ≤ a-(a%2) := by clear * - ha;omega
 have f6 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ -(2*t-a-H-y) := by clear * - tt0;omega
 have f7 : 0 ≤ a := by clear * - ha;omega
 have f8 : 0 ≤ τ := by clear * - ht;omega
 have f9 : 0 ≤ i := by clear * - hn;omega
 have f10 : 0 ≤ m := by clear * - mn;omega
 have f11 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ -(τ-2*(τ/2)) := by clear * - dv;omega
 have f13 : 0 ≤ H+1 := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ)+12 := by clear * - d;omega
 have f15 : 0 ≤ (ucQ 2 τ) := by unfold ucQ;split_ifs <;> omega
 have f16 : 0 ≤ (ucQ 2 τ)-τ+2 := by unfold ucQ;split_ifs <;> omega
 have f19 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f22 : 0 ≤ τ-1 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a+13 := by clear * - pol;omega
 have f23 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)-a ∨ 0 ≤ (8*a+20*ρ-8*τ)-4*a+4*H+(16) := by clear * - pol;omega
 have f26 : 0 ≤ (t)-2*(t/2) ∧ 0 ≤ 1-(t)+2*(t/2) := by omega
 have f27 : 0 ≤ φ+t-2*(t/2) := by clear * - floor0;omega
 have f28 : 0 ≤ φ+1 := by clear * - floor0;omega
 have f33 : 0 ≤ (3*a+1)-(3*a+1) ∧ 0 ≤ -((3*a+1)-(3*a+1)) := by omega
 have f34 : 0 ≤ (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1) ∧ 0 ≤ -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)) := by omega
 have f35 : 0 ≤ (t+4*τ-y)-(t+4*τ-y) ∧ 0 ≤ -((t+4*τ-y)-(t+4*τ-y)) := by omega
 have f36 : 0 ≤ (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ)) ∧ 0 ≤ -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))) := by omega
 have f39 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ (a+y+ρ-2*τ) ∨ 0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1) ∨ 0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1) ∨ 0 ≤ φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y) ∨ 0 ≤ φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ)) ∨ 0 ≤ φ+(a+y+ρ-2*τ) := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).second lev
   simp only[zz,root1,fee64,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98 : 0 ≤ (ucQ 2 τ) := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f110 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ 2*(τ/2)-τ := by clear * - dv; omega
 have f111 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ a+H+y-2*t := by have xx:=s.intt;clear * - xx; omega
 have f112 : 0 ≤ τ := by exact s.ht
 have f113 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ) := by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear * - xx;omega
 have f116 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a+16 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a-16*τ-3*H+13 ∨ 0 ≤ (8*a+20*ρ-8*τ)-3*a-32*τ+20 := by
  have hp0 (h:0<τ):=s.uv5 (by decide) h
  norm_num [ubQ.uhx,ubQ.ufX] at hp0
  clear * - hp0;omega
 have f104 : 0 ≤ 3-τ ∨ 0 ≤ τ-5 ∨ 0 ≤ (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f108 : 0 ≤ 7-τ ∨ 0 ≤ τ-9 ∨ 0 ≤ (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad : 0 ≤ -1-(316136*((8*a+20*ρ-8*τ))+1470912*(H)+316136*(y)-1468734*(τ)+1562000*(φ)+56791*(i)+224671*(m)-1003588*((a%2))+6291243) := by clear * - bad64;omega
 exact _go 120 (_B 6 (_B 3 (_B 1 (_L (a%2)) (_B 2 (_L (a)) (_L (t)))) (_B 4 (_L (H)) (_B 5 (_L (y)) (_L (τ))))) (_B 9 (_B 7 (_L (i)) (_B 8 (_L (m)) (_L (τ/2)))) (_B 11 (_B 10 (_L (ρ)) (_L (t/2))) (_B 12 (_L (φ)) (_L (((ucQ 2 τ)))))))) (_B 15 (_B 7 (_B 3 (_B 1 (_L (_le (_n 0) (_v 0))) (_B 2 (_L (_le (_n 0) (_s (_n 1) (_v 0)))) (_L (_le (_n 0) (_s (_v 1) (_v 0)))))) (_B 5 (_B 4 (_L (_le (_n 0) (_s (_s (_s (_m 2 (_v 2)) (_v 1)) (_v 3)) (_v 4)))) (_L (_le (_n 0) (_g (_s (_s (_s (_m 2 (_v 2)) (_v 1)) (_v 3)) (_v 4)))))) (_B 6 (_L (_le (_n 0) (_v 1))) (_L (_le (_n 0) (_v 5)))))) (_B 11 (_B 9 (_B 8 (_L (_le (_n 0) (_v 6))) (_L (_le (_n 0) (_v 7)))) (_B 10 (_L (_le (_n 0) (_s (_v 5) (_m 2 (_v 8))))) (_L (_le (_n 0) (_g (_s (_v 5) (_m 2 (_v 8)))))))) (_B 13 (_B 12 (_L (_le (_n 0) (_a (_v 3) (_n 1)))) (_L (_le (_n 0) (_a (_s (_a (_m 8 (_v 1)) (_m 20 (_v 9))) (_m 8 (_v 5))) (_n 12))))) (_B 14 (_L (_le (_n 0) (_v 4))) (_L (_le (_n 0) (_s (_n 1) (_v 4)))))))) (_B 23 (_B 19 (_B 17 (_B 16 (_L (_al (_bo (_le (_n 0) (_g (_v 5))) (_le (_n 0) (_g (_v 4)))) (_bo (_le (_n 0) (_s (_v 5) (_n 1))) (_le (_n 0) (_s (_v 4) (_n 1)))))) (_L (_al (_le (_n 0) (_s (_v 5) (_n 1))) (_le (_n 0) (_a (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 9))) (_m 8 (_v 5))) (_v 1)) (_n 13)))))) (_B 18 (_L (_al (_le (_n 0) (_g (_v 5))) (_al (_le (_n 0) (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 9))) (_m 8 (_v 5))) (_v 1))) (_le (_n 0) (_a (_a (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 9))) (_m 8 (_v 5))) (_m 4 (_v 1))) (_m 4 (_v 3))) (_n 16)))))) (_L (_le (_n 0) (_s (_v 2) (_m 2 (_v 10))))))) (_B 21 (_B 20 (_L (_le (_n 0) (_a (_s (_n 1) (_v 2)) (_m 2 (_v 10))))) (_L (_le (_n 0) (_s (_a (_v 11) (_v 2)) (_m 2 (_v 10)))))) (_B 22 (_L (_le (_n 0) (_a (_v 11) (_n 1)))) (_L (_al (_le (_n 0) (_g (_v 5))) (_al (_le (_n 0) (_s (_g (_v 2)) (_n 1))) (_al (_le (_n 0) (_s (_s (_s (_n 1) (_v 1)) (_v 9)) (_m 6 (_v 5)))) (_al (_le (_n 0) (_s (_g (_a (_a (_a (_m 4 (_v 1)) (_m 3 (_v 4))) (_m 4 (_v 9))) (_n 1))) (_n 1))) (_al (_le (_n 0) (_s (_g (_s (_a (_v 2) (_m 4 (_v 5))) (_v 4))) (_n 1))) (_al (_le (_n 0) (_s (_g (_a (_s (_a (_v 2) (_m 4 (_v 5))) (_v 4)) (_s (_a (_a (_v 1) (_v 4)) (_v 9)) (_m 2 (_v 5))))) (_n 1))) (_al (_le (_n 0) (_s (_a (_a (_v 1) (_v 4)) (_v 9)) (_m 2 (_v 5)))) (_al (_le (_n 0) (_s (_a (_a (_a (_m 2 (_v 11)) (_m 2 (_s (_a (_a (_v 1) (_v 4)) (_v 9)) (_m 2 (_v 5))))) (_m 2 (_v 2))) (_n 3)) (_a (_m 3 (_v 1)) (_n 1)))) (_al (_le (_n 0) (_s (_a (_a (_a (_m 2 (_v 11)) (_m 2 (_s (_a (_a (_v 1) (_v 4)) (_v 9)) (_m 2 (_v 5))))) (_m 2 (_v 2))) (_n 3)) (_a (_a (_a (_m 4 (_v 1)) (_m 3 (_v 4))) (_m 4 (_v 9))) (_n 1)))) (_al (_le (_n 0) (_s (_a (_a (_a (_v 11) (_s (_a (_a (_v 1) (_v 4)) (_v 9)) (_m 2 (_v 5)))) (_v 2)) (_n 1)) (_s (_a (_v 2) (_m 4 (_v 5))) (_v 4)))) (_al (_le (_n 0) (_s (_a (_a (_a (_v 11) (_s (_a (_a (_v 1) (_v 4)) (_v 9)) (_m 2 (_v 5)))) (_v 2)) (_n 1)) (_a (_s (_a (_v 2) (_m 4 (_v 5))) (_v 4)) (_s (_a (_a (_v 1) (_v 4)) (_v 9)) (_m 2 (_v 5)))))) (_le (_n 0) (_a (_v 11) (_s (_a (_a (_v 1) (_v 4)) (_v 9)) (_m 2 (_v 5)))))))))))))))))))) (_B 27 (_B 25 (_B 24 (_L (_al (_le (_n 0) (_g (_v 5))) (_al (_le (_n 0) (_a (_s (_a (_s (_a (_m 8 (_v 1)) (_m 20 (_v 9))) (_m 8 (_v 5))) (_m 4 (_v 3))) (_m 4 (_v 1))) (_n 16))) (_al (_le (_n 0) (_a (_s (_s (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 9))) (_m 8 (_v 5))) (_v 1)) (_m 16 (_v 5))) (_m 3 (_v 3))) (_n 13))) (_le (_n 0) (_a (_s (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 9))) (_m 8 (_v 5))) (_m 3 (_v 1))) (_m 32 (_v 5))) (_n 20))))))) (_L (_al (_le (_n 0) (_s (_n 3) (_v 5))) (_al (_le (_n 0) (_s (_v 5) (_n 5))) (_le (_n 0) (_s (_v 12) (_v 5))))))) (_B 26 (_L (_le (_n 0) (_s (_g (_n 1)) (_a (_s (_a (_a (_a (_s (_a (_a (_m 316136 (_s (_a (_m 8 (_v 1)) (_m 20 (_v 9))) (_m 8 (_v 5)))) (_m 1470912 (_v 3))) (_m 316136 (_v 4))) (_m 1468734 (_v 5))) (_m 1562000 (_v 11))) (_m 56791 (_v 6))) (_m 224671 (_v 7))) (_m 1003588 (_v 0))) (_n 6291243))))) (_L _0))) (_B 29 (_B 28 (_L _0) (_L _0)) (_B 30 (_L _0) (_L _0)))))) (_E (_v 10) (-1) (_V 6 0x41a010501030213010d010b) (_J 15 (_J 16 (_Z 15 16) (_E (_v 9) (-2) (_E (_v 2) 1 (_V 7 0x101d141c08060803080d010c080b) (_E (_v 10) 0 (_V 3 0x21e011d0113) (_V 11 0x134ba00e7b775c28704d2e80e103d41103810e2fc00e5426974039404d2e80e4059a4f838f119ed80e2c0db67c3880119))) (_V 12 0x2209cf039c5f56400e6806eeb838717d5900e107a82203822fab200e5038bf0039b6348940e3c0b5c3438c150df00e2c1b6cf83880219))) (_J 22 (_Z 15 22) (_J 22 (_V 5 0x10501030216011b010b) (_J 22 (_V 4 0xc051416800f010c) (_J 22 (_V 5 0xc0505160f1b080f010c) (_J 22 (_V 6 0x10501030216080f010e010b) (_J 22 (_V 7 0x16050a0314160a1b300f010c0a0b) (_J 22 (_E (_v 8) 0 (_V 3 0x21c010f010a) (_J 17 (_Z 15 17) (_J 17 (_J 23 (_Z 23 15) (_J 23 (_V 10 _h0) (_J 23 (_V 10 _h1) (_V 10 (_x0 (_xR _h0 8 276 0xcb82ef) 0 0x11276cc000a76bb1ca2a28d9dd7698f86f6ca9d50cca57778bb829))))) (_V 11 0x205c040e73775c2870f50440e04607a2039617d5900e540e78b8391134ba00e381fe42038b102e020e240db67c3880119)))) (_J 22 (_J 17 (_Z 15 17) (_J 17 (_V 11 0xddd70a1c2fab203840d2a740e080897403810beac80e580e87503910fb9420e3c7bb5c038e0a86f80e2c0db67c3880119) (_V 11 0xddd70a1c2fab203840f50440e082fab203960171e90e443ee50838f1eed700e3808bfac38c04bf540e2c0db67c3880119))) (_J 22 (_V 11 0xddd70a1c2fab203840262280e0833b8703810beac80e58134ba039b22ca820e3c180ff038c0a86f80e2c0db67c3880119) (_J 22 (_J 17 (_Z 15 17) (_J 17 (_V 10 _h2) (_V 10 _h3))) (_J 22 (_V 9 (_xR _h3 30 1 0x96fc7c00f3e069500025c15a00010c74e51f064f7b22445b643)) (_J 17 (_Z 15 17) (_J 17 (_J 24 (_V 10 (_x0 _h2 54 0x364a408001831dbece2a2aacf798713)) (_J 24 (_J 23 (_Z 23 15) (_J 23 (_V 10 0xa66143872df0cc0e051e02c03963a600a44e41fe038e18a8d00e2c2aac703972f2bc60e602923743880319) (_J 23 (_V 10 (_xL _h2 8 0 0x609ae001ff93c356e2c241e6bb8d9620d3f2c83ed2f60874b851419)) (_V 10 0x1154cc3874c91540e0581e88039616b1b00e55216e6038e7038c00e2c4d2e803970293c2ca126044906c3880519)))) (_J 23 (_Z 23 15) (_J 23 (_V 10 (_x0 _h0 238 0x16befaf)) (_J 23 (_V 10 (_x0 _h1 260 0xf0433)) (_V 10 (_xR _h0 8 0 0xcb82ef00000691a70800011276cc000a76bb1ca2a28d9dd7698f86f6ca9d50cca57778bb829))))))) (_V 10 (_x0 _h3 73 0x1a9827031c04633c140eb01992b259db71894049cd1b193a186008107e75))))))))))))))))) 26 ⟨⟨⟨⟨f4.1,⟨f4.2,f5⟩⟩,⟨⟨f6.1,f6.2⟩,⟨f7,f8⟩⟩⟩,⟨⟨⟨f9,f10⟩,⟨f11.1,f11.2⟩⟩,⟨⟨f13,f14⟩,⟨f19.1,f19.2⟩⟩⟩⟩,⟨⟨⟨⟨f20,f22⟩,⟨f23,f26.1⟩⟩,⟨⟨f26.2,f27⟩,⟨f28,f39⟩⟩⟩,⟨⟨⟨f116,f104⟩,⟨bad,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)

private theorem uDJh {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=1) :
 0  ≤  316136*((8*a+20*ρ-8*τ))+1470912*(H)+316136*(y)-1468734*(τ)+1562000*(φ)+56791*(i)+224671*(m)-1003588*((a%2))+3002490:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl
 have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at hp
 have floor0:=info.floor.second lev
 have ze:=info.floor.firstEven (by omega)
 unfold zz at ze
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ ∧ 0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f1 : 0 ≤ (a+y+ρ-2*τ)-a-y-ρ+2*τ ∧ 0 ≤ -((a+y+ρ-2*τ)-a-y-ρ+2*τ) := by omega
 have f2 : 0 ≤ (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ) ∧ 0 ≤ -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)) := by omega
 have f3 : 0 ≤ (a%2)-a+2*(a/2) ∧ 0 ≤ -((a%2)-a+2*(a/2)) := by omega
 have f4 : 0 ≤ (a%2) ∧ 0 ≤ 1-(a%2) := by omega
 have f5 : 0 ≤ a-(a%2) := by clear * - ha;omega
 have f6 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ -(2*t-a-H-y) := by clear * - tt0;omega
 have f7 : 0 ≤ a := by clear * - ha;omega
 have f8 : 0 ≤ τ := by clear * - ht;omega
 have f9 : 0 ≤ i := by clear * - hn;omega
 have f10 : 0 ≤ m := by clear * - mn;omega
 have f11 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ -(τ-2*(τ/2)) := by clear * - dv;omega
 have f12 : 0 ≤ (ρ)-2*(ρ/2) ∧ 0 ≤ 1-(ρ)+2*(ρ/2) := by omega
 have f13 : 0 ≤ H+1 := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ)+8 := by clear * - d;omega
 have f15 : 0 ≤ (ucQ 2 τ) := by unfold ucQ;split_ifs <;> omega
 have f16 : 0 ≤ (ucQ 2 τ)-τ+2 := by unfold ucQ;split_ifs <;> omega
 have f19 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f21 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a+12 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a-16*τ-3*H+11 ∨ 0 ≤ (8*a+20*ρ-8*τ)-3*a-32*τ+15 := by clear * - hp;omega
 have f23 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)-a ∨ 0 ≤ (8*a+20*ρ-8*τ)-4*a+4*H+(12) := by clear * - pol;omega
 have f24 : 0 ≤ (8*a+20*ρ-8*τ)-a+11 ∨ 0 ≤ (8*a+20*ρ-8*τ)-4*a+4*H+(12) := by clear * - pol;omega
 have f26 : 0 ≤ (8*a+20*ρ-8*τ)+7 ∨ 0 ≤ H-a-1 ∧ 0 ≤ τ-1 := by clear * - d pos;omega
 have f27 : 0 ≤ (8*a+20*ρ-8*τ)-(-3) ∨ 0 ≤ (-5)-(8*a+20*ρ-8*τ) ∨ 0 ≤ τ-(1) ∨ 0 ≤ (-1)-τ ∨ 0 ≤ a-(8) ∨ 0 ≤ (6)-a ∨ 0 ≤ H-5 := by clear * - first;omega
 have f31 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)) := by clear * - ze;omega
 have f32 : 0 ≤ (t)-2*(t/2) ∧ 0 ≤ 1-(t)+2*(t/2) := by omega
 have f33 : 0 ≤ φ+t-2*(t/2) := by clear * - floor0;omega
 have f34 : 0 ≤ φ+1 := by clear * - floor0;omega
 have f39 : 0 ≤ (3*a+1)-(3*a+1) ∧ 0 ≤ -((3*a+1)-(3*a+1)) := by omega
 have f40 : 0 ≤ (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1) ∧ 0 ≤ -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)) := by omega
 have f41 : 0 ≤ (t+4*τ-y)-(t+4*τ-y) ∧ 0 ≤ -((t+4*τ-y)-(t+4*τ-y)) := by omega
 have f42 : 0 ≤ (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ)) ∧ 0 ≤ -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))) := by omega
 have f45 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ (a+y+ρ-2*τ) ∨ 0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1) ∨ 0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1) ∨ 0 ≤ φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y) ∨ 0 ≤ φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ)) ∨ 0 ≤ φ+(a+y+ρ-2*τ) := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).second lev
   simp only[zz,root1,fee64,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98 : 0 ≤ (ucQ 2 τ) := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f110 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ 2*(τ/2)-τ := by clear * - dv; omega
 have f111 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ a+H+y-2*t := by have xx:=s.intt;clear * - xx; omega
 have f112 : 0 ≤ τ := by exact s.ht
 have f113 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ) := by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear * - xx;omega
 have f104 : 0 ≤ 3-τ ∨ 0 ≤ τ-5 ∨ 0 ≤ (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f108 : 0 ≤ 7-τ ∨ 0 ≤ τ-9 ∨ 0 ≤ (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad : 0 ≤ -1-(316136*((8*a+20*ρ-8*τ))+1470912*(H)+316136*(y)-1468734*(τ)+1562000*(φ)+56791*(i)+224671*(m)-1003588*((a%2))+3002490) := by clear * - bad64;omega
 exact _go 120 (_B 7 (_B 3 (_B 1 (_L (a%2)) (_B 2 (_L (a)) (_L (a/2)))) (_B 5 (_B 4 (_L (t)) (_L (H))) (_B 6 (_L (y)) (_L (τ))))) (_B 11 (_B 9 (_B 8 (_L (i)) (_L (m))) (_B 10 (_L (τ/2)) (_L (ρ)))) (_B 13 (_B 12 (_L (ρ/2)) (_L ((a+y+ρ-2*τ)/2))) (_B 14 (_L (t/2)) (_L (φ)))))) (_B 27 (_B 13 (_B 6 (_B 3 (_B 1 (_L (_le (_n 0) (_a (_s (_v 0) (_v 1)) (_m 2 (_v 2))))) (_B 2 (_L (_le (_n 0) (_g (_a (_s (_v 0) (_v 1)) (_m 2 (_v 2)))))) (_L (_le (_n 0) (_v 0))))) (_B 4 (_L (_le (_n 0) (_s (_n 1) (_v 0)))) (_B 5 (_L (_le (_n 0) (_s (_v 1) (_v 0)))) (_L (_le (_n 0) (_s (_s (_s (_m 2 (_v 3)) (_v 1)) (_v 4)) (_v 5))))))) (_B 9 (_B 7 (_L (_le (_n 0) (_g (_s (_s (_s (_m 2 (_v 3)) (_v 1)) (_v 4)) (_v 5))))) (_B 8 (_L (_le (_n 0) (_v 1))) (_L (_le (_n 0) (_v 6))))) (_B 11 (_B 10 (_L (_le (_n 0) (_v 7))) (_L (_le (_n 0) (_v 8)))) (_B 12 (_L (_le (_n 0) (_s (_v 6) (_m 2 (_v 9))))) (_L (_le (_n 0) (_g (_s (_v 6) (_m 2 (_v 9)))))))))) (_B 20 (_B 16 (_B 14 (_L (_le (_n 0) (_s (_v 10) (_m 2 (_v 11))))) (_B 15 (_L (_le (_n 0) (_a (_s (_n 1) (_v 10)) (_m 2 (_v 11))))) (_L (_le (_n 0) (_a (_v 4) (_n 1)))))) (_B 18 (_B 17 (_L (_le (_n 0) (_a (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_n 8)))) (_L (_le (_n 0) (_v 5)))) (_B 19 (_L (_le (_n 0) (_s (_n 1) (_v 5)))) (_L (_al (_bo (_le (_n 0) (_g (_v 6))) (_le (_n 0) (_g (_v 5)))) (_bo (_le (_n 0) (_s (_v 6) (_n 1))) (_le (_n 0) (_s (_v 5) (_n 1))))))))) (_B 23 (_B 21 (_L (_al (_le (_n 0) (_g (_v 6))) (_al (_le (_n 0) (_a (_s (_a (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_m 4 (_v 4))) (_m 4 (_v 1))) (_n 12))) (_al (_le (_n 0) (_a (_s (_s (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_v 1)) (_m 16 (_v 6))) (_m 3 (_v 4))) (_n 11))) (_le (_n 0) (_a (_s (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_m 3 (_v 1))) (_m 32 (_v 6))) (_n 15))))))) (_B 22 (_L (_al (_le (_n 0) (_g (_v 6))) (_al (_le (_n 0) (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_v 1))) (_le (_n 0) (_a (_a (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_m 4 (_v 1))) (_m 4 (_v 4))) (_n 12)))))) (_L (_al (_le (_n 0) (_a (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_v 1)) (_n 11))) (_le (_n 0) (_a (_a (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_m 4 (_v 1))) (_m 4 (_v 4))) (_n 12))))))) (_B 25 (_B 24 (_L (_al (_le (_n 0) (_a (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_n 7))) (_bo (_le (_n 0) (_s (_s (_v 4) (_v 1)) (_n 1))) (_le (_n 0) (_s (_v 6) (_n 1)))))) (_L (_al (_le (_n 0) (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_g (_n 3)))) (_al (_le (_n 0) (_s (_g (_n 5)) (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))))) (_al (_le (_n 0) (_s (_v 6) (_n 1))) (_al (_le (_n 0) (_s (_g (_n 1)) (_v 6))) (_al (_le (_n 0) (_s (_v 1) (_n 8))) (_al (_le (_n 0) (_s (_n 6) (_v 1))) (_le (_n 0) (_s (_v 4) (_n 5))))))))))) (_B 26 (_L (_le (_n 0) (_s (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))) (_m 2 (_v 12))))) (_L (_le (_n 0) (_g (_s (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))) (_m 2 (_v 12))))))))))) (_B 41 (_B 34 (_B 30 (_B 28 (_L (_le (_n 0) (_s (_v 3) (_m 2 (_v 13))))) (_B 29 (_L (_le (_n 0) (_a (_s (_n 1) (_v 3)) (_m 2 (_v 13))))) (_L (_le (_n 0) (_s (_a (_v 14) (_v 3)) (_m 2 (_v 13))))))) (_B 32 (_B 31 (_L (_le (_n 0) (_a (_v 14) (_n 1)))) (_L (_al (_le (_n 0) (_g (_v 6))) (_al (_le (_n 0) (_s (_g (_v 3)) (_n 1))) (_al (_le (_n 0) (_s (_s (_s (_n 1) (_v 1)) (_v 10)) (_m 6 (_v 6)))) (_al (_le (_n 0) (_s (_g (_a (_a (_a (_m 4 (_v 1)) (_m 3 (_v 5))) (_m 4 (_v 10))) (_n 1))) (_n 1))) (_al (_le (_n 0) (_s (_g (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5))) (_n 1))) (_al (_le (_n 0) (_s (_g (_a (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5)) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))))) (_n 1))) (_al (_le (_n 0) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6)))) (_al (_le (_n 0) (_s (_a (_a (_a (_m 2 (_v 14)) (_m 2 (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))))) (_m 2 (_v 3))) (_n 3)) (_a (_m 3 (_v 1)) (_n 1)))) (_al (_le (_n 0) (_s (_a (_a (_a (_m 2 (_v 14)) (_m 2 (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))))) (_m 2 (_v 3))) (_n 3)) (_a (_a (_a (_m 4 (_v 1)) (_m 3 (_v 5))) (_m 4 (_v 10))) (_n 1)))) (_al (_le (_n 0) (_s (_a (_a (_a (_v 14) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6)))) (_v 3)) (_n 1)) (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5)))) (_al (_le (_n 0) (_s (_a (_a (_a (_v 14) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6)))) (_v 3)) (_n 1)) (_a (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5)) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6)))))) (_le (_n 0) (_a (_v 14) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6)))))))))))))))))) (_B 33 (_L (_le (_n 0) (_s (_g (_n 1)) (_a (_s (_a (_a (_a (_s (_a (_a (_m 316136 (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6)))) (_m 1470912 (_v 4))) (_m 316136 (_v 5))) (_m 1468734 (_v 6))) (_m 1562000 (_v 14))) (_m 56791 (_v 7))) (_m 224671 (_v 8))) (_m 1003588 (_v 0))) (_n 3002490))))) (_L _0)))) (_B 37 (_B 35 (_L _0) (_B 36 (_L _0) (_L _0))) (_B 39 (_B 38 (_L _0) (_L _0)) (_B 40 (_L _0) (_L _0))))) (_B 48 (_B 44 (_B 42 (_L _0) (_B 43 (_L _0) (_L _0))) (_B 46 (_B 45 (_L _0) (_L _0)) (_B 47 (_L _0) (_L _0)))) (_B 51 (_B 49 (_L _0) (_B 50 (_L _0) (_L _0))) (_B 53 (_B 52 (_L _0) (_L _0)) (_B 54 (_L _0) (_L _0))))))) (_E (_v 3) (-1) (_V 5 0x221010701050111010f) (_J 19 (_E (_v 13) (-1) (_V 3 0x2230121011c) (_J 23 (_E (_v 10) (-1) (_E (_v 11) (-1) (_E (_v 14) (-1) (_E (_v 1) 1 (_V 4 0x827142408080117) (_E (_v 12) 0 (_V 6 0x28280c27141a011720131411) (_E (_s (_a (_m 2 (_v 1)) (_m 5 (_v 10))) (_m 2 (_v 6))) 0 (_E (_v 10) (-2) (_J 22 (_E (_v 3) 1 (_V 7 0x102b142a0808080501170811080f) (_E (_v 13) 0 (_V 3 0x22c012b011c) (_E (_s (_a (_m 2 (_v 1)) (_m 5 (_v 10))) (_m 2 (_v 6))) (-2) (_V 2 0x42d0117) (_E (_v 12) 1 (_V 6 0x102e0c2a081a011708130811) (_E (_v 11) (-2) (_J 24 (_E (_v 2) 3 (_V 7 0x1030282f0808080308000118140e) (_E (_v 3) 3 (_V 7 0x23102300105010201010111010f) (_E (_v 13) 1 (_V 3 0x2320131011c) (_E (_v 2) 4 (_V 13 _h4) (_E (_v 4) (-1) (_E (_v 2) 5 (_E (_v 10) (-5) (_V 6 0x143610350808080308000118) (_V 13 (_x0 _h4 74 0x546d219a58a83fa2ec3bc48f0106c377822a94b36ff85971fd30428ee95f001b38fc3800742e0ab001903eacc0000ada5))) (_V 5 0x4290235010201010116)) (_V 11 _h5)))))) (_J 24 (_V 2 0x42d0118) (_J 24 (_Z 19 24) (_J 24 (_Z 24 8) (_J 24 (_E (_v 2) 3 (_V 4 0x230010301000118) (_E (_v 13) 1 (_V 6 0x4310105021c01180111010f) (_E (_v 10) (-5) (_V 4 0x729053202080216) (_V 12 (_x0 _h5 55 0xa86f8074c4853c0003283168000400000000e064e000a310ba800e9418b400380d38d000003fbf300625cbd2c001))))) (_J 24 (_V 5 0x282f080808180117140e) (_V 9 (_x2 _h5 261 0xb38e00768134ba01d9800000000a5a3 130 0x12a3280064000000001)))))))) (_V 12 (_x2 _h5 261 0xe78b801d7adafa00035a8e5b4551f9ea82020a5a3 56 0x8916a00182516b000d00063f801c3d3008007))))))) (_V 10 _h6)) (_V 11 (_x2 _h6 252 0x4d2e800ea0e76bf1ba9770add2e649a001 55 0x4927e0007122c14006825465000f))) (_V 9 (_x2 _h6 244 0xe071803b9967704835554001 55 0x28db1c00200a74c000e25465000f))))) (_E (_v 1) 1 (_V 4 0x827142408080117) (_E (_v 3) 0 (_V 5 0x228012701050111010f) (_E (_v 2) 0 (_V 4 0x229012701030100) (_E (_v 12) 0 (_V 13 0x5be1980ea61aaa003a84780b00e9805e650a04aa0299850e250d5500386bcca140e68b7c33038117e9390e5c05c52f6849387ed8c0e4429237438a0320) (_E (_v 2) 1 (_V 12 (_x0 _h5 55 0xbeac8074ccb680000fe4a8c80032000000044c74f0016bdcd6800eb2546400307a601000b26e703006225465000f)) (_E (_v 3) 1 (_V 7 0x22c022b0105010201010111010f) (_J 22 (_E (_v 13) 0 (_V 3 0x22d012c011c) (_E (_v 1) 4 (_V 12 (_x0 _h4 130 0x5437c03a63b36100055f0141001cf1348a2ae9bd821858e1fd30428ea490001b192184000400000000f)) (_E (_v 12) 1 (_V 6 0x282f0c2e141a011720131411) (_E (_s (_a (_m 2 (_v 1)) (_m 5 (_v 10))) (_m 2 (_v 6))) (-1) (_J 24 (_V 2 0x4300118) (_J 24 (_V 6 0x282f200814190d180c161422) (_J 24 (_Z 19 24) (_J 24 (_Z 24 8) (_J 24 (_V 3 0x43001180116) (_J 24 (_V 11 (_x0 _h5 55 0x348a000964a8c80038000000044c74f0016310ba800eb2546400307a601000726e703006225465000f)) (_V 9 (_x0 _h6 92 0xe071803bd084704bf5554001000000000006914000606d65800004fd538005)))))))) (_V 9 0x17d5900e984d2e803b0ddd70a243d411038316693e0e4c134ba03911671c00e3c0db67c38a0120))))) (_V 12 0xbeac803a60e42f80eb0f504403ab01bbae0e241c85f03861ea0880e04d53c2970970810e58b349f03930284540e441b6cf838a0220))))))))) (_V 3 0x2250124010d)) (_V 11 (_x0 _h5 55 0xec17c000812a328002400000000d2c6e00080348a000c05c1560004260ef000403fbf3006273a52c001))) (_Z 19 36))) (_J 23 (_E (_v 9) 0 (_V 3 0x2230113010c) (_J 31 (_Z 19 31) (_J 31 (_Z 31 33) (_J 31 (_V 5 0x4002a30c07141f0117800b) (_J 31 (_V 6 0x10230c07051f01170f22080b) (_J 31 (_V 5 0x8230121011f0112040b) (_J 31 (_V 6 0x602314210c07141f0117300b) (_J 31 (_E (_v 3) 1 (_V 12 (_x2 _h6 244 0x1cf17003a40107e784128f77bc5913a483dd91fa5ca88117 55 0x4781d0002aae46800330e425400d)) (_E (_v 13) 0 (_V 3 0x2250124011c) (_J 21 (_Z 19 21) (_J 21 (_E (_v 1) 3 (_V 13 (_x0 _h4 57 0x2820d6ff4b130f871d3532a1b874f67b4611c6dad60b821e676788002a64cd000043243080018983bc000ac70c400184acd7e003)) (_E (_v 2) 1 (_V 4 0x227012601030100) (_J 20 (_Z 19 20) (_J 20 (_E (_v 3) 2 (_V 13 _h7) (_E (_v 12) 0 (_E (_v 3) 3 (_E (_v 10) (-1) (_V 8 0x102b062a08290305041a01150722030f) (_V 11 0x41f9e10eac40b8083a8ddd70a24205c043861e803f0e7c3d411038317d5900e788711603920e5abf0e3c0db67c38a0120)) (_V 11 0x646bb6812a984384038903235db4121818831bd049f06b31dc0120c29b5bc0049e223b940e5406ae664c4940727df28124805ffd64048a7020)) (_V 12 0x8170103a3303d100ea7775c2890f50440e0c5f564039e181e880e640e78b8394134ba00e481fe42038f102e020e2c0db67c38a0120))) (_J 20 (_V 12 (_x0 _h5 55 0x9a5d0074af7f68800bea396d156e1e7e08782968c000033f4a000006bb9c00380000000011b3f570038642f5400d)) (_V 14 (_x0 _h4 57 0xa37c01d397df16ff4d4e56080838842080515726e3e0878d59ca000a642f2800f173738003825465000a01e2840014363040016cacd7e003))))))) (_E (_v 1) 3 (_V 13 (_x0 _h4 57 0x2820d6ff4b130f871d3532a1b874f67b4611c6dad60b821e676788002a64cd000043243080018983bc000ac70c400184acd7e003)) (_E (_v 2) 1 (_V 4 0x227012601030100) (_E (_v 3) 2 (_V 13 (_x0 _h7 130 0x1)) (_E (_v 12) 0 (_E (_v 6) 2 (_V 12 0x7a82203a71093dc0e98be68f83aa1f7d400ea7775c28917d5900e783efa8039a0f50440e041671c03951491880e880db67c38a0120) (_E (_v 9) 1 (_V 3 0x22b012a010c) (_V 11 (_x2 _h5 261 0x1b16e2003fa8e5b4555e1af822c0a5a3 55 0x3a66300282f329000208c81b003829f9d400d)))) (_V 12 0x8170103a3303d100ea7775c2890f50440e0c5f564039e181e880e640e78b8395134ba00e481fe42038f102e020e2c0db67c38a0120))))))))) (_J 31 (_E (_v 10) 0 (_J 21 (_Z 19 21) (_J 21 (_V 12 0x41d44404a401aec8dc128c184384389536b780e194dade039f6b31dc0e0c9a5d00395d87e100e4926c32038fd7646e0e2c5ffd6438a0720) (_E (_v 14) 1 (_V 12 (_x0 _h5 55 0xa86f8074a752480008478f2a002000000000e064e000a0348a000085c15600040000000009475b300028f1e5400d)) (_V 10 0x5f56403a5381c600e93775c2890f50440e0c0812c0397059c700e54134ba03a208820a4c0db67c38a0120)))) (_V 11 0x9d3c940e900ddd7038927c6780e1cbeac803863d41100e10beac8039f06aaaf0e5deed7003922a1be00e3c36d9f038a0420)) (_J 31 (_V 12 (_x0 _h5 55 0x22ca820746256b2000aea396d157b224e08780cbca0038310ba800e81688a002c0d445001a0f26f700384c30d400d)) (_J 31 (_J 22 (_J 21 (_Z 19 21) (_J 21 (_V 11 0x1f1dab4128c2d0fac389607a200e7f1c4dd0383d55e300e78e78b80395823e780e48048f1b0048ff8ed5a0e2cb2444c38a0d20) (_V 11 0x29a5d0c128c0a66143894780b00e7cb7c3303833a600a582aac703958088a80e4862a34038f014d2e86122c29237438a0320))) (_V 11 0xde1f040e8f775c28917d5900e7c3d41103830e980a5c0e4cf03962ad8380e4820934038f6f0f820e2c0db67c38a0120)) (_J 31 (_V 10 (_x0 _h6 55 0x48f10c3740ee15ba5cf6e89022e0000000000983bc0012220c3000289f6d80032987fd400d)) (_J 21 (_Z 19 21) (_J 21 (_E (_s (_a (_m 2 (_v 1)) (_m 5 (_v 10))) (_m 2 (_v 6))) 0 (_V 11 (_x0 _h5 55 0x79bb600080b6baa002000000000ed4660038310ba800e854f0c00282fa080002000c7f003816d75400d)) (_J 20 (_Z 19 20) (_J 20 (_E (_v 2) 1 (_E (_v 3) 1 (_V 12 (_x0 _h5 55 0xe4cf0074c31ed200080b6baa002000000000218d6000c00000000085c156000400cea0002196bc7003816d75400d)) (_V 13 (_x2 _h4 350 0xe7b9c00006eda3800591ad610011 57 0x642f2800e0e4750003c6eda3800003b99e001a71d5600180ce83e003))) (_E (_v 10) (-1) (_V 11 (_x2 _h5 261 0x15c8b000241a17a8008000000000a5a3 55 0x34e340028029d30001095deb00620d0bd400d)) (_V 11 0x9d3c940e9862dfb83a503775c0e257d590039f30e5190e0c316fdc38106aaaf0e55302a8039259c7000e3c36d9f038a0420))) (_J 20 (_V 11 0x62a65b4128c2d0fac389607a200e7f1c4dd0383d55e300e78e78b8039421c4580e480745bd8048f031532da122cb2444c38a0d20) (_V 11 0x5278594128c1154cc389607a200e7d32455038316b1b00e784d2e80394485b980e49c0e30038f0293c2ca122c44906c38a0520))))) (_E (_v 4) (-1) (_E (_v 1) 0 (_V 11 (_x0 _h5 55 0x17d9e80088b6baa0020000000002968c000e00000000083b99e002c2fa080002000c7f003816d75400d)) (_E (_v 3) 0 (_V 5 0x226012501050122010f) (_E (_v 2) 0 (_V 7 0x227022601240106010301000112) (_E (_v 1) 2 (_V 12 0x7a82203a71f72840e8c3c57903a8ddd70a245f564039f0f50440e040e87503951302a80e481fa9c038f0fb9420e2c0db67c38a0120) (_E (_v 3) 1 (_V 5 0x229012801050122010f) (_E (_v 2) 1 (_V 7 0x124022a02290106010301000112) (_E (_v 3) 2 (_V 13 (_x0 _h4 57 0x53fba000a65909000c23b3c4003000000000cb2120006642f2800e11d9e200382ba02800a839f1600140d3d180168ce83e003)) (_V 11 0x223b940e90040b80804ab0ddd700e2605c040386e01c6c0e7fd411003839d3c940e7907e78439501145dfc1248db67c038a1020)))))))) (_E (_s (_a (_m 2 (_v 1)) (_m 5 (_v 10))) (_m 2 (_v 6))) (-2) (_V 2 0x4250117) (_E (_v 2) 0 (_V 12 (_x0 _h5 55 0xe4cf0074c0000000080b6baa002000000000ed466003814914800e854f0c00020ee67800082b5cb000216d75400d)) (_V 12 (_x0 _h5 55 0x3a600560ec54fdbd6dd514560fc15ba5c1b544cf0111b50bd4ec3f44402000ee67800182b5cb000216d75400d))))))))))))))))))) (_E (_v 9) 0 (_V 3 0x2240113010c) (_J 31 (_Z 19 31) (_J 31 (_Z 31 33) (_J 31 (_V 5 0x4002a40c07141f0110800b) (_J 31 (_V 6 0x10240c07051f0f220110080b) (_J 31 (_V 7 0x102402070105021f01170112080b) (_J 31 (_V 8 0x602420070a05141f0a170a220110300b) (_J 31 (_V 11 (_x2 _h5 261 0x2e48220021a8e5b454b5acb822c0a5a3 55 0x95194002c488f600020a4e93000643445400d)) (_J 31 (_V 12 (_x0 _h5 55 0xfb9420749974d945585b78ef09706e3e08782968c000e387eb0000872a08002c347f300020ae475000616d75400d)) (_J 31 (_V 12 (_x0 _h5 55 0x22ca820749974d9455c7042ef09706e3e08780cbca0038310ba800e872a08002c00000001a08356100064c30d400d)) (_J 31 (_V 11 0xde1f040e93775c2890824d00e1c5f564039f0f50440e0c59c7003972ad8380e480e87503906f0f820e2c0db67c38a0120) (_J 31 (_V 11 0x91da040e93775c2891671c00e1c5f564039f0f50440e0c59c7003971302a80e48134ba039048ed020e2c0db67c38a0120) (_V 11 (_x0 _h5 55 0x1206880086a396d1577f20e0870ed4660038310ba800e895194002c2fa0800020ae475000616d75400d))))))))))))))))) 33 ⟨⟨⟨⟨⟨f3.1,⟨f3.2,f4.1⟩⟩,⟨f4.2,⟨f5,f6.1⟩⟩⟩,⟨⟨f6.2,⟨f7,f8⟩⟩,⟨⟨f9,f10⟩,⟨f11.1,f11.2⟩⟩⟩⟩,⟨⟨⟨f12.1,⟨f12.2,f13⟩⟩,⟨⟨f14,f19.1⟩,⟨f19.2,f20⟩⟩⟩,⟨⟨f21,⟨f23,f24⟩⟩,⟨⟨f26,f27⟩,⟨f31.1,f31.2⟩⟩⟩⟩⟩,⟨⟨⟨⟨f32.1,⟨f32.2,f33⟩⟩,⟨⟨f34,f45⟩,⟨bad,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩,⟨⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)

private theorem uDJi {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=1) :
 0  ≤  316136*((8*a+20*ρ-8*τ))+1470912*(H)+316136*(y)-1468734*(τ)+1562000*(φ)+56791*(i)+224671*(m)-1003588*((a%2))-283376*(if (1:ℤ) ≤ a then (1:ℤ) else 0)+0:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl
 have hp:=s.umi
 have floor0:=info.floor.second lev
 have ze:=info.floor.firstEven (by omega)
 unfold zz at ze
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ ∧ 0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f1 : 0 ≤ (a+y+ρ-2*τ)-a-y-ρ+2*τ ∧ 0 ≤ -((a+y+ρ-2*τ)-a-y-ρ+2*τ) := by omega
 have f2 : 0 ≤ (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ) ∧ 0 ≤ -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)) := by omega
 have f3 : 0 ≤ (a%2)-a+2*(a/2) ∧ 0 ≤ -((a%2)-a+2*(a/2)) := by omega
 have f4 : 0 ≤ (a%2) ∧ 0 ≤ 1-(a%2) := by omega
 have f5 : 0 ≤ a-(a%2) := by clear * - ha;omega
 have f6 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ -(2*t-a-H-y) := by clear * - tt0;omega
 have f7 : 0 ≤ a := by clear * - ha;omega
 have f8 : 0 ≤ τ := by clear * - ht;omega
 have f9 : 0 ≤ i := by clear * - hn;omega
 have f10 : 0 ≤ m := by clear * - mn;omega
 have f11 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ -(τ-2*(τ/2)) := by clear * - dv;omega
 have f13 : 0 ≤ H := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ) := by clear * - d;omega
 have f15 : 0 ≤ (ucQ 2 τ) := by unfold ucQ;split_ifs <;> omega
 have f16 : 0 ≤ (ucQ 2 τ)-τ+2 := by unfold ucQ;split_ifs <;> omega
 have f19 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f21 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a+(-4) ∨ 0 ≤ (8*a+20*ρ-8*τ)-a-16*τ-3*H+3 ∨ 0 ≤ (8*a+20*ρ-8*τ)-3*a-32*τ+5 := by clear * - hp;omega
 have f22 : 0 ≤ τ-1 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a+0 := by clear * - pol;omega
 have f26 : 0 ≤ -a ∧ 0 ≤ -(if (1:ℤ) ≤ a then (1:ℤ) else 0) ∨ 0 ≤ a-1 ∧ 0 ≤ (if (1:ℤ) ≤ a then (1:ℤ) else 0)-1 ∧ 0 ≤ 1-(if (1:ℤ) ≤ a then (1:ℤ) else 0) := by split_ifs <;> omega
 have f27 : 0 ≤ 1-(if (1:ℤ) ≤ a then (1:ℤ) else 0) := by split_ifs <;> omega
 have f28 : 0 ≤ (8*a+20*ρ-8*τ)-1 ∨ 0 ≤ -τ ∨ 0 ≤ H-a-1 := by clear * - pos d;omega
 have f35 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)) := by clear * - ze;omega
 have f36 : 0 ≤ (t)-2*(t/2) ∧ 0 ≤ 1-(t)+2*(t/2) := by omega
 have f37 : 0 ≤ φ+t-2*(t/2) := by clear * - floor0;omega
 have f38 : 0 ≤ φ+1 := by clear * - floor0;omega
 have f39 : 0 ≤ ((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2) ∧ 0 ≤ 1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2) := by omega
 have f40 : 0 ≤ ((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2) ∧ 0 ≤ -(((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)) := by omega
 have f42 : 0 ≤ (((a+y+ρ-2*τ+t)/2)+t)-2*(((a+y+ρ-2*τ+t)/2+t)/2) ∧ 0 ≤ 1-(((a+y+ρ-2*τ+t)/2)+t)+2*(((a+y+ρ-2*τ+t)/2+t)/2) := by omega
 have f43 : 0 ≤ (3*a+1)-(3*a+1) ∧ 0 ≤ -((3*a+1)-(3*a+1)) := by omega
 have f44 : 0 ≤ (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1) ∧ 0 ≤ -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)) := by omega
 have f45 : 0 ≤ (t+4*τ-y)-(t+4*τ-y) ∧ 0 ≤ -((t+4*τ-y)-(t+4*τ-y)) := by omega
 have f46 : 0 ≤ (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ)) ∧ 0 ≤ -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))) := by omega
 have f48 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ (a+y+ρ-2*τ)+t ∨ 0 ≤ 2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.2
   simp only[zz,root1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f49 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ (a+y+ρ-2*τ) ∨ 0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1) ∨ 0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1) ∨ 0 ≤ φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y) ∨ 0 ≤ φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ)) ∨ 0 ≤ φ+(a+y+ρ-2*τ) := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).second lev
   simp only[zz,root1,fee64,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98 : 0 ≤ (ucQ 2 τ) := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f110 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ 2*(τ/2)-τ := by clear * - dv; omega
 have f111 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ a+H+y-2*t := by have xx:=s.intt;clear * - xx; omega
 have f112 : 0 ≤ τ := by exact s.ht
 have f113 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ) := by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear * - xx;omega
 have f104 : 0 ≤ 3-τ ∨ 0 ≤ τ-5 ∨ 0 ≤ (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f108 : 0 ≤ 7-τ ∨ 0 ≤ τ-9 ∨ 0 ≤ (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad : 0 ≤ -1-(316136*((8*a+20*ρ-8*τ))+1470912*(H)+316136*(y)-1468734*(τ)+1562000*(φ)+56791*(i)+224671*(m)-1003588*((a%2))-283376*(if (1:ℤ) ≤ a then (1:ℤ) else 0)+0) := by clear * - bad64;omega
 exact _go 120 (_B 8 (_B 4 (_B 2 (_B 1 (_L (a%2)) (_L (a))) (_B 3 (_L (a/2)) (_L (t)))) (_B 6 (_B 5 (_L (H)) (_L (y))) (_B 7 (_L (τ)) (_L (i))))) (_B 12 (_B 10 (_B 9 (_L (m)) (_L (τ/2))) (_B 11 (_L (ρ)) (_L (((if (1:ℤ) ≤ a then (1:ℤ) else 0)))))) (_B 14 (_B 13 (_L ((a+y+ρ-2*τ)/2)) (_L (t/2))) (_B 15 (_L (φ)) (_B 16 (_L ((a+y+ρ-2*τ+t)/2)) (_L (((a+y+ρ-2*τ+t)/2+t)/2))))))) (_B 26 (_B 13 (_B 6 (_B 3 (_B 1 (_L (_le (_n 0) (_a (_s (_v 0) (_v 1)) (_m 2 (_v 2))))) (_B 2 (_L (_le (_n 0) (_g (_a (_s (_v 0) (_v 1)) (_m 2 (_v 2)))))) (_L (_le (_n 0) (_v 0))))) (_B 4 (_L (_le (_n 0) (_s (_n 1) (_v 0)))) (_B 5 (_L (_le (_n 0) (_s (_v 1) (_v 0)))) (_L (_le (_n 0) (_s (_s (_s (_m 2 (_v 3)) (_v 1)) (_v 4)) (_v 5))))))) (_B 9 (_B 7 (_L (_le (_n 0) (_g (_s (_s (_s (_m 2 (_v 3)) (_v 1)) (_v 4)) (_v 5))))) (_B 8 (_L (_le (_n 0) (_v 1))) (_L (_le (_n 0) (_v 6))))) (_B 11 (_B 10 (_L (_le (_n 0) (_v 7))) (_L (_le (_n 0) (_v 8)))) (_B 12 (_L (_le (_n 0) (_s (_v 6) (_m 2 (_v 9))))) (_L (_le (_n 0) (_g (_s (_v 6) (_m 2 (_v 9)))))))))) (_B 19 (_B 16 (_B 14 (_L (_le (_n 0) (_v 4))) (_B 15 (_L (_le (_n 0) (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))))) (_L (_le (_n 0) (_v 5))))) (_B 17 (_L (_le (_n 0) (_s (_n 1) (_v 5)))) (_B 18 (_L (_al (_bo (_le (_n 0) (_g (_v 6))) (_le (_n 0) (_g (_v 5)))) (_bo (_le (_n 0) (_s (_v 6) (_n 1))) (_le (_n 0) (_s (_v 5) (_n 1)))))) (_L (_al (_le (_n 0) (_g (_v 6))) (_al (_le (_n 0) (_a (_s (_a (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_m 4 (_v 4))) (_m 4 (_v 1))) (_g (_n 4)))) (_al (_le (_n 0) (_a (_s (_s (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_v 1)) (_m 16 (_v 6))) (_m 3 (_v 4))) (_n 3))) (_le (_n 0) (_a (_s (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_m 3 (_v 1))) (_m 32 (_v 6))) (_n 5)))))))))) (_B 22 (_B 20 (_L (_al (_le (_n 0) (_s (_v 6) (_n 1))) (_le (_n 0) (_a (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_v 1)) (_n 0))))) (_B 21 (_L (_al (_bo (_le (_n 0) (_g (_v 1))) (_le (_n 0) (_g (_v 11)))) (_bo (_le (_n 0) (_s (_v 1) (_n 1))) (_bo (_le (_n 0) (_s (_v 11) (_n 1))) (_le (_n 0) (_s (_n 1) (_v 11))))))) (_L (_le (_n 0) (_s (_n 1) (_v 11)))))) (_B 24 (_B 23 (_L (_al (_le (_n 0) (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_n 1))) (_al (_le (_n 0) (_g (_v 6))) (_le (_n 0) (_s (_s (_v 4) (_v 1)) (_n 1)))))) (_L (_le (_n 0) (_s (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))) (_m 2 (_v 12)))))) (_B 25 (_L (_le (_n 0) (_g (_s (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))) (_m 2 (_v 12)))))) (_L (_le (_n 0) (_s (_v 3) (_m 2 (_v 13)))))))))) (_B 39 (_B 32 (_B 29 (_B 27 (_L (_le (_n 0) (_a (_s (_n 1) (_v 3)) (_m 2 (_v 13))))) (_B 28 (_L (_le (_n 0) (_s (_a (_v 14) (_v 3)) (_m 2 (_v 13))))) (_L (_le (_n 0) (_a (_v 14) (_n 1)))))) (_B 30 (_L (_le (_n 0) (_s (_a (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))) (_v 3)) (_m 2 (_v 15))))) (_B 31 (_L (_le (_n 0) (_a (_s (_n 1) (_a (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))) (_v 3))) (_m 2 (_v 15))))) (_L (_le (_n 0) (_s (_a (_v 15) (_v 3)) (_m 2 (_v 16)))))))) (_B 35 (_B 33 (_L (_le (_n 0) (_a (_s (_n 1) (_a (_v 15) (_v 3))) (_m 2 (_v 16))))) (_B 34 (_L (_al (_le (_n 0) (_g (_v 6))) (_al (_le (_n 0) (_s (_g (_v 3)) (_n 1))) (_al (_le (_n 0) (_s (_s (_s (_n 1) (_v 1)) (_v 10)) (_m 6 (_v 6)))) (_al (_le (_n 0) (_s (_g (_a (_a (_a (_m 4 (_v 1)) (_m 3 (_v 5))) (_m 4 (_v 10))) (_n 1))) (_n 1))) (_al (_le (_n 0) (_s (_g (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5))) (_n 1))) (_al (_le (_n 0) (_s (_g (_a (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5)) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))))) (_n 1))) (_al (_le (_n 0) (_a (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))) (_v 3))) (_le (_n 0) (_s (_s (_m 2 (_v 15)) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6)))) (_v 3))))))))))) (_L (_al (_le (_n 0) (_g (_v 6))) (_al (_le (_n 0) (_s (_g (_v 3)) (_n 1))) (_al (_le (_n 0) (_s (_s (_s (_n 1) (_v 1)) (_v 10)) (_m 6 (_v 6)))) (_al (_le (_n 0) (_s (_g (_a (_a (_a (_m 4 (_v 1)) (_m 3 (_v 5))) (_m 4 (_v 10))) (_n 1))) (_n 1))) (_al (_le (_n 0) (_s (_g (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5))) (_n 1))) (_al (_le (_n 0) (_s (_g (_a (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5)) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))))) (_n 1))) (_al (_le (_n 0) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6)))) (_al (_le (_n 0) (_s (_a (_a (_a (_m 2 (_v 14)) (_m 2 (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))))) (_m 2 (_v 3))) (_n 3)) (_a (_m 3 (_v 1)) (_n 1)))) (_al (_le (_n 0) (_s (_a (_a (_a (_m 2 (_v 14)) (_m 2 (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))))) (_m 2 (_v 3))) (_n 3)) (_a (_a (_a (_m 4 (_v 1)) (_m 3 (_v 5))) (_m 4 (_v 10))) (_n 1)))) (_al (_le (_n 0) (_s (_a (_a (_a (_v 14) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6)))) (_v 3)) (_n 1)) (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5)))) (_al (_le (_n 0) (_s (_a (_a (_a (_v 14) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6)))) (_v 3)) (_n 1)) (_a (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5)) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6)))))) (_le (_n 0) (_a (_v 14) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))))))))))))))))))) (_B 37 (_B 36 (_L (_le (_n 0) (_s (_g (_n 1)) (_a (_s (_s (_a (_a (_a (_s (_a (_a (_m 316136 (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6)))) (_m 1470912 (_v 4))) (_m 316136 (_v 5))) (_m 1468734 (_v 6))) (_m 1562000 (_v 14))) (_m 56791 (_v 7))) (_m 224671 (_v 8))) (_m 1003588 (_v 0))) (_m 283376 (_v 11))) (_n 0))))) (_L _0)) (_B 38 (_L _0) (_L _0))))) (_B 45 (_B 42 (_B 40 (_L _0) (_B 41 (_L _0) (_L _0))) (_B 43 (_L _0) (_B 44 (_L _0) (_L _0)))) (_B 48 (_B 46 (_L _0) (_B 47 (_L _0) (_L _0))) (_B 50 (_B 49 (_L _0) (_L _0)) (_B 51 (_L _0) (_L _0))))))) (_J 20 (_E (_v 14) (-1) (_E (_v 13) (-1) (_V 6 0x42601070105021a010f010d) (_J 17 (_V 13 _h8) (_E (_v 9) 0 (_V 3 0x2280111010c) (_J 34 (_Z 17 34) (_J 34 (_V 5 0x107010502220127010d) (_J 34 (_V 5 0x4002a80c071422010e800b) (_J 34 (_V 6 0x10280c0705220f27010e080b) (_J 34 (_V 7 0x828022601250122011b0110040b) (_J 34 (_V 8 0x6028282614250c071422141b010e300b) (_J 34 (_V 14 (_x2 _h8 467 0x83f3c2095 54 0x1bca99002623b3c40060a2c5c003f2190f400c10729e00336471c600061c84a8005)) (_J 34 (_V 13 0x1ee1b9412a1a516c03a50455330e2434d6b03877038c00e193245503847038c00e88567ac03a401388bb812403396a038ef70dca0e2c44906c38a0523) (_J 34 (_V 13 0x355379412a1a516c03a50455330e2459c7003877038c00e19c0e3003a24c91540e0c567ac03a4181e880e9c8d5da038e01aa9bca122c44906c38a0523) (_J 34 (_V 14 (_x0 _h8 54 0x40bb88412a1667b1c3a5d39d1dfe99e02b74b9f67b1ce1799d5c12a18b7ca78e02df9f4bf98a077320a9f1114fb597758571304e4c043aa8705)) (_J 34 (_V 5 0x828012501220110040b) (_V 14 (_x2 _h8 407 0x83f3c209500000000003042f 54 0x1bca99002623b3c40060a2c5c003f2190f400c10729e00336471c600061c84a8005)))))))))))))))) (_J 17 (_V 11 _h9) (_J 22 (_J 18 (_Z 17 18) (_J 18 (_E (_v 3) 0 (_V 5 0x227010701050126010d) (_E (_v 6) 1 (_V 12 _ha) (_J 34 (_Z 17 34) (_J 34 (_Z 34 39) (_J 34 (_V 4 0x80280c0714220116) (_J 34 (_V 5 0x8280c07052201160f26) (_J 34 (_V 4 0x428012701220110) (_J 34 (_V 5 0x302814270c0714220116) (_J 34 (_V 12 (_x2 _ha 404 0x2566bf 73 0x379532004c17055800a8000000000eb2d4800031c31)) (_J 34 (_E (_v 15) (-1) (_J 33 (_Z 17 33) (_J 33 (_Z 33 39) (_J 33 (_V 4 0x80280c0714210116) (_J 33 (_V 5 0x8280c07052101160f26) (_J 33 (_V 4 0x428012701210110) (_J 33 (_V 5 0x302814270c0714210116) (_J 33 (_V 12 _hb) (_E (_v 12) (-2) (_V 13 _hc) (_V 13 (_x2 _ha 350 0x20fcf083a83a8abe003fb05f0000d 73 0xc951900008000000000f4cdc000031c31)))))))))) (_V 13 (_x2 _hb 450 0x7038c004a9 224 0xf))) (_J 34 (_V 12 (_x2 _ha 184 0xd28ef000039ee700003280a68ab3ac17043c766c20024000000001c0b445 71 0x16f36a000028559)) (_J 34 (_V 12 (_x0 (_x0 (_x0 _ha 404 0x1e59af) 184 0x3280a68ab3ac17043c069140024000000001c1dccf) 73 0x2f968000286b9)) (_J 34 (_V 12 (_x0 (_x0 (_x0 _ha 404 0x17a10f) 206 0xca029a2aceb05c10f01a4500090000000007) 72 0xcecf1000038eab)) (_V 12 (_x0 (_x0 (_x0 _ha 404 0x6741f) 184 0x3280a68ab3ac17043c069140024000000001c1dccf) 72 0x5f2d000038eab))))))))))))))) (_J 18 (_V 11 (_x0 _h9 71 0x17055800185815a004e160568018095deb0006000000014990bd5003e65377)) (_V 11 (_x0 _h9 92 0x128fc000c2c0ad00270b02b400c04aef5800300000000a61c84a801f))))) (_J 22 (_Z 17 22) (_E (_v 10) 0 (_V 4 0x142708140811010e) (_J 34 (_Z 17 34) (_J 34 (_V 5 0x107010502220126010d) (_J 34 (_V 4 0x127010701220611) (_J 34 (_V 4 0x427040701220326) (_J 34 (_V 12 0x607a2004a75f56400e940ddd70389f3e36e0e1c7a00fc3853d41100e10f401f83a278473f0e58452f003a40b349f0e4036d9f038a0423) (_J 34 (_V 7 0x227040701050222011601260411) (_J 34 (_V 11 (_x2 _ha 364 0x59a4f83a86d1a61 68 0x6526f40010000000000694b5c03412233000c88643d003008338f)) (_J 34 (_E (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5)) 8 (_V 12 0x3555783a801229240129c0ddd70389948d2e0e1ca401c43863d41100e10beac803a230c68f0e58452f003a482606f0e4036d9f038a0423) (_E (_v 14) 0 (_V 12 0x3555783a983f3c20e9c06eeb83893cf1390e1c7a00fc3861ea0880e107a00fc3a20e63410e582297803a451daed0e401b6cf838a0223) (_E (_v 6) 2 (_V 11 (_x0 _h9 95 0x55abdc007e5014d154c607c5c3d1c793825a302d700098c9cbd002a010030015800000005)) (_V 12 (_x2 _ha 186 0x19d07c000bc4d228aa3a8819e12b8dc7c10f192184000812ea300260e541 55 0x1d97ba0008247e1800f))))) (_J 34 (_V 12 0x56fa4504a703775c0e260635e03872fab200e18f504403842fab200e88a86f80396114bc00e904d2e803a606aaaf0e3836d9f038a0423) (_J 34 (_V 11 0x102ee21129ca401c43a50299850e25aaa7d43872df0cc0e107a00fc3a24355400e5833e3403a42e87c60e4029237438a0323) (_J 34 (_V 11 0xc0f4400e9c44ab843a501bbae0e256dc5e03871ea0880e107a00fc3a22ce3800e582297803a414da6f0e401b6cf838a0223) (_V 11 0x9d3c940e9c0ddd703892237380e1cf504403845f56400e89671c00396114bc00e91302a8039006aaaf0e3836d9f038a0423))))))))))))))))) (_E (_v 3) 0 (_V 5 0x22601050114010f010d) (_J 17 (_E (_v 12) 0 (_V 6 0x282814180c142011140f010e) (_E (_v 1) 2 (_V 13 (_x0 (_x0 (_x0 _ha 403 0xa0a9401d4eb4ebf) 282 0x1ca029a2898b854101) 54 0x7130778002990a3400332190f400058e1880037)) (_E (_v 3) 1 (_V 5 0x22a01290105010f010d) (_E (_v 13) 0 (_V 3 0x22b012a011a) (_J 19 (_Z 17 19) (_E (_v 2) 1 (_V 14 (_x2 _h8 388 0xb38e003ac766c20003400000000f 168 0x2a9240001cecd84000012233000908643d0001)) (_E (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))) 3 (_V 14 0x7008b404ad018e26e812b009aec2804ab0b43eb0e266bb0a03860135d850126f1c4dd03813836300e555477b039303f05ca61244058fb1c048f88da980e34b2444c38a0d23) (_E (_s (_a (_m 2 (_v 1)) (_m 5 (_v 10))) (_m 2 (_v 6))) 1 (_V 5 0x52d0d2e080803130527) (_E (_v 16) 2 (_V 15 0x1ad09b012b63c05803ab022e6d4012bc0a6614389018bdb461222b6a280385011736a01280b7c3303838b9b500e791e02c039b0cf8d00e559534203a7f0fde00e3429237438a0323) (_E (_v 2) 2 (_V 16 0xb2c1b804ab029977e812c006945b004af0cff990e240542a900486d28b600e7c08c9bfc04836945b00e7405960dc049b014cbbf4120103704039543181c0e4c05c651604a7a7bb220e44cdb14438a0f23) (_E (_v 3) 3 (_V 13 (_x0 _h9 70 0x53eae03b11ea0880ec3280a68aafa08b04306217500180b02b400942c0ad000112bbd600084aef5801e0b82ac0004da7b7)) (_E (_v 2) 3 (_V 13 (_x2 _h8 390 0x1ebeac001439ee70005 54 0xbefd600073b3610001c5730a00242190f400045530c003407f7e600d84aef5801f)) (_E (_v 3) 4 (_V 13 (_x0 _h9 70 0x53eae03b31ea0880ecb280a68aafa08b04306217500180b02b400942c0ad000112bbd600084aef5801e0b82ac0004da7b7)) (_V 11 (_x0 _h9 71 0x3ce08000b0000000017055800105815a004e310ba8004091de7000800000000e095deb003e0fde3))))))))))))))) (_J 22 (_J 18 (_Z 17 18) (_J 18 (_E (_v 9) 0 (_V 3 0x2280111010c) (_J 34 (_Z 17 34) (_J 34 (_Z 34 38) (_J 34 (_V 5 0x4002a8142201160c14800b) (_J 34 (_V 6 0x1028052201160c140f27080b) (_J 34 (_V 5 0x828012601220110040b) (_J 34 (_V 8 0x60280a0514221a1401120a27060d300b) (_J 34 (_E (_v 2) 0 (_V 13 (_x0 _h9 55 0xe78b801d48083f3c20951940534562d3fb82568cc6c000389c3b000706d654800a091de70008beeba000f89519400072b0404003)) (_E (_v 16) 0 (_V 10 0x82a06290305022204200302021e03010327030d) (_E (_v 1) 2 (_V 13 (_x0 _h9 55 0x9266481d58f504407520220642838680000000de54c801309c3b0007000000000a891de70008beeba000f89519400072b0404003)) (_E (_v 13) 0 (_V 6 0x12b042c0105021a0127010d) (_V 13 0x223b940eac05f347c04ac0ddd700e257cd1f0386e01c6c0e8bd41100383bef0080e72f9a3e039b452f000e5507e784392f222680e40db67c038a1023))))) (_J 34 (_E (_v 16) 0 (_J 33 (_Z 17 33) (_J 33 (_Z 33 38) (_J 33 (_V 9 0x80a43014d08440802078f0500c48509c0500291) (_J 33 (_V 9 0x1029060504210820041e161401121627020d) (_J 33 (_V 5 0x828012601210110040b) (_J 33 (_V 7 0xa0514211a1401120a273011060d) (_J 33 (_E (_v 3) 1 (_V 13 0x8cbf300ea8041f9e104a8ddd70a24588a203850beac80e892292403a10f50440e0c114bc03954584b00e40b2512038d83f3c20e2c0db67c38a0123) (_V 14 (_x2 _hc 215 0x1944a5e095406485aa0007067384931b56d582e0387dfe5ce074d0f9efad039225d4600042000000003 117 0x3d1c07))) (_E (_v 6) 2 (_E (_v 12) (-1) (_V 6 0x202a282b141801160c141427) (_V 16 0x26974003a90107e78412a004388b004abddd70a24e78b803852697400e8534ba003a00f50440e0c5f564039c8711600e5c114bc039521c4580e4141528038d83f3c20e2c0db67c38a0123)) (_V 14 0x2318b683aaa00dc00ea42d0fac3895ee7000e1a6bb0a03a22803700e85401b803a0c713740e0ce0d8c03a50194d7181250c4dfc0392012e06181240b2444c38a0d23))))))))) (_E (_v 10) 0 (_V 13 0x3226fc0ea91e46d03a8ddd70a242fab203860beac80e883d41103830382090e58114bc039502a1be0e487bb5c039023c8da0e2c0db67c38a0123) (_V 14 0x41f9e104aa731a080ea40ddd7038959c7000e18ba74f43a2398d040e7cf504403831cc6820e74086f1839c114bc00e9549b2ec394c07c5c0e4036d9f038a0423))) (_J 34 (_V 13 0x4595040ea3775c2890beac80e182fab203a20f50440e0c0d88f83960452f00e9433a48039402a1be0e48134ba03a722ca820e2c0db67c38a0123) (_J 34 (_V 12 (_x0 _h9 55 0x6f0f82077e108e09665014d155abe28943c3ab517f4f34d4480800ae47500065c15a000f819c4c0006f2fc84003)) (_J 34 (_V 12 (_x0 _h9 55 0x48ed0207519405345590423825600000000380000000623837c8000095deb00062fa08000f83fa640006bd3984003)) (_V 12 (_x0 _h9 55 0xfb942077e108e09665014d155abe28943c3ab517f4f34d4480800ae47500062fa08000f819c4c0006339104003)))))))))))))) (_J 18 (_V 11 (_x0 _h9 71 0x194053455546c98214310ba800c0000000062170558000095deb0006000000014190bd5003e65377)) (_V 11 (_x0 _h9 92 0xca029a2aaa364c10a1885d400600000000310128fc00004aef5800300000000a21c84a801f))))) (_J 22 (_Z 17 22) (_E (_v 9) 0 (_V 3 0x2280111010c) (_J 34 (_Z 17 34) (_J 34 (_Z 34 38) (_J 34 (_V 5 0x4002a814220c14010e800b) (_J 34 (_V 6 0x102805220c140f27010e080b) (_J 34 (_V 7 0x102801050222011602140110080b) (_J 34 (_V 8 0x60280a0514220a1620140a27010e300b) (_J 34 (_V 12 (_x0 _h9 55 0x2570c207519405345405acb825600000000389c3b00070324308001091de70008488f6000f8313780000660204003)) (_J 34 (_E (_v 10) 0 (_V 13 0x3226fc0ea51e46d03a8ddd70a242fab203860beac80e883d41103830a86f80e58114bc03951eed700e40188f1c38e23c8da0e2c0db67c38a0123) (_V 12 0x274f2503a903775c0e24beac803862fab200e88f504403832a1be00e58452f003a58f23680e51eed70039006aaaf0e3836d9f038a0423)) (_J 34 (_V 13 0x4595040ea3775c2890beac80e182fab203a20f50440e0c2a1be03960452f00e5433a48039404d2e80e9c180ff038e22ca820e2c0db67c38a0123) (_J 34 (_V 12 (_x0 _h9 55 0x6f0f8207519405345590423825600000000389119800641605680188f26f7000a5c15a000f83b99e0000f2fc84003)) (_J 34 (_V 12 (_x0 _h9 55 0x48ed020751940534559042382560000000038911980064160568000800c7f000a2fa08000f8000000000bd3984003)) (_V 12 (_x0 _h9 55 0xfb94207519405345590423825600000000389119800641605680188f26f7000a2fa08000f83b99e0000339104003))))))))))))))))))) 36 ⟨⟨⟨⟨⟨f3.1,⟨f3.2,f4.1⟩⟩,⟨f4.2,⟨f5,f6.1⟩⟩⟩,⟨⟨f6.2,⟨f7,f8⟩⟩,⟨⟨f9,f10⟩,⟨f11.1,f11.2⟩⟩⟩⟩,⟨⟨⟨f13,⟨f14,f19.1⟩⟩,⟨f19.2,⟨f20,f21⟩⟩⟩,⟨⟨f22,⟨f26,f27⟩⟩,⟨⟨f28,f35.1⟩,⟨f35.2,f36.1⟩⟩⟩⟩⟩,⟨⟨⟨⟨f36.2,⟨f37,f38⟩⟩,⟨f39.1,⟨f39.2,f42.1⟩⟩⟩,⟨⟨f42.2,⟨f48,f49⟩⟩,⟨⟨bad,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩,⟨⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)

private theorem uDJj {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=1) :
 0  ≤  316136*((8*a+20*ρ-8*τ))+1470912*(H)+316136*(y)-1468734*(τ)+1562000*(φ)+56791*(i)+224671*(m)-1003588*((a%2))-3936928:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have floor0:=info.floor.second lev
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ ∧ 0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f1 : 0 ≤ (a+y+ρ-2*τ)-a-y-ρ+2*τ ∧ 0 ≤ -((a+y+ρ-2*τ)-a-y-ρ+2*τ) := by omega
 have f4 : 0 ≤ (a%2) ∧ 0 ≤ 1-(a%2) := by omega
 have f5 : 0 ≤ a-(a%2) := by clear * - ha;omega
 have f6 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ -(2*t-a-H-y) := by clear * - tt0;omega
 have f9 : 0 ≤ i := by clear * - hn;omega
 have f10 : 0 ≤ m := by clear * - mn;omega
 have f11 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ -(τ-2*(τ/2)) := by clear * - dv;omega
 have f13 : 0 ≤ H := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ)-16 := by clear * - d;omega
 have f15 : 0 ≤ (ucQ 2 τ) := by unfold ucQ;split_ifs <;> omega
 have f16 : 0 ≤ (ucQ 2 τ)-τ+2 := by unfold ucQ;split_ifs <;> omega
 have f19 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f22 : 0 ≤ a-1 ∧ 0 ≤ -(a-1) := by clear * - sim;omega
 have f27 : 0 ≤ φ+1 := by clear * - floor0;omega
 have f32 : 0 ≤ (3*a+1)-(3*a+1) ∧ 0 ≤ -((3*a+1)-(3*a+1)) := by omega
 have f33 : 0 ≤ (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1) ∧ 0 ≤ -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)) := by omega
 have f34 : 0 ≤ (t+4*τ-y)-(t+4*τ-y) ∧ 0 ≤ -((t+4*τ-y)-(t+4*τ-y)) := by omega
 have f35 : 0 ≤ (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ)) ∧ 0 ≤ -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))) := by omega
 have f38 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ (a+y+ρ-2*τ) ∨ 0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1) ∨ 0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1) ∨ 0 ≤ φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y) ∨ 0 ≤ φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ)) ∨ 0 ≤ φ+(a+y+ρ-2*τ) := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).second lev
   simp only[zz,root1,fee64,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98 : 0 ≤ (ucQ 2 τ) := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f110 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ 2*(τ/2)-τ := by clear * - dv; omega
 have f111 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ a+H+y-2*t := by have xx:=s.intt;clear * - xx; omega
 have f112 : 0 ≤ τ := by exact s.ht
 have f113 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ) := by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear * - xx;omega
 have f104 : 0 ≤ 3-τ ∨ 0 ≤ τ-5 ∨ 0 ≤ (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f108 : 0 ≤ 7-τ ∨ 0 ≤ τ-9 ∨ 0 ≤ (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad : 0 ≤ -1-(316136*((8*a+20*ρ-8*τ))+1470912*(H)+316136*(y)-1468734*(τ)+1562000*(φ)+56791*(i)+224671*(m)-1003588*((a%2))-3936928) := by clear * - bad64;omega
 exact _go 120 (_B 6 (_B 3 (_B 1 (_L (a%2)) (_B 2 (_L (t)) (_L (a)))) (_B 4 (_L (H)) (_B 5 (_L (y)) (_L (i))))) (_B 9 (_B 7 (_L (m)) (_B 8 (_L (τ)) (_L (τ/2)))) (_B 10 (_L (ρ)) (_B 11 (_L (φ)) (_L ((a+y+ρ-2*τ)/2)))))) (_B 13 (_B 6 (_B 3 (_B 1 (_L (_le (_n 0) (_v 0))) (_B 2 (_L (_le (_n 0) (_s (_n 1) (_v 0)))) (_L (_le (_n 0) (_s (_s (_s (_m 2 (_v 1)) (_v 2)) (_v 3)) (_v 4)))))) (_B 4 (_L (_le (_n 0) (_g (_s (_s (_s (_m 2 (_v 1)) (_v 2)) (_v 3)) (_v 4))))) (_B 5 (_L (_le (_n 0) (_v 5))) (_L (_le (_n 0) (_v 6)))))) (_B 9 (_B 7 (_L (_le (_n 0) (_s (_v 7) (_m 2 (_v 8))))) (_B 8 (_L (_le (_n 0) (_g (_s (_v 7) (_m 2 (_v 8)))))) (_L (_le (_n 0) (_v 3))))) (_B 11 (_B 10 (_L (_le (_n 0) (_s (_s (_a (_m 8 (_v 2)) (_m 20 (_v 9))) (_m 8 (_v 7))) (_n 16)))) (_L (_le (_n 0) (_v 4)))) (_B 12 (_L (_le (_n 0) (_s (_n 1) (_v 4)))) (_L (_al (_bo (_le (_n 0) (_g (_v 7))) (_le (_n 0) (_g (_v 4)))) (_bo (_le (_n 0) (_s (_v 7) (_n 1))) (_le (_n 0) (_s (_v 4) (_n 1)))))))))) (_B 19 (_B 16 (_B 14 (_L (_le (_n 0) (_s (_v 2) (_n 1)))) (_B 15 (_L (_le (_n 0) (_g (_s (_v 2) (_n 1))))) (_L (_le (_n 0) (_a (_v 10) (_n 1)))))) (_B 17 (_L (_al (_le (_n 0) (_g (_v 7))) (_al (_le (_n 0) (_s (_g (_v 1)) (_n 1))) (_al (_le (_n 0) (_s (_s (_s (_n 1) (_v 2)) (_v 9)) (_m 6 (_v 7)))) (_al (_le (_n 0) (_s (_g (_a (_a (_a (_m 4 (_v 2)) (_m 3 (_v 4))) (_m 4 (_v 9))) (_n 1))) (_n 1))) (_al (_le (_n 0) (_s (_g (_s (_a (_v 1) (_m 4 (_v 7))) (_v 4))) (_n 1))) (_al (_le (_n 0) (_s (_g (_a (_s (_a (_v 1) (_m 4 (_v 7))) (_v 4)) (_s (_a (_a (_v 2) (_v 4)) (_v 9)) (_m 2 (_v 7))))) (_n 1))) (_al (_le (_n 0) (_s (_a (_a (_v 2) (_v 4)) (_v 9)) (_m 2 (_v 7)))) (_al (_le (_n 0) (_s (_a (_a (_a (_m 2 (_v 10)) (_m 2 (_s (_a (_a (_v 2) (_v 4)) (_v 9)) (_m 2 (_v 7))))) (_m 2 (_v 1))) (_n 3)) (_a (_m 3 (_v 2)) (_n 1)))) (_al (_le (_n 0) (_s (_a (_a (_a (_m 2 (_v 10)) (_m 2 (_s (_a (_a (_v 2) (_v 4)) (_v 9)) (_m 2 (_v 7))))) (_m 2 (_v 1))) (_n 3)) (_a (_a (_a (_m 4 (_v 2)) (_m 3 (_v 4))) (_m 4 (_v 9))) (_n 1)))) (_al (_le (_n 0) (_s (_a (_a (_a (_v 10) (_s (_a (_a (_v 2) (_v 4)) (_v 9)) (_m 2 (_v 7)))) (_v 1)) (_n 1)) (_s (_a (_v 1) (_m 4 (_v 7))) (_v 4)))) (_al (_le (_n 0) (_s (_a (_a (_a (_v 10) (_s (_a (_a (_v 2) (_v 4)) (_v 9)) (_m 2 (_v 7)))) (_v 1)) (_n 1)) (_a (_s (_a (_v 1) (_m 4 (_v 7))) (_v 4)) (_s (_a (_a (_v 2) (_v 4)) (_v 9)) (_m 2 (_v 7)))))) (_le (_n 0) (_a (_v 10) (_s (_a (_a (_v 2) (_v 4)) (_v 9)) (_m 2 (_v 7))))))))))))))))) (_B 18 (_L (_le (_n 0) (_s (_s (_a (_a (_v 2) (_v 4)) (_v 9)) (_m 2 (_v 7))) (_m 2 (_v 11))))) (_L (_le (_n 0) (_s (_m 2 (_v 11)) (_s (_a (_a (_v 2) (_v 4)) (_v 9)) (_m 2 (_v 7))))))))) (_B 22 (_B 20 (_L (_le (_n 0) (_s (_g (_n 1)) (_s (_s (_a (_a (_a (_s (_a (_a (_m 316136 (_s (_a (_m 8 (_v 2)) (_m 20 (_v 9))) (_m 8 (_v 7)))) (_m 1470912 (_v 3))) (_m 316136 (_v 4))) (_m 1468734 (_v 7))) (_m 1562000 (_v 10))) (_m 56791 (_v 5))) (_m 224671 (_v 6))) (_m 1003588 (_v 0))) (_n 3936928))))) (_B 21 (_L _0) (_L _0))) (_B 24 (_B 23 (_L _0) (_L _0)) (_B 25 (_L _0) (_L _0)))))) (_E (_v 1) 0 (_V 5 0x2140102010d010a0108) (_J 12 (_V 11 _hd) (_E (_v 8) 0 (_V 3 0x216010c0107) (_J 16 (_Z 12 16) (_J 16 (_Z 16 20) (_J 16 (_V 5 0x40029614100c0d01098006) (_J 16 (_V 6 0x101605100c0d0f1501090806) (_J 16 (_V 5 0x81601140110010b0406) (_J 16 (_V 6 0x6016141414100c0d01093006) (_J 16 (_V 11 (_x0 _hd 54 0x4ac1010702000000006486100026f2a6400440000000002f9320000128e78001e0018fe00121c84a800f)) (_J 16 (_E (_v 3) 0 (_E (_v 11) (-1) (_E (_v 9) 1 (_V 5 0x14191016080e01090806) (_V 11 0x9d3c940e640ddd703842fab200e0cf504403812fab200e41941e2038d7bb5c00e2c1aaabc3892a1be00e2036d9f03850413)) (_V 12 (_x0 _hd 54 0xc0f4400e6004ac1010702000000006486100021885d40038b8ddc00014dd6f800141fbc6001d76131e00761c84a800f))) (_E (_v 1) 1 (_V 5 0x21801170102010d0115) (_E (_v 11) (-1) (_V 12 0x4e9e4a04990150df0012603775c038401671c00120fd41100381beac800e4139c83038d01fa09ec122d07e7843899d3c940e48db67c03851013) (_V 13 (_x2 _hd 351 0x181e8801cc9671c0073002560808381 54 0x46256000018e188001e76131e00761c84a800f))))) (_J 16 (_V 12 (_x0 _hd 54 0x4595040e5bc4d22879f371f041c64861000204ba8c004456dee000212a328006c5e749001c1cefc600109861a800f)) (_J 16 (_V 11 _he) (_J 16 (_V 10 (_x0 (_xR _he 38 334 0x4fc5) 1 0x3a9cb000297056800042ba028000af4e61001cd8c43a001813f)) (_E (_v 11) (-1) (_E (_v 9) 1 (_V 5 0x14181016080e01090806) (_V 10 0x274f25039803775c0e10f504403815f56400e4016c52038d4c0aa00e2c1aaabc38959c7000e2036d9f03850413)) (_V 12 (_x2 _he 358 0xc0f4400e5c0767e2007 74 0x7cdeb840000717f000000574050001760be00067b3f1))))))))))))))))) 20 ⟨⟨⟨⟨f4.1,⟨f4.2,f6.1⟩⟩,⟨f6.2,⟨f9,f10⟩⟩⟩,⟨⟨f11.1,⟨f11.2,f13⟩⟩,⟨⟨f14,f19.1⟩,⟨f19.2,f20⟩⟩⟩⟩,⟨⟨⟨f22.1,⟨f22.2,f27⟩⟩,⟨f38,⟨f113.1,f113.2⟩⟩⟩,⟨⟨bad,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)

private theorem uDJk {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=1) :
 0  ≤  316136*((8*a+20*ρ-8*τ))+1470912*(H)+316136*(y)-1468734*(τ)+1562000*(φ)+56791*(i)+224671*(m)-1003588*((a%2))+0:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have ext0:=s.uuO
 obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl
 have floor0:=info.floor.second lev
 have ze:=info.floor.firstEven (by omega)
 unfold zz at ze
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ ∧ 0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f1 : 0 ≤ (a+y+ρ-2*τ)-a-y-ρ+2*τ ∧ 0 ≤ -((a+y+ρ-2*τ)-a-y-ρ+2*τ) := by omega
 have f2 : 0 ≤ (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ) ∧ 0 ≤ -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)) := by omega
 have f3 : 0 ≤ (a%2)-a+2*(a/2) ∧ 0 ≤ -((a%2)-a+2*(a/2)) := by omega
 have f4 : 0 ≤ (a%2) ∧ 0 ≤ 1-(a%2) := by omega
 have f5 : 0 ≤ a-(a%2) := by clear * - ha;omega
 have f6 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ -(2*t-a-H-y) := by clear * - tt0;omega
 have f7 : 0 ≤ a := by clear * - ha;omega
 have f8 : 0 ≤ τ := by clear * - ht;omega
 have f9 : 0 ≤ i := by clear * - hn;omega
 have f10 : 0 ≤ m := by clear * - mn;omega
 have f11 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ -(τ-2*(τ/2)) := by clear * - dv;omega
 have f12 : 0 ≤ (ρ)-2*(ρ/2) ∧ 0 ≤ 1-(ρ)+2*(ρ/2) := by omega
 have f13 : 0 ≤ H := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ) := by clear * - d;omega
 have f15 : 0 ≤ (ucQ 2 τ) := by unfold ucQ;split_ifs <;> omega
 have f16 : 0 ≤ (ucQ 2 τ)-τ+2 := by unfold ucQ;split_ifs <;> omega
 have f19 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - yl yh;omega
 have f20 : 0 ≤ -τ ∨ 0 ≤ -y := by clear * - yu;omega
 have f22 : 0 ≤ (8*a+20*ρ-8*τ)-a+3*y ∨ 0 ≤ (8*a+20*ρ-8*τ)-4*a+4*H := by clear * - pol;omega
 have f24 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)-1 ∨ 0 ≤ -(a%2) ∨ 0 ≤ -ρ-2 ∧ 0 ≤ 3*a-8*τ := by clear * - pos d;omega
 have f28 : 0 ≤ τ-(2) ∨ 0 ≤ (0)-τ ∨ 0 ≤ (8*a+20*ρ-8*τ)-(5) ∨ 0 ≤ (3)-(8*a+20*ρ-8*τ) ∨ 0 ≤ H-1 := by clear * - e1 mh;omega
 have f30 : 0 ≤ (8*a+20*ρ-8*τ)-1 ∨ 0 ≤ τ-1 ∨ 0 ≤ -a := by have hn70:=s.ht;clear * - d e0 hn70;omega
 have f31 : 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a-4*y ∨ 0 ≤ (8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H ∨ 0 ≤ (8*a+20*ρ-8*τ)+5*y-3*a-32*τ := by clear * - ext0;omega
 have f33 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)) := by clear * - ze;omega
 have f34 : 0 ≤ (t)-2*(t/2) ∧ 0 ≤ 1-(t)+2*(t/2) := by omega
 have f35 : 0 ≤ φ+t-2*(t/2) := by clear * - floor0;omega
 have f36 : 0 ≤ φ+1 := by clear * - floor0;omega
 have f37 : 0 ≤ ((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2) ∧ 0 ≤ 1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2) := by omega
 have f41 : 0 ≤ (3*a+1)-(3*a+1) ∧ 0 ≤ -((3*a+1)-(3*a+1)) := by omega
 have f42 : 0 ≤ (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1) ∧ 0 ≤ -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)) := by omega
 have f43 : 0 ≤ (t+4*τ-y)-(t+4*τ-y) ∧ 0 ≤ -((t+4*τ-y)-(t+4*τ-y)) := by omega
 have f44 : 0 ≤ (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ)) ∧ 0 ≤ -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))) := by omega
 have f47 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ (a+y+ρ-2*τ) ∨ 0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1) ∨ 0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1) ∨ 0 ≤ φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y) ∨ 0 ≤ φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ)) ∨ 0 ≤ φ+(a+y+ρ-2*τ) := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).second lev
   simp only[zz,root1,fee64,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98 : 0 ≤ (ucQ 2 τ) := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f110 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ 2*(τ/2)-τ := by clear * - dv; omega
 have f111 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ a+H+y-2*t := by have xx:=s.intt;clear * - xx; omega
 have f112 : 0 ≤ τ := by exact s.ht
 have f113 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ) := by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear * - xx;omega
 have f104 : 0 ≤ 3-τ ∨ 0 ≤ τ-5 ∨ 0 ≤ (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f108 : 0 ≤ 7-τ ∨ 0 ≤ τ-9 ∨ 0 ≤ (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad : 0 ≤ -1-(316136*((8*a+20*ρ-8*τ))+1470912*(H)+316136*(y)-1468734*(τ)+1562000*(φ)+56791*(i)+224671*(m)-1003588*((a%2))+0) := by clear * - bad64;omega
 obtain hh0|hh0:=lt_or_ge φ 0
 ·obtain hh1|hh1:=lt_or_ge (t/2) 0
  ·linarith only[f13,f19,f34,f6,f7,hh1]
  ·obtain f30|f30|f30:=f30
   ·obtain hh3|hh3:=lt_or_ge ((a+y+ρ-2*τ)/2) 1
    ·obtain hh4|hh4:=lt_or_ge (2*a+5*ρ-2*τ) 2
     ·obtain hh5|hh5:=lt_or_ge τ 1
      ·linarith only[f19,f30,f33,f7,hh3,hh5]
      ·obtain f20|f20:=f20
       ·linarith only[f20,hh5]
       ·obtain f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47:=f47
        ·linarith only[f47,hh5]
        ·linarith only[f13,f19,f47,f6,f7]
        ·linarith only[bad,f10,f20,f30,f35,f47,f5,f6,f9,hh0,hh1,hh5]
        ·linarith only[bad,f10,f19,f30,f35,f47,f5,f6,f9,hh0,hh1,hh5]
        ·linarith only[f20,f35,f47,hh0,hh1,hh5]
        ·linarith only[bad,f10,f20,f30,f35,f47,f5,f6,f9,hh0,hh1,hh5]
        ·obtain f22|f22:=f22
         ·obtain f31|f31|f31:=f31
          ·obtain hh10|hh10:=lt_or_ge (τ/2) 1
           ·linarith only[f11,hh10,hh5]
           ·linarith only[f11,f20,f22,f47,hh10,hh4]
          ·linarith only[bad,f10,f13,f20,f31,f36,f4,f47,f9,hh5]
          ·linarith only[bad,f10,f13,f20,f31,f36,f4,f47,f9,hh5]
         ·obtain hh9|hh9:=lt_or_ge (τ/2) 1
          ·linarith only[f11,hh5,hh9]
          ·linarith only[bad,f10,f11,f20,f22,f36,f4,f47,f9,hh4,hh9]
        ·linarith only[bad,f10,f20,f30,f35,f47,f5,f6,f9,hh0,hh1,hh5]
        ·linarith only[bad,f10,f19,f30,f4,f47,f5,f6,f9,hh0,hh5]
        ·linarith only[f20,f33,f47,hh0,hh3,hh5]
        ·linarith only[f20,f47,hh0,hh5]
        ·linarith only[f33,f47,hh0,hh3]
     ·obtain f20|f20:=f20
      ·linarith only[f19,f20,f30,f33,f7,hh3]
      ·obtain f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47:=f47
       ·linarith only[f19,f30,f33,f47,f7,hh3]
       ·linarith only[f13,f19,f47,f6,f7]
       ·linarith only[bad,f10,f13,f19,f35,f36,f4,f47,f6,f9,hh1,hh4]
       ·linarith only[bad,f10,f19,f35,f4,f47,f5,f6,f9,hh0,hh1,hh4]
       ·linarith only[bad,f10,f13,f20,f35,f36,f4,f47,f9,hh1,hh4]
       ·linarith only[bad,f10,f13,f20,f35,f36,f4,f47,f6,f9,hh1,hh4]
       ·obtain hh7|hh7:=lt_or_ge (τ/2) 1
        ·linarith only[f11,f19,f30,f33,f7,hh3,hh7]
        ·obtain f31|f31|f31:=f31
         ·obtain hh9|hh9:=lt_or_ge t 3
          ·obtain hh10|hh10:=lt_or_ge (a/2) 2
           ·linarith only[bad,f10,f11,f13,f20,f3,f36,f4,f47,f9,hh10,hh7]
           ·linarith only[bad,f10,f11,f13,f20,f3,f36,f47,f6,f9,hh10,hh7,hh9]
          ·linarith only[bad,f10,f11,f20,f31,f36,f4,f47,f6,f9,hh7,hh9]
         ·linarith only[bad,f10,f11,f13,f20,f31,f36,f4,f47,f9,hh7]
         ·linarith only[bad,f10,f11,f13,f20,f31,f36,f4,f47,f9,hh7]
       ·linarith only[bad,f10,f13,f20,f35,f4,f47,f6,f9,hh0,hh1,hh4]
       ·linarith only[bad,f10,f13,f19,f35,f36,f4,f47,f6,f9,hh1,hh4]
       ·linarith only[bad,f10,f20,f33,f35,f4,f47,f6,f9,hh0,hh1,hh3,hh4]
       ·linarith only[bad,f10,f20,f33,f35,f4,f47,f6,f9,hh0,hh1,hh3,hh4]
       ·linarith only[f33,f47,hh0,hh3]
    ·obtain hh4|hh4:=lt_or_ge (2*a+5*ρ-2*τ) 2
     ·obtain hh5|hh5:=lt_or_ge t 2
      ·linarith only[bad,f10,f13,f19,f33,f36,f4,f6,f8,f9,hh3,hh5]
      ·obtain hh6|hh6:=lt_or_ge (t/2) 1
       ·linarith only[f34,hh5,hh6]
       ·obtain f31|f31|f31:=f31
        ·linarith only[bad,f10,f30,f31,f33,f35,f36,f4,f6,f7,f9,hh3,hh6]
        ·obtain hh8|hh8:=lt_or_ge (2*a+5*ρ-2*τ) 1
         ·linarith only[f30,hh8]
         ·obtain hh9|hh9:=lt_or_ge ρ (-1)
          ·obtain hh10|hh10:=lt_or_ge a 6
           ·linarith only[f30,f8,hh10,hh9]
           ·obtain hh11|hh11:=lt_or_ge (a+y+ρ-2*τ) 5
            ·linarith only[f13,f31,f8,hh10,hh11,hh4]
            ·obtain hh12|hh12:=lt_or_ge ((a+y+ρ-2*τ)/2) 3
             ·linarith only[f13,f31,f33,f8,hh10,hh12,hh4]
             ·linarith only[f13,f19,f31,f33,f8,hh12,hh4]
          ·linarith only[bad,f10,f19,f31,f35,f4,f6,f9,hh0,hh4,hh6,hh9]
        ·linarith only[bad,f10,f13,f19,f31,f35,f4,f6,f8,f9,hh0,hh6]
     ·obtain hh5|hh5:=lt_or_ge ρ 0
      ·obtain hh6|hh6:=lt_or_ge a 4
       ·linarith only[f8,hh4,hh5,hh6]
       ·obtain hh7|hh7:=lt_or_ge (a/2) 2
        ·linarith only[f3,f4,hh6,hh7]
        ·obtain hh8|hh8:=lt_or_ge t 3
         ·linarith only[bad,f10,f13,f19,f3,f36,f6,f9,hh4,hh5,hh7,hh8]
         ·obtain hh9|hh9:=lt_or_ge (a/2) 3
          ·obtain f20|f20:=f20
           ·linarith only[bad,f10,f13,f20,f3,f36,f4,f6,f9,hh4,hh8,hh9]
           ·linarith only[bad,f10,f20,f3,f33,f36,f4,f6,f9,hh3,hh4,hh8,hh9]
          ·obtain hh10|hh10:=lt_or_ge t 4
           ·obtain f31|f31|f31:=f31
            ·linarith only[bad,f10,f19,f3,f31,f36,f6,f9,hh10,hh5,hh6,hh9]
            ·linarith only[bad,f10,f13,f19,f3,f31,f36,f6,f9,hh10,hh4,hh9]
            ·linarith only[bad,f10,f13,f19,f3,f31,f36,f6,f9,hh10,hh4,hh9]
           ·obtain hh11|hh11:=lt_or_ge (a/2) 4
            ·obtain f20|f20:=f20
             ·linarith only[bad,f10,f13,f20,f3,f36,f4,f6,f9,hh10,hh11,hh4]
             ·obtain f31|f31|f31:=f31
              ·linarith only[bad,f10,f19,f3,f30,f31,f36,f4,f9,hh5,hh9]
              ·linarith only[bad,f10,f20,f3,f31,f36,f4,f6,f9,hh10,hh11,hh4]
              ·linarith only[bad,f10,f20,f3,f31,f36,f4,f6,f9,hh10,hh11,hh4]
            ·obtain f22|f22:=f22
             ·obtain f20|f20:=f20
              ·linarith only[bad,f10,f13,f20,f22,f3,f36,f4,f9,hh11,hh4]
              ·obtain f31|f31|f31:=f31
               ·linarith only[bad,f10,f19,f3,f30,f31,f36,f4,f9,hh11,hh5]
               ·linarith only[bad,f10,f13,f20,f22,f3,f31,f36,f4,f9,hh11]
               ·linarith only[bad,f10,f13,f20,f22,f3,f31,f36,f4,f9,hh11]
             ·linarith only[bad,f10,f19,f22,f3,f30,f36,f4,f9,hh11,hh5]
      ·linarith only[bad,f10,f13,f19,f33,f36,f4,f8,f9,hh3,hh5]
   ·obtain f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47:=f47
    ·linarith only[f30,f47]
    ·linarith only[f13,f19,f47,f6,f7]
    ·linarith only[f14,f30,f47,f7]
    ·linarith only[f14,f19,f30,f47,f7]
    ·linarith only[f13,f19,f30,f47,f6,f7]
    ·linarith only[f14,f30,f35,f47,f7,hh0,hh1]
    ·obtain f20|f20:=f20
     ·linarith only[f20,f30]
     ·obtain hh5|hh5:=lt_or_ge (τ/2) 1
      ·linarith only[f11,f30,hh5]
      ·obtain hh6|hh6:=lt_or_ge (t/2) 1
       ·linarith only[bad,f10,f11,f13,f20,f34,f36,f4,f47,f6,f9,hh5,hh6]
       ·obtain f22|f22:=f22
        ·obtain f31|f31|f31:=f31
         ·linarith only[bad,f10,f11,f20,f31,f35,f36,f4,f47,f6,f9,hh5,hh6]
         ·linarith only[bad,f10,f11,f13,f20,f31,f36,f4,f47,f9,hh5]
         ·linarith only[bad,f10,f11,f13,f20,f31,f36,f4,f47,f9,hh5]
        ·linarith only[bad,f10,f11,f20,f22,f35,f36,f4,f47,f6,f9,hh5,hh6]
    ·obtain f20|f20:=f20
     ·linarith only[f20,f30]
     ·linarith only[bad,f10,f14,f20,f30,f4,f47,f6,f7,f9,hh0]
    ·linarith only[bad,f10,f14,f19,f30,f4,f47,f6,f7,f9,hh0]
    ·obtain f20|f20:=f20
     ·linarith only[f20,f30]
     ·obtain f31|f31|f31:=f31
      ·linarith only[bad,f10,f13,f20,f30,f31,f4,f47,f9,hh0]
      ·linarith only[bad,f10,f13,f20,f30,f31,f36,f4,f47,f9]
      ·linarith only[bad,f10,f13,f20,f30,f31,f36,f4,f47,f9]
    ·linarith only[f19,f30,f47,hh0]
    ·obtain f20|f20:=f20
     ·linarith only[f20,f30]
     ·obtain f31|f31|f31:=f31
      ·linarith only[bad,f10,f13,f20,f30,f31,f4,f47,f9,hh0]
      ·linarith only[bad,f10,f13,f20,f30,f31,f36,f4,f47,f9]
      ·linarith only[bad,f10,f13,f20,f30,f31,f36,f4,f47,f9]
   ·obtain f20|f20:=f20
    ·linarith only[bad,f10,f14,f19,f20,f30,f35,f5,f6,f9,hh0,hh1]
    ·obtain f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47:=f47
     ·linarith only[bad,f10,f14,f20,f30,f35,f47,f5,f6,f9,hh0,hh1]
     ·linarith only[f13,f19,f47,f6,f7]
     ·linarith only[bad,f10,f14,f20,f30,f35,f47,f5,f6,f9,hh0,hh1]
     ·linarith only[bad,f10,f14,f19,f30,f35,f47,f5,f6,f9,hh0,hh1]
     ·linarith only[bad,f10,f14,f20,f30,f35,f47,f5,f6,f9,hh0,hh1]
     ·linarith only[bad,f10,f14,f20,f30,f35,f47,f5,f6,f9,hh0,hh1]
     ·linarith only[bad,f10,f14,f20,f30,f35,f47,f5,f6,f9,hh0,hh1]
     ·linarith only[bad,f10,f14,f20,f30,f35,f47,f5,f6,f9,hh0,hh1]
     ·linarith only[bad,f10,f14,f20,f30,f35,f47,f5,f6,f9,hh0,hh1]
     ·linarith only[bad,f10,f14,f20,f30,f35,f47,f5,f6,f9,hh0,hh1]
     ·linarith only[bad,f10,f14,f20,f30,f35,f47,f5,f6,f9,hh0,hh1]
     ·linarith only[bad,f10,f14,f20,f30,f35,f47,f5,f6,f9,hh0,hh1]
 ·obtain f22|f22:=f22
  ·obtain f30|f30|f30:=f30
   ·obtain hh3|hh3:=lt_or_ge a 1
    ·obtain hh4|hh4:=lt_or_ge (a+y+ρ-2*τ) 0
     ·obtain hh5|hh5:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
      ·obtain f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47:=f47
       ·linarith only[bad,f10,f13,f19,f30,f47,f5,f9,hh0,hh3]
       ·linarith only[f13,f19,f47,f6,f7]
       ·linarith only[f19,f30,f33,f47,f7,hh5]
       ·linarith only[f19,f30,f33,f47,f7,hh5]
       ·linarith only[f13,f19,f30,f33,f47,f6,f7,hh5]
       ·linarith only[f13,f19,f30,f33,f47,f6,f7,hh5]
       ·linarith only[f47,hh4]
       ·obtain f20|f20:=f20
        ·linarith only[bad,f10,f13,f19,f20,f30,f5,f9,hh0,hh3]
        ·clear * - bad ha ht mn hn tt0 mh yl yh yu dv d mi hh0 hh3 hh4 hh5 f20 f30 f47 ze; omega
       ·linarith only[bad,f10,f13,f19,f30,f33,f47,f5,f6,f7,f9,hh5]
       ·linarith only[bad,f10,f13,f19,f30,f33,f47,f5,f7,f9,hh5]
       ·linarith only[bad,f10,f13,f19,f30,f33,f47,f5,f7,f9,hh5]
       ·linarith only[bad,f10,f13,f19,f30,f33,f47,f5,f9,hh3,hh5]
      ·linarith only[f33,hh4,hh5]
     ·obtain f20|f20:=f20
      ·linarith only[bad,f10,f13,f19,f20,f30,f5,f9,hh0,hh3]
      ·linarith only[bad,f10,f13,f20,f30,f5,f9,hh0,hh3,hh4]
    ·obtain hh4|hh4:=lt_or_ge t 1
     ·linarith only[f13,f19,f6,hh3,hh4]
     ·obtain hh5|hh5:=lt_or_ge ρ 0
      ·obtain hh6|hh6:=lt_or_ge (ρ/2) 0
       ·obtain hh7|hh7:=lt_or_ge (a%2) 1
        ·obtain f20|f20:=f20
         ·linarith only[bad,f10,f13,f19,f20,f30,f9,hh0,hh7]
         ·obtain f31|f31|f31:=f31
          ·linarith only[bad,f10,f13,f19,f22,f31,f9,hh0,hh5,hh7]
          ·linarith only[bad,f10,f13,f20,f22,f31,f9,hh0,hh5,hh7]
          ·linarith only[bad,f10,f13,f20,f22,f31,f9,hh0,hh5,hh7]
        ·obtain hh8|hh8:=lt_or_ge y 1
         ·obtain hh9|hh9:=lt_or_ge t 2
          ·linarith only[f13,f19,f30,f6,f8,hh5,hh9]
          ·obtain f31|f31|f31:=f31
           ·linarith only[bad,f10,f19,f30,f31,f4,f9,hh0,hh3,hh5]
           ·linarith only[bad,f10,f13,f22,f31,f4,f6,f9,hh0,hh8,hh9]
           ·linarith only[bad,f10,f13,f22,f31,f4,f6,f9,hh0,hh8,hh9]
         ·obtain hh9|hh9:=lt_or_ge (t/2) 1
          ·linarith only[f13,f30,f34,f6,f8,hh5,hh8,hh9]
          ·obtain hh10|hh10:=lt_or_ge ((a+y+ρ-2*τ)/2) 2
           ·obtain f20|f20:=f20
            ·linarith only[f20,f30,f33,hh10,hh5,hh8]
            ·linarith only[f20,hh8]
           ·obtain hh11|hh11:=lt_or_ge (2*a+5*ρ-2*τ) 1
            ·linarith only[f19,f22,f33,f8,hh10,hh11]
            ·obtain f20|f20:=f20
             ·linarith only[bad,f10,f13,f20,f4,f9,hh0,hh11,hh8]
             ·linarith only[f20,hh8]
       ·linarith only[f12,hh5,hh6]
      ·obtain f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47:=f47
       ·linarith only[bad,f10,f13,f19,f4,f47,f9,hh0,hh3,hh5]
       ·linarith only[f47,hh4]
       ·linarith only[bad,f10,f13,f4,f47,f6,f9,hh0,hh3,hh4,hh5]
       ·linarith only[f19,f47,hh3,hh5]
       ·linarith only[bad,f10,f13,f19,f4,f47,f6,f9,hh0,hh3,hh5]
       ·linarith only[bad,f10,f13,f4,f47,f6,f9,hh0,hh3,hh4,hh5]
       ·obtain f20|f20:=f20
        ·linarith only[bad,f10,f13,f19,f20,f4,f9,hh0,hh3,hh5]
        ·linarith only[bad,f10,f13,f20,f4,f47,f6,f9,hh0,hh4,hh5]
       ·obtain f20|f20:=f20
        ·linarith only[bad,f10,f13,f19,f20,f4,f9,hh0,hh3,hh5]
        ·obtain hh8|hh8:=lt_or_ge (2*a+5*ρ-2*τ) 1
         ·linarith only[f30,hh8]
         ·linarith only[bad,f10,f20,f4,f47,f6,f9,hh3,hh4,hh5,hh8]
       ·linarith only[bad,f10,f13,f30,f4,f47,f6,f9,hh3,hh4,hh5]
       ·obtain f20|f20:=f20
        ·linarith only[bad,f10,f13,f19,f20,f4,f9,hh0,hh3,hh5]
        ·linarith only[bad,f10,f20,f4,f47,f6,f9,hh0,hh3,hh4,hh5]
       ·obtain f20|f20:=f20
        ·linarith only[bad,f10,f13,f19,f20,f4,f9,hh0,hh3,hh5]
        ·linarith only[bad,f10,f20,f4,f47,f6,f9,hh0,hh3,hh4,hh5]
       ·obtain f20|f20:=f20
        ·linarith only[bad,f10,f13,f19,f20,f4,f9,hh0,hh3,hh5]
        ·obtain f31|f31|f31:=f31
         ·linarith only[bad,f10,f13,f20,f31,f4,f47,f6,f9,hh4,hh5]
         ·linarith only[bad,f10,f13,f20,f31,f4,f47,f6,f9,hh4,hh5]
         ·linarith only[bad,f10,f13,f20,f31,f4,f47,f6,f9,hh4,hh5]
   ·obtain f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47:=f47
    ·linarith only[f30,f47]
    ·linarith only[f13,f19,f47,f6,f7]
    ·linarith only[f14,f30,f47,f7]
    ·linarith only[f14,f19,f30,f47,f7]
    ·linarith only[f13,f19,f30,f47,f6,f7]
    ·linarith only[f13,f14,f19,f30,f47,f6,f7]
    ·obtain f20|f20:=f20
     ·linarith only[f20,f30]
     ·obtain f31|f31|f31:=f31
      ·linarith only[bad,f10,f13,f20,f30,f31,f4,f47,f9,hh0]
      ·linarith only[bad,f10,f13,f20,f30,f31,f4,f47,f9,hh0]
      ·linarith only[bad,f10,f13,f20,f30,f31,f4,f47,f9,hh0]
    ·obtain hh4|hh4:=lt_or_ge (τ/2) 1
     ·linarith only[f11,f30,hh4]
     ·obtain f20|f20:=f20
      ·linarith only[f20,f30]
      ·linarith only[bad,f10,f11,f13,f14,f20,f4,f47,f5,f6,f9,hh4]
    ·obtain f20|f20:=f20
     ·linarith only[f20,f30]
     ·linarith only[bad,f10,f13,f20,f22,f30,f4,f47,f5,f6,f9]
    ·obtain f20|f20:=f20
     ·linarith only[f20,f30]
     ·obtain f31|f31|f31:=f31
      ·linarith only[bad,f10,f13,f20,f22,f30,f31,f4,f47,f9]
      ·linarith only[bad,f10,f13,f20,f30,f31,f4,f47,f9,hh0]
      ·linarith only[bad,f10,f13,f20,f30,f31,f4,f47,f9,hh0]
    ·linarith only[bad,f10,f13,f14,f19,f30,f4,f47,f9]
    ·obtain f20|f20:=f20
     ·linarith only[f20,f30]
     ·obtain f31|f31|f31:=f31
      ·linarith only[bad,f10,f13,f20,f30,f31,f4,f47,f5,f9]
      ·linarith only[bad,f10,f13,f20,f30,f31,f4,f5,f9,hh0]
      ·linarith only[bad,f10,f13,f20,f30,f31,f4,f5,f9,hh0]
   ·obtain hh3|hh3:=lt_or_ge (t+4*τ-y) 1
    ·linarith only[bad,f10,f13,f14,f19,f30,f5,f6,f9,hh0,hh3]
    ·obtain hh4|hh4:=lt_or_ge (a+y+ρ-2*τ) 0
     ·obtain hh5|hh5:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
      ·obtain f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47:=f47
       ·linarith only[bad,f10,f13,f14,f19,f30,f47,f5,f9,hh0]
       ·linarith only[f13,f19,f47,f6,f7]
       ·linarith only[f14,f19,f33,f47,f7,hh5]
       ·linarith only[f14,f19,f33,f47,f7,hh5]
       ·linarith only[f47,hh3]
       ·linarith only[f13,f14,f19,f33,f47,f6,f7,hh5]
       ·linarith only[f47,hh4]
       ·obtain hh7|hh7:=lt_or_ge ρ 1
        ·linarith only[bad,f10,f13,f14,f19,f30,f5,f9,hh0,hh7]
        ·obtain f20|f20:=f20
         ·linarith only[bad,f10,f13,f19,f20,f4,f7,f9,hh0,hh7]
         ·linarith only[bad,f10,f13,f14,f20,f47,f5,f6,f7,f9,hh7]
       ·linarith only[bad,f10,f13,f14,f19,f33,f47,f5,f6,f7,f9,hh5]
       ·linarith only[bad,f10,f13,f14,f19,f33,f47,f5,f7,f9,hh5]
       ·linarith only[bad,f10,f13,f14,f19,f33,f47,f5,f7,f9,hh5]
       ·linarith only[bad,f10,f13,f14,f19,f30,f33,f47,f5,f9,hh5]
      ·linarith only[f33,hh4,hh5]
     ·obtain f20|f20:=f20
      ·linarith only[bad,f10,f13,f14,f19,f20,f30,f5,f9,hh0]
      ·linarith only[bad,f10,f13,f20,f30,f5,f6,f9,hh0,hh3,hh4]
  ·obtain hh2|hh2:=lt_or_ge (t+4*τ-y) 1
   ·linarith only[bad,f10,f13,f14,f19,f22,f5,f6,f9,hh0,hh2]
   ·obtain hh3|hh3:=lt_or_ge (a+y+ρ-2*τ) 0
    ·obtain hh4|hh4:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
     ·obtain f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47:=f47
      ·linarith only[bad,f10,f13,f14,f19,f33,f47,f5,f9,hh0,hh4]
      ·linarith only[f13,f19,f47,f6,f7]
      ·linarith only[f14,f19,f33,f47,f7,hh4]
      ·linarith only[f14,f19,f33,f47,f7,hh4]
      ·linarith only[f47,hh2]
      ·linarith only[f13,f14,f19,f33,f47,f6,f7,hh4]
      ·linarith only[f47,hh3]
      ·obtain hh6|hh6:=lt_or_ge ρ 1
       ·linarith only[bad,f10,f14,f19,f22,f33,f4,f47,f6,f9,hh4,hh6]
       ·obtain f20|f20:=f20
        ·linarith only[bad,f10,f13,f19,f20,f4,f7,f9,hh0,hh6]
        ·linarith only[bad,f10,f13,f14,f20,f47,f5,f6,f7,f9,hh6]
      ·linarith only[bad,f10,f13,f14,f19,f33,f47,f5,f6,f7,f9,hh4]
      ·linarith only[bad,f10,f13,f14,f19,f33,f47,f5,f7,f9,hh4]
      ·linarith only[bad,f10,f13,f14,f19,f33,f47,f5,f7,f9,hh4]
      ·linarith only[bad,f10,f13,f19,f22,f33,f4,f47,f5,f9,hh4]
     ·linarith only[f33,hh3,hh4]
    ·obtain f20|f20:=f20
     ·linarith only[bad,f10,f13,f14,f19,f20,f22,f5,f9,hh0]
     ·obtain f30|f30|f30:=f30
      ·obtain hh6|hh6:=lt_or_ge a 1
       ·linarith only[bad,f10,f13,f20,f5,f6,f9,hh0,hh2,hh3,hh6]
       ·obtain f28|f28|f28|f28|f28:=f28
        ·linarith only[bad,f10,f13,f20,f22,f28,f4,f9,hh0,hh3]
        ·linarith only[bad,f10,f13,f19,f22,f28,f4,f9,hh0,hh6]
        ·obtain hh8|hh8:=lt_or_ge t 1
         ·linarith only[f13,f19,f6,hh6,hh8]
         ·linarith only[bad,f10,f20,f22,f28,f4,f6,f9,hh0,hh3,hh8]
        ·obtain hh8|hh8:=lt_or_ge (t+4*τ-y) 2
         ·linarith only[bad,f10,f19,f22,f28,f4,f6,f9,hh0,hh6,hh8]
         ·obtain hh9|hh9:=lt_or_ge t 1
          ·linarith only[f13,f19,f6,hh6,hh9]
          ·obtain hh10|hh10:=lt_or_ge τ 1
           ·linarith only[bad,f10,f20,f22,f30,f4,f6,f9,hh0,hh10,hh9]
           ·linarith only[bad,f10,f20,f22,f28,f4,f9,hh0,hh10,hh3]
        ·linarith only[bad,f10,f20,f22,f28,f30,f4,f9,hh0,hh3]
      ·linarith only[bad,f10,f13,f20,f22,f30,f4,f9,hh0,hh3]
      ·linarith only[bad,f10,f13,f20,f30,f5,f6,f9,hh0,hh2,hh3]

theorem uBYi {j:ℕ} (lev:j=1) :
 uAC6 ⟨316136,1470912,0,316136,-1468734,0,1562000⟩ ulU 2 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have cap:=s.kind
 interval_cases k
 ·have v:=uDJg s div info lev
  norm_num [ulU,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=uDJh s div info lev
  norm_num [ulU,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=uDJi s div info lev
  by_cases ap : (1:ℤ) ≤ a <;> norm_num [ulU,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢ <;> linarith only[v]
 ·have v:=uDJj s div info lev
  norm_num [ulU,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=uDJk s div info lev
  norm_num [ulU,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
end ProximityPrize.SubmissionBinaryLower.ufn.J60

namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
-- BPROWS77 {
def bpRfour2 : Rate:=⟨5302395,1968391,7480163,100359,107903,728414,426875⟩
theorem bpLfour2k0 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 xC y ρ τ φ:ℤ) (hh:bpHfour0 H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 xC y ρ τ φ) :
 0 ≤ 1595952*H+2404048*a+107903*i+426875*m-100359*x1+1994936*xC+1264*y+6010120*ρ-3999994*τ+5302395:=by
 obtain ⟨_,_,_,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,f14,f15,f16,f17,⟨f18,f18_1⟩,f19,f20,_,⟨f24,f24_1⟩,⟨f25,f25_1⟩,⟨f26,f26_1⟩,⟨f27,f27_1⟩,_,_,_,_,_,_,_,_,⟨g2,_⟩,_,⟨g4,g4_1⟩,_,_,_,_,_,⟨_,g10_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0 ≤ -1595952*H-2404048*a-107903*i-426875*m+100359*x1-1994936*xC-1264*y-6010120*ρ+3999994*τ-5302396 := by clear * - bad0;omega
 obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
 ·linarith only[bad,f10,f13,f14,f15,f18,f19,f4_1,f9]
 ·obtain f20|f20|f20|f20:=f20
  ·linarith only[f19,f20]
  ·obtain h1|h1:=lt_or_ge x3 1
   ·obtain h2|h2:=lt_or_ge x7 (-1)
    ·linarith only[f12_1,f14,f19_1,f20,f27_1,f6,h1,h2]
    ·obtain h3|h3:=lt_or_ge a 2
     ·obtain h4|h4:=lt_or_ge t 1
      ·obtain h5|h5:=lt_or_ge ρ 1
       ·obtain h6|h6:=lt_or_ge x7 0
        ·linarith only[f14,f19_1,f20,f27_1,f6,h5,h6]
        ·linarith only[f13,f19,f27,f6,h4,h5,h6]
       ·obtain h7|h7:=lt_or_ge x2 2
        ·linarith only[bad,f10,f11_1,f13,f15,f19_1,f5,f7,f9,h5,h7]
        ·linarith only[f11,f12_1,f13,f27,f6,h1,h2,h4,h7]
      ·obtain h8|h8:=lt_or_ge x5 (-2)
       ·obtain h9|h9:=lt_or_ge xC 1
        ·linarith only[bad,f10,f14,f16,f19_1,f25_1,f27,f5,f6_1,f9,h2,h8,h9]
        ·obtain h10|h10:=lt_or_ge τ 5
         ·linarith only[bad,f10,f14,f19_1,f25_1,f27,f5,f6_1,f9,h10,h2,h8,h9]
         ·linarith only[bad,f10,f14,f18_1,f27,f6_1,f9,g10_1,g2,h10,h2,h3,h9]
       ·obtain h11|h11:=lt_or_ge x6 1
        ·linarith only[f26_1,h11,h4]
        ·obtain h12|h12:=lt_or_ge x7 0
         ·linarith only[f25,f26,f27_1,h11,h12,h8]
         ·linarith only[bad,f10,f14,f15,f18_1,f26,f27,f5,f6_1,f9,h11,h12,h3]
     ·obtain h13|h13:=lt_or_ge x6 1
      ·linarith only[f13,f19_1,f26_1,f6,h13,h3]
      ·obtain h14|h14:=lt_or_ge x9 1
       ·linarith only[g10_1,h14,h3]
       ·obtain h15|h15:=lt_or_ge x3 0
        ·linarith only[bad,f10,f12_1,f14,f15,f19_1,f20,f4_1,f9,g2,h14,h15]
        ·obtain h16|h16:=lt_or_ge x5 (-2)
         ·obtain h17|h17:=lt_or_ge ρ 1
          ·linarith only[bad,f10,f14,f16,f19_1,f20,f25_1,f4_1,f9,h16,h17]
          ·obtain h18|h18:=lt_or_ge x4 2
           ·linarith only[f19_1,f24_1,f25_1,h16,h17,h18,h3]
           ·linarith only[bad,f10,f16,f18_1,f20,f24,f27,f4_1,f6_1,f9,g4_1,h1,h18,h2]
         ·obtain h19|h19:=lt_or_ge x7 0
          ·linarith only[f25,f26,f27_1,h13,h16,h19]
          ·obtain h20|h20:=lt_or_ge a 5
           ·obtain h21|h21:=lt_or_ge x9 2
            ·linarith only[bad,f10,f15,f18_1,f26,f27,f6_1,f9,g10_1,g2,g4,h13,h15,h19,h21]
            ·obtain h22|h22:=lt_or_ge τ 4
             ·linarith only[bad,f10,f15,f18_1,f26,f4,f6_1,f9,g2,g4,h13,h15,h21,h22]
             ·linarith only[bad,f10,f16,f18_1,f27,f6_1,f9,g2,g4,h15,h19,h20,h21,h22]
           ·obtain h23|h23:=lt_or_ge t 3
            ·linarith only[f13,f19_1,f6,h20,h23]
            ·linarith only[bad,f10,f16,f18_1,f20,f27,f4_1,f6_1,f9,g4,h15,h19,h23]
   ·obtain h24|h24:=lt_or_ge x7 (-2)
    ·obtain f17|f17|f17:=f17
     ·linarith only[f13,f14,f17,f19_1,f27_1,f6,f7,h24]
     ·obtain h25|h25:=lt_or_ge x2 5
      ·linarith only[f11_1,f17,h25]
      ·obtain h26|h26:=lt_or_ge x4 3
       ·linarith only[f11,f24_1,h25,h26]
       ·obtain h27|h27:=lt_or_ge x3 2
        ·linarith only[bad,f10,f14,f16,f19_1,f20,f24,f4_1,f9,g4_1,h26,h27]
        ·obtain h28|h28:=lt_or_ge x5 (-9)
         ·obtain h29|h29:=lt_or_ge ρ 5
          ·linarith only[bad,f10,f14,f16,f19_1,f20,f25_1,f4_1,f9,h28,h29]
          ·obtain h30|h30:=lt_or_ge x3 3
           ·obtain h31|h31:=lt_or_ge x4 4
            ·linarith only[f19_1,f24_1,f25_1,f7,h28,h29,h31]
            ·linarith only[bad,f10,f14,f16,f19_1,f20,f24,f4_1,f9,g4_1,h30,h31]
           ·obtain h32|h32:=lt_or_ge x7 (-6)
            ·obtain h33|h33:=lt_or_ge ρ 7
             ·linarith only[f14,f19_1,f20,f27_1,f6,h32,h33]
             ·obtain h34|h34:=lt_or_ge x3 4
              ·obtain h35|h35:=lt_or_ge x2 10
               ·linarith only[bad,f10,f11_1,f13,f16,f19_1,f5,f7,f9,h33,h35]
               ·linarith only[bad,f10,f11,f14,f16,f19_1,f20,f4_1,f9,g4_1,h34,h35]
              ·linarith only[bad,f10,f12,f13,f14,f16,f19_1,f5,f7,f9,h34]
            ·linarith only[bad,f10,f12,f13,f16,f18_1,f27,f5,f6_1,f7,f9,h30,h32]
         ·obtain h36|h36:=lt_or_ge t 1
          ·linarith only[bad,f10,f13,f16,f18_1,f24,f25,f5,f6,f9,h26,h28,h36]
          ·obtain h37|h37:=lt_or_ge x6 1
           ·linarith only[f26_1,h36,h37]
           ·linarith only[bad,f10,f12,f16,f18_1,f20,f25,f26,f4_1,f6_1,f9,h27,h28,h37]
     ·linarith only[bad,f10,f13,f14,f17,f19_1,f27_1,f5,f6,f7,f9,h24]
    ·obtain h38|h38:=lt_or_ge xC 2
     ·obtain h39|h39:=lt_or_ge x2 3
      ·obtain h40|h40:=lt_or_ge x5 (-2)
       ·linarith only[f11_1,f12,f19_1,f25_1,f7,h1,h39,h40]
       ·linarith only[bad,f10,f12,f13,f15,f18_1,f25,f4,f5,f9,h1,h40]
      ·linarith only[f11,f16,h38,h39]
     ·obtain h41|h41:=lt_or_ge x4 2
      ·linarith only[bad,f10,f12,f13,f19_1,f24_1,f5,f7,f9,h1,h38,h41]
      ·obtain f17|f17|f17:=f17
       ·linarith only[f17,f24,h41]
       ·linarith only[bad,f10,f13,f16,f17,f18_1,f20,f27,f4_1,f6_1,f9,h24]
       ·linarith only[bad,f10,f12,f13,f17,f18_1,f24,f27,f4_1,f6_1,f9,h1,h24,h41]
  ·linarith only[bad,f10,f13,f15,f19,f19_1,f20,f5,f7,f9]
  ·linarith only[bad,f10,f13,f15,f19,f19_1,f20,f5,f7,f9]
theorem bpSfour2k0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (lev:3 ≤ l∧l ≤ 4) :
 0  ≤  300506*((8*a+20*ρ-8*τ))+1595952*(H)+1264*(y)-1595946*(τ)+1994936*(ucQ76 4 τ)+107903*(i)+426875*(m)-100359*((a%2))+5302395:=by
 have hL:=bpLfour2k0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFfour0 s dv lev)
 linarith only[hL]
theorem bpLfour2k1 (H a i m t x0 x1 x10 x11 x2 x3 x4 x5 x6 x7 x8 x9 xC y ρ τ φ:ℤ) (hh:bpHfour1 H a i m t x0 x1 x10 x11 x2 x3 x4 x5 x6 x7 x8 x9 xC y ρ τ φ) :
 0 ≤ 1595952*H+2404048*a+107903*i+426875*m-100359*x1+1994936*xC+1264*y+6010120*ρ-3999994*τ+1968391:=by
 obtain ⟨_,_,_,_,⟨f3,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,f14,f15,f16,f17,⟨f18,f18_1⟩,f19,f20,f21,f24,f25,⟨f30,f30_1⟩,⟨f31,f31_1⟩,⟨f32,f32_1⟩,⟨f33,f33_1⟩,⟨f34,f34_1⟩,f35,f36,_,_,_,_,_,⟨gdv,_⟩,⟨gC,gC_1⟩,_,_,⟨g3,g3_1⟩,_,⟨g5,g5_1⟩,⟨g6,_⟩,_,_,_,_,⟨g11,g11_1⟩,_⟩:=hh
 by_contra! bad0
 have bad : 0 ≤ -1595952*H-2404048*a-107903*i-426875*m+100359*x1-1994936*xC-1264*y-6010120*ρ+3999994*τ-1968392 := by clear * - bad0;omega
 obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
 ·obtain f25|⟨f25,f25_1⟩:=f25
  ·obtain h1|h1:=lt_or_ge x4 0
   ·obtain f21|f21:=f21
    ·linarith only[f19,f21]
    ·obtain h2|h2:=lt_or_ge x9 1
     ·linarith only[f12_1,f13,f18,f19,f25,f34,f6,h1,h2]
     ·obtain h3|h3:=lt_or_ge x2 2
      ·obtain h4|h4:=lt_or_ge x7 1
       ·linarith only[f12_1,f13,f32_1,f34_1,f6,f8,h1,h2,h4]
       ·linarith only[bad,f10,f15,f19,f19_1,f25,f3,f32,f4_1,f6_1,f9,h3,h4]
      ·obtain h5|h5:=lt_or_ge t 2
       ·linarith only[f13,f18,f6,g3,h3,h5]
       ·obtain h6|h6:=lt_or_ge x4 (-1)
        ·obtain h7|h7:=lt_or_ge x7 2
         ·linarith only[f12_1,f13,f18,f21,f32_1,f6,f8,h6,h7]
         ·obtain h8|h8:=lt_or_ge x10 2
          ·linarith only[f12_1,f18,f19,f21,f32,f34,g11_1,h6,h7,h8]
          ·obtain h9|h9:=lt_or_ge x4 (-2)
           ·linarith only[bad,f10,f12_1,f13,f15,f18,f19,f21,f4_1,f9,h9]
           ·obtain h10|h10:=lt_or_ge x6 3
            ·linarith only[bad,f10,f15,f18,f19,f21,f31_1,f34_1,f4_1,f6_1,f9,g11,h10,h8]
            ·linarith only[bad,f10,f13,f15,f19_1,f31,f4_1,f8,f9,g5,h10,h9]
        ·obtain h11|h11:=lt_or_ge x10 1
         ·linarith only[f18,f19,f25,f34,g11_1,g3,h11,h3,h5]
         ·obtain h12|h12:=lt_or_ge x1 1
          ·obtain h13|h13:=lt_or_ge H 0
           ·linarith only[bad,f10,f15,f19,f19_1,f6_1,f9,g5,h12,h13,h5,h6]
           ·obtain h14|h14:=lt_or_ge ρ (-1)
            ·obtain h15|h15:=lt_or_ge a 5
             ·linarith only[f21,f8,h14,h15]
             ·linarith only[bad,f10,f15,f18,f19,f9,g5,h12,h13,h15,h6]
            ·linarith only[bad,f10,f15,f18,f19,f3_1,f4,f9,h13,h14,h3]
          ·linarith only[bad,f10,f13,f15,f18,f19,f3_1,f9,g5,h12,h3,h6]
   ·linarith only[bad,f10,f12,f13,f15,f18,f19,f5,f7,f9,h1]
  ·linarith only[f19,f25_1]
 ·obtain f25|⟨f25,f25_1⟩:=f25
  ·obtain f20|f20|f20|f20:=f20
   ·linarith only[f19,f20]
   ·obtain h16|h16:=lt_or_ge x4 1
    ·obtain h17|h17:=lt_or_ge t 1
     ·obtain h18|h18:=lt_or_ge x6 (-2)
      ·linarith only[f12_1,f19_1,f20,f25,f31_1,f6,h16,h17,h18]
      ·obtain h19|h19:=lt_or_ge x3 2
       ·obtain h20|h20:=lt_or_ge x5 1
        ·linarith only[f19,f30_1,h20]
        ·linarith only[f11_1,f30,h19,h20]
       ·linarith only[f11,f12_1,f13,f31,f6,h16,h17,h18,h19]
     ·obtain h21|h21:=lt_or_ge x7 1
      ·linarith only[f32_1,h17,h21]
      ·obtain f24|f24|f24|f24:=f24
       ·obtain h22|h22:=lt_or_ge x6 (-2)
        ·linarith only[f12_1,f19_1,f24,f25,f31_1,h16,h22]
        ·obtain h23|h23:=lt_or_ge x10 0
         ·linarith only[f31,f32,f34,g11_1,h21,h22,h23]
         ·obtain h24|h24:=lt_or_ge x8 0
          ·linarith only[f31,f32,f33_1,h21,h22,h24]
          ·obtain h25|h25:=lt_or_ge x10 1
           ·obtain h26|h26:=lt_or_ge x5 1
            ·linarith only[f19,f30_1,h26]
            ·linarith only[f12_1,f18_1,f24,f30,f33,f34,g11_1,h16,h24,h25,h26]
           ·linarith only[bad,f10,f15,f18_1,f19,f24,f25,f34_1,f5,f6_1,f9,g11,h25]
       ·obtain h27|h27:=lt_or_ge x10 0
        ·linarith only[f12_1,f19_1,f20,f24,f32,f34,g11_1,h16,h21,h27]
        ·obtain h28|h28:=lt_or_ge x8 0
         ·obtain h29|h29:=lt_or_ge xC 2
          ·linarith only[f16,f19_1,f20,f24,f32,f33_1,f6_1,h21,h28,h29]
          ·obtain h30|h30:=lt_or_ge τ 6
           ·linarith only[f19_1,f20,f24,f32,f33_1,f6_1,h21,h28,h30]
           ·linarith only[f12_1,f19_1,f20,f24,f33_1,f6,h16,h28,h30]
         ·obtain h31|h31:=lt_or_ge a 5
          ·obtain h32|h32:=lt_or_ge x10 1
           ·obtain h33|h33:=lt_or_ge x2 2
            ·obtain h34|h34:=lt_or_ge x3 2
             ·obtain h35|h35:=lt_or_ge x5 1
              ·linarith only[f19,f30_1,h35]
              ·linarith only[f11_1,f30,h34,h35]
             ·linarith only[f11,f12_1,f18_1,f24,f33,f6_1,g3_1,h16,h28,h33,h34]
            ·obtain h36|h36:=lt_or_ge x4 0
             ·linarith only[f12_1,f19_1,f20,f32,f34,f6,g11_1,g3,h21,h32,h33,h36]
             ·obtain h37|h37:=lt_or_ge τ 4
              ·obtain h38|h38:=lt_or_ge x3 2
               ·linarith only[f11_1,f12,f19_1,f32,f34,g11_1,g3,h21,h32,h33,h36,h38]
               ·linarith only[f11,h37,h38]
              ·obtain h39|h39:=lt_or_ge t 3
               ·linarith only[bad,f10,f13,f15,f18_1,f33,f3_1,f9,h28,h31,h33,h37,h39]
               ·linarith only[f18_1,f24,f6_1,h31,h39]
           ·obtain h40|h40:=lt_or_ge x2 2
            ·linarith only[bad,f10,f15,f18_1,f19,f24,f34_1,f4_1,f6_1,f9,g11,g3_1,h32,h40]
            ·linarith only[bad,f10,f15,f18_1,f20,f24,f34_1,f3_1,f6_1,f9,g11,h31,h32,h40]
          ·obtain h41|h41:=lt_or_ge t 3
           ·linarith only[f13,f19_1,f6,h31,h41]
           ·obtain h42|h42:=lt_or_ge x4 0
            ·linarith only[bad,f10,f12_1,f15,f19_1,f20,f24,f4_1,f9,h31,h42]
            ·obtain h43|h43:=lt_or_ge x7 2
             ·linarith only[f32_1,h41,h43]
             ·linarith only[bad,f10,f16,f18_1,f20,f24,f32,f4_1,f6_1,f9,g5,h42,h43]
       ·obtain h44|h44:=lt_or_ge x3 2
        ·obtain h45|h45:=lt_or_ge x5 1
         ·linarith only[f19,f30_1,h45]
         ·linarith only[f11_1,f30,h44,h45]
        ·linarith only[f11,f24,h44]
       ·obtain h46|h46:=lt_or_ge x10 0
        ·linarith only[f12_1,f19_1,f20,f25,f32,f34,f6,g11_1,h16,h21,h46]
        ·obtain h47|h47:=lt_or_ge x2 1
         ·obtain h48|h48:=lt_or_ge x6 (-2)
          ·linarith only[f12_1,f19_1,f25,f31_1,g3_1,h16,h47,h48]
          ·obtain h49|h49:=lt_or_ge x8 0
           ·linarith only[f31,f32,f33_1,h21,h48,h49]
           ·obtain h50|h50:=lt_or_ge x5 1
            ·linarith only[f19,f30_1,h50]
            ·linarith only[f12_1,f18_1,f30,f31,g3_1,h16,h47,h48,h50]
         ·obtain h51|h51:=lt_or_ge ρ 1
          ·obtain h52|h52:=lt_or_ge x9 0
           ·linarith only[f19_1,f20,f25,f34,f6,h51,h52]
           ·obtain h53|h53:=lt_or_ge x3 2
            ·obtain h54|h54:=lt_or_ge x5 1
             ·linarith only[f19,f30_1,h54]
             ·linarith only[f11_1,f30,h53,h54]
            ·obtain h55|h55:=lt_or_ge x2 2
             ·linarith only[f11,f25,g3_1,h51,h53,h55]
             ·obtain h56|h56:=lt_or_ge x6 (-1)
              ·obtain h57|h57:=lt_or_ge xC 1
               ·linarith only[f16,f19_1,f25,f31_1,g3,h55,h56,h57]
               ·obtain h58|h58:=lt_or_ge x3 3
                ·linarith only[f11_1,f19_1,f25,f31_1,g3,h55,h56,h58]
                ·linarith only[bad,f10,f11,f16,f18_1,f20,f24,f34_1,f4_1,f6_1,h51,h52,h58]
              ·obtain h59|h59:=lt_or_ge x7 2
               ·linarith only[f11,f19_1,f20,f32_1,f6,h51,h53,h59]
               ·obtain h60|h60:=lt_or_ge x8 1
                ·linarith only[f31,f32,f33_1,h56,h59,h60]
                ·linarith only[bad,f10,f11,f16,f18_1,f20,f24,f32,f33,f4_1,f6_1,h53,h59,h60]
          ·obtain h61|h61:=lt_or_ge xC 2
           ·obtain h62|h62:=lt_or_ge x3 3
            ·obtain h63|h63:=lt_or_ge x8 0
             ·linarith only[f11_1,f19_1,f32,f33_1,g3,h21,h47,h51,h62,h63]
             ·linarith only[bad,f10,f11_1,f15,f18_1,f24,f32,f33,f4_1,f6_1,h21,h51,h62,h63]
            ·linarith only[f11,f16,h61,h62]
           ·obtain h64|h64:=lt_or_ge x5 2
            ·linarith only[bad,f10,f18_1,f24,f30_1,f32,f3_1,f4,f6_1,h21,h47,h51,h61,h64]
            ·linarith only[bad,f10,f12_1,f16,f19_1,f20,f24,f25,f30,f4_1,h16,h64]
    ·obtain h65|h65:=lt_or_ge x5 2
     ·obtain h66|h66:=lt_or_ge x6 (-2)
      ·linarith only[f12,f19_1,f30_1,f31_1,f7,h16,h65,h66]
      ·obtain h67|h67:=lt_or_ge τ 4
       ·linarith only[bad,f10,f12,f13,f15,f19_1,f5,f7,f9,h16,h67]
       ·obtain h68|h68:=lt_or_ge t 1
        ·linarith only[bad,f10,f13,f15,f18_1,f31,f5,f6,f9,h66,h67,h68]
        ·linarith only[bad,f10,f12,f15,f18_1,f31,f4_1,f6_1,f9,gdv,h16,h65,h66,h68]
     ·obtain f17|f17|f17:=f17
      ·linarith only[f17,f30,h65]
      ·obtain h69|h69:=lt_or_ge x3 5
       ·linarith only[f11_1,f17,h69]
       ·obtain h70|h70:=lt_or_ge x5 3
        ·linarith only[f11,f30_1,h69,h70]
        ·obtain h71|h71:=lt_or_ge x8 (-4)
         ·obtain h72|h72:=lt_or_ge x3 7
          ·linarith only[f11_1,f13,f19_1,f25,f33_1,f6,f7,h71,h72]
          ·obtain h73|h73:=lt_or_ge x5 4
           ·linarith only[f11,f30_1,h72,h73]
           ·obtain h74|h74:=lt_or_ge x11 2
            ·linarith only[f16,f30,gC,h73,h74]
            ·obtain h75|h75:=lt_or_ge x9 (-15)
             ·obtain h76|h76:=lt_or_ge x4 4
              ·linarith only[f12_1,f19_1,f20,f25,f34,f6,h75,h76]
              ·obtain h77|h77:=lt_or_ge x3 11
               ·linarith only[f11_1,f12,f13,f19_1,f34,f6,f7,h75,h76,h77]
               ·obtain h78|h78:=lt_or_ge x5 6
                ·linarith only[f11,f30_1,h77,h78]
                ·obtain h79|h79:=lt_or_ge x11 3
                 ·linarith only[f16,f30,gC,h78,h79]
                 ·linarith only[bad,f10,f13,f16,f19_1,f20,f25,f5,f9,gC_1,h79]
             ·obtain h80|h80:=lt_or_ge x8 (-7)
              ·linarith only[f33_1,f34_1,h75,h80]
              ·linarith only[bad,f10,f13,f16,f18_1,f20,f33,f4_1,f6_1,f9,gC_1,h74,h80]
         ·obtain h81|h81:=lt_or_ge x10 (-2)
          ·linarith only[f13,f19_1,f33,f34,f6,f7,g11_1,h71,h81]
          ·obtain h82|h82:=lt_or_ge x4 2
           ·linarith only[bad,f10,f16,f19_1,f20,f25,f30,f4_1,f9,g5_1,h70,h82]
           ·obtain h83|h83:=lt_or_ge x6 (-8)
            ·obtain h84|h84:=lt_or_ge x3 7
             ·obtain h85|h85:=lt_or_ge x10 (-1)
              ·obtain h86|h86:=lt_or_ge x1 1
               ·obtain h87|h87:=lt_or_ge x2 1
                ·linarith only[bad,f10,f16,f18_1,f25,f3,f33,f6_1,f9,g6,h70,h71,h86,h87]
                ·linarith only[f11_1,f12,f19_1,f31_1,g3,h82,h83,h84,h87]
               ·linarith only[f11_1,f19_1,f25,f31_1,f5,h83,h84,h86]
              ·linarith only[bad,f10,f11_1,f16,f19_1,f25,f31_1,f34_1,f5,f6_1,f9,g11,h83,h84,h85]
             ·linarith only[bad,f10,f11,f13,f16,f18_1,f20,f33,f4_1,f6_1,f9,h71,h84]
            ·obtain h88|h88:=lt_or_ge t 2
             ·linarith only[bad,f10,f13,f16,f18_1,f30,f31,f4_1,f6,f9,h70,h83,h88]
             ·linarith only[bad,f10,f12,f13,f16,f18_1,f31,f4_1,f6_1,f9,h82,h83,h88]
      ·linarith only[bad,f10,f13,f17,f19_1,f20,f25,f30,f5,f9,h65]
   ·obtain h89|h89:=lt_or_ge x3 1
    ·linarith only[f11_1,f19,h89]
    ·linarith only[bad,f10,f11,f13,f15,f19_1,f20,f5,f7,f9,h89]
   ·linarith only[bad,f10,f13,f15,f19,f19_1,f20,f5,f7,f9]
  ·obtain h90|h90:=lt_or_ge x7 1
   ·linarith only[f19_1,f25,f32_1,f6,f7,h90]
   ·obtain h91|h91:=lt_or_ge x4 1
    ·obtain h92|h92:=lt_or_ge x6 (-2)
     ·obtain h93|h93:=lt_or_ge xC 1
      ·linarith only[f12_1,f14,f16,f19_1,f31_1,h91,h92,h93]
      ·obtain h94|h94:=lt_or_ge τ 5
       ·linarith only[f12_1,f14,f19_1,f31_1,h91,h92,h94]
       ·obtain f24|f24|f24|f24:=f24
        ·linarith only[f12_1,f14,f24,h91,h94]
        ·linarith only[f24,f25,f7]
        ·linarith only[f24,h94]
        ·obtain h95|h95:=lt_or_ge x3 3
         ·linarith only[f11_1,h94,h95]
         ·obtain h96|h96:=lt_or_ge x5 2
          ·linarith only[f11,f30_1,h95,h96]
          ·linarith only[bad,f10,f12_1,f14,f16,f19_1,f24,f25,f30,f4_1,h91,h96]
     ·obtain h97|h97:=lt_or_ge x10 0
      ·linarith only[f31,f32,f34,g11_1,h90,h92,h97]
      ·obtain h98|h98:=lt_or_ge x8 0
       ·linarith only[f31,f32,f33_1,h90,h92,h98]
       ·obtain h99|h99:=lt_or_ge x4 0
        ·linarith only[bad,f10,f12_1,f14,f15,f19,f19_1,f25,f4_1,f9,h99]
        ·obtain h100|h100:=lt_or_ge x10 1
         ·obtain h101|h101:=lt_or_ge x5 1
          ·linarith only[f19,f30_1,h101]
          ·linarith only[f12_1,f18_1,f25,f30,f33,f34,f6,g11_1,h100,h101,h91,h98]
         ·obtain f24|f24|f24|f24:=f24
          ·linarith only[bad,f10,f14,f15,f18_1,f24,f34_1,f5,f6_1,f9,g11,g5,h100,h99]
          ·linarith only[f24,f25,f7]
          ·linarith only[bad,f10,f15,f18_1,f24,f25,f34_1,f4_1,f6_1,f9,g11,g5,h100,h99]
          ·obtain f36|f36|f36|f36|f36|f36|f36|f36|f36:=f36
           ·linarith only[bad,f10,f16,f18_1,f24,f25,f31,f36,f4_1,g5,h92,h99]
           ·linarith only[bad,f10,f15,f18_1,f24,f25,f34_1,f36,f4_1,f6_1,g11,g5,h100,h99]
           ·linarith only[bad,f10,f16,f18_1,f24,f25,f31,f36,f4_1,g5,h92,h99]
           ·linarith only[bad,f10,f14,f15,f18_1,f24,f34_1,f36,f4_1,f6_1,g11,g5,h100,h99]
           ·linarith only[bad,f10,f16,f18_1,f24,f25,f31,f34_1,f36,f4_1,f6_1,g11,h100,h92]
           ·linarith only[f12,f36,h99]
           ·linarith only[bad,f10,f14,f15,f18_1,f24,f31,f36,f4_1,g5,h92,h99]
           ·linarith only[bad,f10,f15,f18_1,f24,f25,f34_1,f36,f4_1,f6_1,g11,g5,h100,h99]
           ·linarith only[bad,f15,f18_1,f24,f25,f31,f34_1,f36,f4_1,f6_1,g11,g5,h100,h92,h99]
    ·obtain h102|h102:=lt_or_ge x3 4
     ·obtain h103|h103:=lt_or_ge x5 2
      ·linarith only[bad,f10,f12,f15,f18_1,f30_1,f32,f5,f6_1,f7,f9,h103,h90,h91]
      ·linarith only[f11_1,f30,h102,h103]
     ·obtain f17|f17|f17:=f17
      ·linarith only[f11,f17,h102]
      ·obtain f35|f35|f35|⟨f35,f35_1⟩:=f35
       ·obtain h104|h104:=lt_or_ge x3 5
        ·linarith only[f11_1,f17,h104]
        ·obtain h105|h105:=lt_or_ge x5 3
         ·linarith only[f11,f30_1,h104,h105]
         ·obtain h106|h106:=lt_or_ge x4 2
          ·linarith only[bad,f10,f16,f19_1,f25,f30,f35,f4_1,f9,g5_1,h105,h106]
          ·obtain h107|h107:=lt_or_ge x10 (-2)
           ·linarith only[bad,f10,f16,f18_1,f25,f32,f34,f35,f5,f6_1,f9,g11_1,h107,h90]
           ·obtain h108|h108:=lt_or_ge ρ 5
            ·obtain f24|f24|f24|f24:=f24
             ·linarith only[f24,f30,f35,h105,h108]
             ·linarith only[f24,f25,f7]
             ·linarith only[f17,f24]
             ·linarith only[bad,f10,f16,f19_1,f24,f25,f30,f35,f4_1,h105,h108]
            ·linarith only[bad,f10,f16,f18_1,f25,f32,f35,f5,f6_1,f9,h108,h90]
       ·linarith only[f17,f35]
       ·linarith only[bad,f10,f14,f16,f17,f18_1,f25,f34_1,f35,f4_1,f6_1,f9]
       ·obtain h109|h109:=lt_or_ge x3 5
        ·linarith only[f11_1,f17,h109]
        ·obtain h110|h110:=lt_or_ge x5 3
         ·linarith only[f11,f30_1,h109,h110]
         ·obtain h111|h111:=lt_or_ge x10 (-1)
          ·linarith only[bad,f10,f14,f16,f18_1,f25,f32,f34,f35_1,f5,f6_1,f9,h111,h90]
          ·linarith only[bad,f10,f14,f16,f18_1,f25,f30,f34_1,f4_1,f6_1,f9,g11,h110,h111]
      ·linarith only[bad,f10,f11,f14,f17,f18_1,f25,f32,f5,f6_1,f9,h102,h90]
theorem bpSfour2k1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (lev:3 ≤ l∧l ≤ 4) :
 0  ≤  300506*((8*a+20*ρ-8*τ))+1595952*(H)+1264*(y)-1595946*(τ)+1994936*(ucQ76 4 τ)+107903*(i)+426875*(m)-100359*((a%2))+1968391:=by
 have hL:=bpLfour2k1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFfour1 s dv lev)
 linarith only[hL]
theorem bpLfour2k2 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 xA xC y ρ τ φ:ℤ) (hh:bpHfour2 H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 xA xC y ρ τ φ) :
 0 ≤ 1595952*H+2404048*a+107903*i+426875*m-100359*x1-728414*xA+1994936*xC+1264*y+6010120*ρ-3999994*τ:=by
 obtain ⟨_,_,_,⟨_,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,f14,f15,f16,f17,⟨f18,f18_1⟩,f19,f20,f21,f25,f26,⟨f34,f34_1⟩,⟨f35,f35_1⟩,⟨f36,f36_1⟩,⟨f37,f37_1⟩,_,_,_,_,_,_,_,_,_,⟨g2,_⟩,_,_,_,_,_,_,_,⟨_,g10_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0 ≤ -1595952*H-2404048*a-107903*i-426875*m+100359*x1+728414*xA-1994936*xC-1264*y-6010120*ρ+3999994*τ-1 := by clear * - bad0;omega
 obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
 ·obtain f21|f21:=f21
  ·linarith only[f19,f21]
  ·obtain ⟨f25,f25_1⟩|⟨f25,f25_1,f25_2⟩:=f25
   ·linarith only[bad,f10,f13,f15,f18,f19,f21,f25_1,f5,f7,f9]
   ·obtain h1|h1:=lt_or_ge t 1
    ·linarith only[f13,f18,f25,f6,h1]
    ·obtain h2|h2:=lt_or_ge x6 1
     ·linarith only[f36_1,h1,h2]
     ·linarith only[bad,f10,f13,f15,f19,f19_1,f21,f26,f36,f4_1,f6_1,f9,h2]
 ·obtain f20|f20|f20|f20:=f20
  ·linarith only[f19,f20]
  ·obtain ⟨f25,f25_1⟩|⟨f25,f25_1,f25_2⟩:=f25
   ·obtain h3|h3:=lt_or_ge t 1
    ·linarith only[f13,f19_1,f6,f7,h3]
    ·obtain h4|h4:=lt_or_ge x6 1
     ·linarith only[f36_1,h3,h4]
     ·obtain h5|h5:=lt_or_ge ρ 2
      ·linarith only[bad,f10,f14,f15,f18_1,f25,f25_1,f36,f5,f6_1,f9,h4,h5]
      ·obtain h6|h6:=lt_or_ge x2 3
       ·linarith only[bad,f10,f11_1,f15,f18_1,f25_1,f36,f5,f6_1,f7,f9,h4,h5,h6]
       ·obtain h7|h7:=lt_or_ge x4 2
        ·linarith only[f11,f34_1,h6,h7]
        ·linarith only[bad,f10,f14,f16,f18_1,f25,f25_1,f34,f36,f5,f6_1,f9,h4,h7]
   ·obtain h8|h8:=lt_or_ge x6 1
    ·linarith only[f13,f19_1,f25,f36_1,f6,h8]
    ·obtain h9|h9:=lt_or_ge x3 1
     ·obtain h10|h10:=lt_or_ge x7 0
      ·linarith only[f12_1,f14,f19_1,f20,f37_1,f6,h10,h9]
      ·obtain h11|h11:=lt_or_ge τ 4
       ·obtain h12|h12:=lt_or_ge x2 2
        ·obtain h13|h13:=lt_or_ge x4 1
         ·linarith only[f19,f34_1,h13]
         ·linarith only[f11_1,f34,h12,h13]
        ·linarith only[f11,h11,h12]
       ·obtain h14|h14:=lt_or_ge a 4
        ·obtain h15|h15:=lt_or_ge x5 (-1)
         ·obtain h16|h16:=lt_or_ge ρ 1
          ·linarith only[f14,h11,h14,h16]
          ·linarith only[bad,f10,f16,f18_1,f26,f35_1,f37,f4_1,f6_1,f9,h10,h14,h15,h16]
         ·linarith only[f12_1,f18_1,f35,h11,h14,h15,h9]
        ·obtain h17|h17:=lt_or_ge x9 2
         ·linarith only[g10_1,h14,h17]
         ·obtain h18|h18:=lt_or_ge t 3
          ·linarith only[f13,f19_1,f6,h14,h18]
          ·obtain h19|h19:=lt_or_ge x6 2
           ·linarith only[f36_1,h18,h19]
           ·linarith only[bad,f10,f16,f18_1,f20,f26,f36,f6_1,f9,g2,h11,h14,h17,h19]
     ·obtain h20|h20:=lt_or_ge x4 2
      ·linarith only[bad,f10,f12,f15,f18_1,f25,f26,f34_1,f36,f4_1,f6_1,f9,h20,h8,h9]
      ·obtain f17|f17|f17:=f17
       ·linarith only[f17,f34,h20]
       ·obtain h21|h21:=lt_or_ge x2 5
        ·linarith only[f11_1,f17,h21]
        ·obtain h22|h22:=lt_or_ge x4 3
         ·linarith only[f11,f34_1,h21,h22]
         ·obtain h23|h23:=lt_or_ge ρ 5
          ·linarith only[bad,f10,f14,f16,f19_1,f20,f26,f34,f4_1,f9,h22,h23]
          ·obtain h24|h24:=lt_or_ge x3 3
           ·obtain h25|h25:=lt_or_ge x7 (-4)
            ·linarith only[f12_1,f14,f19_1,f20,f37_1,f6,h24,h25]
            ·linarith only[bad,f10,f13,f16,f18_1,f26,f36,f37,f4_1,f6_1,f9,h23,h25,h8]
           ·linarith only[bad,f10,f12,f16,f18_1,f20,f25,f26,f36,f4_1,f6_1,f9,h24,h8]
       ·linarith only[bad,f10,f17,f18_1,f20,f25,f26,f34,f36,f4_1,f6_1,f9,h20,h8]
  ·linarith only[bad,f10,f13,f15,f19,f19_1,f20,f26,f5,f7,f9]
  ·linarith only[bad,f10,f13,f15,f19,f19_1,f20,f26,f5,f7,f9]
theorem bpSfour2k2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (lev:3 ≤ l∧l ≤ 4) :
 0  ≤  300506*((8*a+20*ρ-8*τ))+1595952*(H)+1264*(y)-1595946*(τ)+1994936*(ucQ76 4 τ)+107903*(i)+426875*(m)-100359*((a%2))-728414*(if (1:ℤ) ≤ a then (1:ℤ) else 0)+0:=by
 have hL:=bpLfour2k2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFfour2 s dv lev)
 linarith only[hL]
theorem bpLfour2k3 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ:ℤ) (hh:bpHfour3 H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ) :
 0 ≤ 1595952*H+2404048*a+107903*i+426875*m-100359*x1+1994936*xC+1264*y+6010120*ρ-3999994*τ-7480163:=by
 obtain ⟨_,_,_,_,_,⟨f6,f6_1⟩,_,f9,f10,⟨f11,f11_1⟩,f13,f14,f15,f16,f17,⟨f18,f18_1⟩,f19,⟨f21,f21_1⟩,⟨f23,f23_1⟩,⟨f24,f24_1⟩,⟨f25,f25_1⟩,⟨f26,f26_1⟩,_,_,_,_,_,_,⟨gC,gC_1⟩,_,⟨g2,_⟩,_,_,_,_,_,_,⟨_,g9_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0 ≤ -1595952*H-2404048*a-107903*i-426875*m+100359*x1-1994936*xC-1264*y-6010120*ρ+3999994*τ+7480162 := by clear * - bad0;omega
 obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
 ·obtain h1|h1:=lt_or_ge t 1
  ·linarith only[f13,f18,f21,f6,h1]
  ·obtain h2|h2:=lt_or_ge x5 1
   ·linarith only[f25_1,h1,h2]
   ·linarith only[bad,f10,f14,f15,f19,f19_1,f21_1,f25,f6_1,f9,g2,g9_1,h2]
 ·obtain h3|h3:=lt_or_ge x5 1
  ·linarith only[f13,f19_1,f21,f25_1,f6,h3]
  ·obtain h4|h4:=lt_or_ge x6 0
   ·obtain h5|h5:=lt_or_ge ρ 3
    ·linarith only[f14,f19_1,f21_1,f25,f26_1,h3,h4,h5]
    ·obtain h6|h6:=lt_or_ge x6 (-1)
     ·obtain f17|f17|f17:=f17
      ·linarith only[f14,f17,f19_1,f21,f25,f26_1,h3,h6]
      ·obtain h7|h7:=lt_or_ge x2 5
       ·linarith only[f11_1,f17,h7]
       ·obtain h8|h8:=lt_or_ge x3 3
        ·linarith only[f11,f23_1,h7,h8]
        ·obtain h9|h9:=lt_or_ge x4 (-8)
         ·obtain h10|h10:=lt_or_ge ρ 6
          ·linarith only[f14,f19_1,f21_1,f24_1,h10,h9]
          ·obtain h11|h11:=lt_or_ge x3 4
           ·linarith only[f19_1,f21,f23_1,f24_1,h10,h11,h9]
           ·obtain h12|h12:=lt_or_ge x7 2
            ·linarith only[f16,f23,gC,h11,h12]
            ·linarith only[bad,f10,f14,f16,f18_1,f21_1,f25,f6_1,f9,g2,g9_1,gC_1,h12,h3]
         ·linarith only[bad,f10,f16,f18_1,f21_1,f23,f24,f25,f6_1,f9,g2,g9_1,h3,h8,h9]
      ·linarith only[bad,f10,f14,f17,f18_1,f21_1,f25,f26_1,f6_1,f9,g2,g9_1,h3,h6]
     ·obtain h13|h13:=lt_or_ge xC 2
      ·linarith only[f16,f19_1,f21,f25,f26_1,h13,h3,h4,h5]
      ·obtain h14|h14:=lt_or_ge τ 6
       ·linarith only[f19_1,f21,f25,f26_1,h14,h3,h4,h5]
       ·obtain h15|h15:=lt_or_ge x3 2
        ·linarith only[f23_1,h14,h15]
        ·linarith only[bad,f10,f14,f16,f18_1,f21_1,f23,f26,f6_1,f9,g2,g9_1,h15,h6]
   ·obtain h16|h16:=lt_or_ge ρ 2
    ·obtain h17|h17:=lt_or_ge x6 1
     ·linarith only[f14,f19_1,f21_1,f25,f26_1,h16,h17,h3]
     ·linarith only[bad,f10,f14,f15,f18_1,f19,f21_1,f26,f6_1,f9,g2,g9_1,h17]
    ·obtain h18|h18:=lt_or_ge x2 2
     ·linarith only[bad,f10,f11_1,f15,f18_1,f21,f25,f6_1,f9,g2,g9_1,h16,h18,h3]
     ·linarith only[bad,f10,f11,f16,f18_1,f21_1,f26,f6_1,f9,g2,g9_1,h16,h18,h4]
theorem bpSfour2k3 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (lev:3 ≤ l∧l ≤ 4) :
 0  ≤  300506*((8*a+20*ρ-8*τ))+1595952*(H)+1264*(y)-1595946*(τ)+1994936*(ucQ76 4 τ)+107903*(i)+426875*(m)-100359*((a%2))-7480163:=by
 have hL:=bpLfour2k3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFfour3 s dv lev)
 linarith only[hL]
theorem bpLfour2k4 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 xC y ρ τ φ:ℤ) (hh:bpHfour4 H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 xC y ρ τ φ) :
 0 ≤ 1595952*H+2404048*a+107903*i+426875*m-100359*x1+1994936*xC+1264*y+6010120*ρ-3999994*τ:=by
 obtain ⟨_,_,_,_,⟨f3,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,f14,f15,f16,f17,⟨f18,f18_1⟩,f19,_,_,f30,⟨f32,f32_1⟩,⟨f33,f33_1⟩,⟨f34,f34_1⟩,⟨f35,f35_1⟩,_,_,_,_,_,⟨gdv,_⟩,⟨gC,gC_1⟩,_,_,⟨g3,g3_1⟩,_,_,_,_,_,_,_⟩:=hh
 by_contra! bad0
 have bad : 0 ≤ -1595952*H-2404048*a-107903*i-426875*m+100359*x1-1994936*xC-1264*y-6010120*ρ+3999994*τ-1 := by clear * - bad0;omega
 obtain f30|f30|f30:=f30
 ·obtain h1|h1:=lt_or_ge x8 (-1)
  ·obtain h2|h2:=lt_or_ge x3 3
   ·linarith only[f11_1,f13,f14,f18,f35_1,f6,f7,h1,h2]
   ·obtain h3|h3:=lt_or_ge x5 2
    ·linarith only[f11,f32_1,h2,h3]
    ·obtain f17|f17|f17:=f17
     ·linarith only[f17,f32,h3]
     ·obtain h4|h4:=lt_or_ge x3 5
      ·linarith only[f11_1,f17,h4]
      ·obtain h5|h5:=lt_or_ge x5 3
       ·linarith only[f11,f32_1,h4,h5]
       ·obtain h6|h6:=lt_or_ge x4 3
        ·obtain h7|h7:=lt_or_ge x6 (-9)
         ·obtain h8|h8:=lt_or_ge xC 9
          ·linarith only[f14,f16,f18,f33_1,f7,h7,h8]
          ·obtain h9|h9:=lt_or_ge x3 7
           ·linarith only[f11_1,f14,f18,f33_1,f7,h7,h9]
           ·obtain h10|h10:=lt_or_ge x5 4
            ·linarith only[f11,f32_1,h10,h9]
            ·linarith only[bad,f10,f12_1,f14,f16,f18,f30,f32,f4_1,f9,h10,h6]
         ·obtain f19|f19:=f19
          ·linarith only[f17,f19]
          ·obtain h11|h11:=lt_or_ge a 2
           ·linarith only[bad,f10,f13,f16,f19,f32,f33,f5,f9,h11,h5,h7]
           ·obtain h12|h12:=lt_or_ge x2 1
            ·linarith only[g3_1,h11,h12]
            ·obtain h13|h13:=lt_or_ge x7 1
             ·linarith only[f13,f18,f34_1,f6,h11,h13]
             ·linarith only[bad,f10,f16,f18,f30,f32,f34,f3_1,f4,f6_1,f9,h12,h13,h5]
        ·obtain h14|h14:=lt_or_ge x3 8
         ·linarith only[bad,f10,f11_1,f12,f13,f16,f18,f5,f7,f9,h14,h6]
         ·obtain h15|h15:=lt_or_ge x9 2
          ·linarith only[f11,f16,gC,h14,h15]
          ·linarith only[bad,f10,f13,f14,f16,f18,f30,f5,f9,gC_1,h15]
     ·linarith only[bad,f10,f13,f17,f18,f30,f32,f5,f7,f9,h3]
  ·obtain f19|f19:=f19
   ·linarith only[bad,f10,f13,f15,f18,f19,f30,f5,f7,f9]
   ·obtain h16|h16:=lt_or_ge x6 (-2)
    ·obtain h17|h17:=lt_or_ge x2 1
     ·obtain h18|h18:=lt_or_ge x4 1
      ·linarith only[f12_1,f14,f18,f33_1,g3_1,h16,h17,h18]
      ·linarith only[bad,f10,f12,f16,f19,f33_1,f35,f4_1,f6_1,f9,g3_1,h1,h16,h17,h18]
     ·obtain h19|h19:=lt_or_ge x4 1
      ·obtain h20|h20:=lt_or_ge xC 1
       ·linarith only[f14,f16,f18,f33_1,g3,h16,h17,h20]
       ·obtain h21|h21:=lt_or_ge x1 1
        ·obtain h22|h22:=lt_or_ge τ 5
         ·linarith only[f14,f18,f33_1,g3,h16,h17,h22]
         ·obtain h23|h23:=lt_or_ge x3 3
          ·linarith only[f11_1,h22,h23]
          ·linarith only[bad,f10,f11,f12_1,f16,f19,f30,f35,f6_1,f9,h1,h19,h21,h23]
        ·obtain h24|h24:=lt_or_ge x3 3
         ·linarith only[f11_1,f14,f18,f33_1,f3_1,h16,h17,h21,h24]
         ·obtain h25|h25:=lt_or_ge x5 2
          ·linarith only[f11,f32_1,h24,h25]
          ·linarith only[bad,f10,f12_1,f16,f19,f30,f32,f35,f4_1,f6_1,f9,h1,h19,h25]
      ·linarith only[bad,f10,f12,f13,f16,f19,f33_1,f35,f4_1,f6_1,f9,h1,h16,h19]
    ·obtain h26|h26:=lt_or_ge x4 1
     ·obtain h27|h27:=lt_or_ge τ 3
      ·obtain h28|h28:=lt_or_ge x5 1
       ·linarith only[bad,f10,f13,f15,f18,f30,f5,f7,f9,gdv,h28]
       ·linarith only[f32,h27,h28]
      ·obtain h29|h29:=lt_or_ge x3 2
       ·linarith only[f11_1,h27,h29]
       ·obtain h30|h30:=lt_or_ge t 2
        ·linarith only[f11,f12_1,f13,f33,f6,h16,h26,h29,h30]
        ·obtain h31|h31:=lt_or_ge x8 0
         ·linarith only[f33,f35_1,h16,h30,h31]
         ·obtain h32|h32:=lt_or_ge t 3
          ·linarith only[f11,f12_1,f13,f35,f6,h26,h29,h31,h32]
          ·obtain h33|h33:=lt_or_ge x6 (-1)
           ·obtain h34|h34:=lt_or_ge x2 2
            ·linarith only[bad,f10,f11,f16,f19,f3,f33,f35,f4_1,f6_1,f9,h16,h29,h31,h34]
            ·linarith only[bad,f10,f11,f16,f19,f30,f33_1,f35,f3_1,f6_1,f9,h29,h31,h33,h34]
           ·linarith only[bad,f10,f11,f16,f19,f30,f33,f4_1,f6_1,f9,h29,h32,h33]
     ·linarith only[bad,f10,f12,f13,f15,f19,f33,f5,f7,f9,h16,h26]
 ·obtain f19|f19:=f19
  ·obtain h35|h35:=lt_or_ge x6 1
   ·linarith only[bad,f10,f13,f15,f30,f33_1,f5,f7,f8,f9,h35]
   ·obtain h36|h36:=lt_or_ge x2 1
    ·linarith only[bad,f10,f13,f15,f18_1,f33,f4_1,f8,f9,g3_1,h35,h36]
    ·obtain h37|h37:=lt_or_ge x6 2
     ·obtain h38|h38:=lt_or_ge x4 0
      ·linarith only[bad,f10,f12_1,f13,f15,f30,f33_1,f3_1,f8,f9,h36,h37,h38]
      ·linarith only[bad,f10,f12,f13,f15,f18,f19,f3_1,f9,g3,h36,h38]
     ·linarith only[bad,f10,f13,f15,f18_1,f30,f33,f4_1,f8,f9,h37]
  ·linarith only[bad,f10,f13,f15,f19,f30,f5,f7,f8,f9]
 ·obtain f19|f19:=f19
  ·obtain h39|h39:=lt_or_ge x8 1
   ·linarith only[bad,f10,f13,f14,f15,f18,f19,f35_1,f5,f6,f9,h39]
   ·linarith only[bad,f10,f13,f15,f18_1,f30,f35,f4_1,f6_1,f8,f9,h39]
  ·linarith only[bad,f10,f13,f14,f15,f19,f30,f5,f7,f9]
theorem bpSfour2k4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (lev:3 ≤ l∧l ≤ 4) :
 0  ≤  300506*((8*a+20*ρ-8*τ))+1595952*(H)+1264*(y)-1595946*(τ)+1994936*(ucQ76 4 τ)+107903*(i)+426875*(m)-100359*((a%2))+0:=by
 have hL:=bpLfour2k4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFfour4 s dv lev)
 linarith only[hL]
theorem bpCfour2 {h:ℤ} {l:ℕ} (level:h=4) (jl:3≤l∧l≤4):
 uik76 ⟨300506,1595952,0,1264,-1595946,1994936,0⟩ bpRfour2 h l:=by
 subst h
 intro k a H ρ τ y t φ i m s dv
 have cap:=s.kind
 interval_cases k
 ·have v:=bpSfour2k0 s dv jl
  norm_num [bpRfour2,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=bpSfour2k1 s dv jl
  norm_num [bpRfour2,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=bpSfour2k2 s dv jl
  by_cases ap : (1:ℤ) ≤ a <;> norm_num [bpRfour2,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢ <;> linarith only[v]
 ·have v:=bpSfour2k3 s dv jl
  norm_num [bpRfour2,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=bpSfour2k4 s dv jl
  norm_num [bpRfour2,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
theorem bpEfour2 {W A R H Y₀ S U C B n0 n1 v den E i m:ℤ}
 (b:Bounds W A R H Y₀ S U C B) (uc:4*U≤W+n0+n1) (sc:S≤2097152+8*U)
 (paid:bpRfour2.total
  ((⟨300506,1595952,0,1264,-1595946,1994936,0⟩:Mix).eval
   (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m):
  boostedPaid76 bpRfour2
   3999995 0 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold boostedPaid76
 simp only[bpRfour2,Rate.total, Mix.eval] at paid ⊢
 norm_num
 rcases ha with ha|ha <;> linarith only[hm,hu,hy,he,hc,hn,hb,ha,paid,uc,sc]
def bpRfour3 : Rate:=⟨7072859,3725355,6071933,1906817,107903,728414,426875⟩
theorem bpLfour3k0 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 xC y ρ τ φ:ℤ) (hh:bpHfour0 H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 xC y ρ τ φ) :
 0 ≤ 1667944*H+2332056*a+107903*i+426875*m-1906817*x1+2084921*xC-21233*y+5830140*ρ-3999992*τ+7072859:=by
 obtain ⟨_,_,_,⟨_,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,f14,f15,f16,f17,⟨f18,f18_1⟩,f19,f20,_,⟨f24,f24_1⟩,⟨f25,f25_1⟩,⟨f26,f26_1⟩,⟨f27,f27_1⟩,_,_,_,_,_,_,_,_,⟨g2,g2_1⟩,_,_,_,_,_,_,_,⟨g10,g10_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0 ≤ -1667944*H-2332056*a-107903*i-426875*m+1906817*x1-2084921*xC+21233*y-5830140*ρ+3999992*τ-7072860 := by clear * - bad0;omega
 obtain f20|f20|f20|f20:=f20
 ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
  ·linarith only[bad,f10,f13,f14,f15,f19_1,f20,f4_1,f9]
  ·linarith only[f19,f20]
 ·obtain h1|h1:=lt_or_ge t 1
  ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
   ·linarith only[bad,f10,f13,f15,f19,f19_1,f20,f4_1,f5,f9]
   ·obtain h2|h2:=lt_or_ge x3 1
    ·obtain h3|h3:=lt_or_ge x7 (-1)
     ·linarith only[f12_1,f14,f19_1,f20,f27_1,f6,h2,h3]
     ·obtain h4|h4:=lt_or_ge ρ 1
      ·obtain h5|h5:=lt_or_ge x7 0
       ·linarith only[f14,f19_1,f20,f27_1,f6,h4,h5]
       ·linarith only[f13,f19,f27,f6,h1,h4,h5]
      ·obtain h6|h6:=lt_or_ge x2 2
       ·linarith only[bad,f10,f11_1,f13,f15,f18_1,f5,f7,f9,h4,h6]
       ·linarith only[f11,f12_1,f13,f27,f6,h1,h2,h3,h6]
    ·obtain h7|h7:=lt_or_ge x7 (-2)
     ·obtain f17|f17|f17:=f17
      ·linarith only[f13,f14,f17,f19_1,f27_1,f6,f7,h7]
      ·obtain h8|h8:=lt_or_ge x2 5
       ·linarith only[f11_1,f17,h8]
       ·obtain h9|h9:=lt_or_ge x4 3
        ·linarith only[f11,f24_1,h8,h9]
        ·obtain h10|h10:=lt_or_ge x3 2
         ·linarith only[f12_1,f19_1,f20,f24,f6,h1,h10,h9]
         ·obtain h11|h11:=lt_or_ge x5 (-9)
          ·obtain h12|h12:=lt_or_ge ρ 5
           ·linarith only[f14,f19_1,f20,f25_1,f6,h1,h11,h12]
           ·obtain h13|h13:=lt_or_ge x3 3
            ·obtain h14|h14:=lt_or_ge x4 4
             ·linarith only[f19_1,f24_1,f25_1,f7,h11,h12,h14]
             ·linarith only[f12_1,f19_1,f20,f24,f6,h1,h13,h14]
            ·linarith only[bad,f10,f12,f13,f14,f16,f19_1,f5,f6,f9,h1,h13]
          ·linarith only[bad,f10,f13,f16,f18_1,f24,f25,f5,f6,f9,h1,h11,h9]
      ·linarith only[bad,f10,f13,f14,f17,f19_1,f27_1,f5,f6,f9,h1,h7]
     ·obtain h15|h15:=lt_or_ge xC 2
      ·obtain h16|h16:=lt_or_ge x2 3
       ·linarith only[bad,f10,f11_1,f12,f13,f15,f18_1,f5,f7,f9,h16,h2]
       ·linarith only[f11,f16,h15,h16]
      ·obtain h17|h17:=lt_or_ge τ 6
       ·linarith only[bad,f10,f12,f13,f18_1,f5,f7,f9,h15,h17,h2]
       ·linarith only[bad,f10,f13,f16,f18_1,f27,f5,f6,f9,h1,h17,h7]
  ·obtain h18|h18:=lt_or_ge x6 1
   ·linarith only[f26_1,h1,h18]
   ·obtain h19|h19:=lt_or_ge x9 1
    ·obtain h20|h20:=lt_or_ge ρ 1
     ·linarith only[bad,f10,f14,f15,f18_1,f26,f4_1,f6_1,f9,g2_1,h18,h19,h20]
     ·obtain h21|h21:=lt_or_ge x2 3
      ·linarith only[bad,f10,f11_1,f15,f18_1,f26,f4_1,f5,f6_1,f9,h18,h20,h21]
      ·obtain h22|h22:=lt_or_ge x4 2
       ·linarith only[f11,f24_1,h21,h22]
       ·obtain f17|f17|f17:=f17
        ·linarith only[f17,f24,h22]
        ·linarith only[bad,f10,f14,f16,f17,f18_1,f26,f4_1,f6_1,f9,g2_1,h18,h19]
        ·linarith only[bad,f10,f14,f17,f18_1,f24,f26,f4_1,f6_1,f9,g2_1,h18,h19,h22]
    ·obtain h23|h23:=lt_or_ge x7 0
     ·obtain h24|h24:=lt_or_ge x3 1
      ·obtain h25|h25:=lt_or_ge xC 2
       ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
        ·linarith only[f14,f18,f19,f27_1,g10,h1,h19,h23]
        ·obtain h26|h26:=lt_or_ge x2 3
         ·linarith only[f11_1,f14,f19_1,f26,f27_1,g10,h18,h19,h23,h26]
         ·linarith only[f11,f16,h25,h26]
       ·obtain h27|h27:=lt_or_ge x4 2
        ·linarith only[f14,f18,f24_1,f26,f27_1,g10,h18,h19,h23,h27]
        ·linarith only[bad,f10,f12_1,f14,f16,f18_1,f20,f24,f4_1,f9,h24,h27]
      ·obtain f17|f17|f17:=f17
       ·linarith only[bad,f10,f12,f16,f17,f18_1,f26,f4_1,f6_1,f9,g2,h18,h19,h24]
       ·obtain h28|h28:=lt_or_ge x2 5
        ·linarith only[f11_1,f17,h28]
        ·obtain h29|h29:=lt_or_ge x4 3
         ·linarith only[f11,f24_1,h28,h29]
         ·linarith only[bad,f10,f16,f18_1,f20,f24,f26,f4_1,f6_1,f9,g2,h18,h19,h29]
       ·linarith only[bad,f10,f12,f17,f18_1,f20,f26,f4_1,f6_1,f9,g2,h18,h19,h24]
     ·obtain h30|h30:=lt_or_ge a 5
      ·obtain h31|h31:=lt_or_ge x9 2
       ·obtain h32|h32:=lt_or_ge x2 2
        ·linarith only[bad,f10,f11_1,f15,f18_1,f20,f26,f6_1,f9,g10_1,g2,h18,h19,h32]
        ·linarith only[bad,f10,f11,f14,f16,f18_1,f27,f6_1,f9,g10_1,g2,h23,h31,h32]
       ·linarith only[bad,f10,f13,f15,f18_1,f20,f27,f6_1,f9,g2,h23,h30,h31]
      ·obtain h33|h33:=lt_or_ge t 3
       ·linarith only[bad,f10,f13,f15,f20,f27,f6,f9,g10_1,g2,h23,h30,h33]
       ·obtain h34|h34:=lt_or_ge x6 2
        ·linarith only[f26_1,h33,h34]
        ·linarith only[bad,f10,f15,f16,f18_1,f20,f26,f4_1,f6_1,f9,h30,h34]
 ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
  ·linarith only[bad,f10,f13,f14,f15,f19,f19_1,f4_1,f9]
  ·linarith only[bad,f10,f13,f15,f18_1,f19,f20,f4_1,f5,f9]
 ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
  ·linarith only[bad,f10,f13,f14,f15,f19,f19_1,f4_1,f9]
  ·linarith only[bad,f10,f13,f15,f18_1,f19,f20,f4_1,f5,f9]
theorem bpSfour3k0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (lev:3 ≤ l∧l ≤ 4) :
 0  ≤  291507*((8*a+20*ρ-8*τ))+1667944*(H)-21233*(y)-1667936*(τ)+2084921*(ucQ76 4 τ)+107903*(i)+426875*(m)-1906817*((a%2))+7072859:=by
 have hL:=bpLfour3k0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFfour0 s dv lev)
 linarith only[hL]
theorem bpLfour3k1 (H a i m t x0 x1 x10 x11 x2 x3 x4 x5 x6 x7 x8 x9 xC y ρ τ φ:ℤ) (hh:bpHfour1 H a i m t x0 x1 x10 x11 x2 x3 x4 x5 x6 x7 x8 x9 xC y ρ τ φ) :
 0 ≤ 1667944*H+2332056*a+107903*i+426875*m-1906817*x1+2084921*xC-21233*y+5830140*ρ-3999992*τ+3725355:=by
 obtain ⟨_,_,_,_,⟨f3,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,f14,f15,f16,f17,⟨f18,f18_1⟩,f19,f20,f21,f24,f25,⟨f30,f30_1⟩,⟨f31,f31_1⟩,⟨f32,f32_1⟩,⟨f33,f33_1⟩,⟨f34,f34_1⟩,f35,f36,_,⟨_,f111_1⟩,_,_,_,⟨gdv,_⟩,⟨gC,gC_1⟩,_,⟨g2,_⟩,⟨g3,g3_1⟩,_,⟨g5,g5_1⟩,_,⟨g7,_⟩,_,_,_,⟨g11,g11_1⟩,_⟩:=hh
 by_contra! bad0
 have bad : 0 ≤ -1667944*H-2332056*a-107903*i-426875*m+1906817*x1-2084921*xC+21233*y-5830140*ρ+3999992*τ-3725356 := by clear * - bad0;omega
 obtain f20|f20|f20|f20:=f20
 ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
  ·obtain f25|⟨f25,f25_1⟩:=f25
   ·obtain h1|h1:=lt_or_ge x4 0
    ·obtain f21|f21:=f21
     ·linarith only[f20,f21]
     ·obtain h2|h2:=lt_or_ge x9 1
      ·linarith only[f12_1,f13,f18,f20,f25,f34,f6,h1,h2]
      ·obtain h3|h3:=lt_or_ge x2 2
       ·obtain h4|h4:=lt_or_ge x7 1
        ·linarith only[f12_1,f13,f32_1,f34_1,f6,f8,h1,h2,h4]
        ·linarith only[bad,f10,f15,f19_1,f20,f25,f3,f32,f4_1,f6_1,f9,h3,h4]
       ·obtain h5|h5:=lt_or_ge x4 (-1)
        ·obtain h6|h6:=lt_or_ge x7 2
         ·linarith only[f12_1,f13,f18,f21,f32_1,f6,f8,h5,h6]
         ·obtain h7|h7:=lt_or_ge x10 2
          ·linarith only[f12_1,f18,f20,f21,f32,f34,g11_1,h5,h6,h7]
          ·obtain h8|h8:=lt_or_ge x4 (-2)
           ·linarith only[bad,f10,f12_1,f13,f15,f19_1,f20,f21,f4_1,f9,h8]
           ·obtain h9|h9:=lt_or_ge x6 3
            ·linarith only[bad,f10,f15,f18,f20,f21,f31_1,f34_1,f4_1,f6_1,f9,g11,h7,h9]
            ·linarith only[bad,f10,f13,f15,f19_1,f31,f4_1,f8,f9,g5,h8,h9]
        ·obtain h10|h10:=lt_or_ge t 2
         ·linarith only[f13,f18,f6,g3,h10,h3]
         ·linarith only[bad,f10,f15,f19_1,f20,f3_1,f4_1,f6_1,f9,g5,h10,h3,h5]
    ·linarith only[bad,f10,f12,f13,f15,f19_1,f20,f5,f7,f9,h1]
   ·linarith only[f20,f25_1]
  ·linarith only[f19,f20]
 ·obtain h11|h11:=lt_or_ge x4 1
  ·obtain h12|h12:=lt_or_ge x6 (-2)
   ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
    ·linarith only[f14,f18,f19,f31_1,f7,h12]
    ·obtain f25|⟨f25,f25_1⟩:=f25
     ·obtain h13|h13:=lt_or_ge x7 1
      ·linarith only[f12_1,f19_1,f20,f25,f31_1,f32_1,f6,h11,h12,h13]
      ·obtain f24|f24|f24|f24:=f24
       ·linarith only[f12_1,f19_1,f24,f25,f31_1,h11,h12]
       ·obtain h14|h14:=lt_or_ge xC 2
        ·linarith only[f16,f19_1,f20,f24,f31_1,f32,f6_1,h12,h13,h14]
        ·obtain h15|h15:=lt_or_ge τ 6
         ·linarith only[f19_1,f20,f24,f31_1,f32,f6_1,h12,h13,h15]
         ·obtain h16|h16:=lt_or_ge x5 2
          ·linarith only[f30_1,h15,h16]
          ·linarith only[bad,f10,f12_1,f16,f18_1,f20,f24,f30,f4_1,f9,h11,h16]
       ·linarith only[f19_1,f24,f25,f31_1,f7,h12]
       ·obtain h17|h17:=lt_or_ge x3 3
        ·linarith only[f11_1,f12_1,f19_1,f25,f31_1,h11,h12,h17]
        ·obtain h18|h18:=lt_or_ge x5 2
         ·linarith only[f11,f30_1,h17,h18]
         ·linarith only[bad,f10,f12_1,f16,f18_1,f20,f24,f25,f30,f4_1,h11,h18]
     ·obtain h19|h19:=lt_or_ge xC 1
      ·linarith only[f12_1,f14,f16,f19_1,f31_1,h11,h12,h19]
      ·obtain h20|h20:=lt_or_ge τ 5
       ·linarith only[f12_1,f14,f19_1,f31_1,h11,h12,h20]
       ·obtain f24|f24|f24|f24:=f24
        ·linarith only[f12_1,f14,f24,h11,h20]
        ·linarith only[f24,f25,f7]
        ·linarith only[f24,h20]
        ·obtain h21|h21:=lt_or_ge x3 3
         ·linarith only[f11_1,h20,h21]
         ·obtain h22|h22:=lt_or_ge x5 2
          ·linarith only[f11,f30_1,h21,h22]
          ·linarith only[bad,f10,f12_1,f14,f16,f18_1,f24,f25,f30,f4_1,h11,h22]
   ·obtain h23|h23:=lt_or_ge t 1
    ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
     ·obtain h24|h24:=lt_or_ge ρ 0
      ·linarith only[f18,f20,f6,f8,h23,h24]
      ·linarith only[bad,f10,f13,f15,f19,f19_1,f5,f7,f9,h24]
     ·obtain f25|⟨f25,f25_1⟩:=f25
      ·obtain h25|h25:=lt_or_ge x3 2
       ·obtain h26|h26:=lt_or_ge x5 1
        ·linarith only[f19,f30_1,h26]
        ·linarith only[f11_1,f30,h25,h26]
       ·linarith only[f11,f12_1,f13,f31,f6,h11,h12,h23,h25]
      ·linarith only[f19_1,f25,f6,f7,h23]
    ·obtain h27|h27:=lt_or_ge x2 1
     ·obtain f25|⟨f25,f25_1⟩:=f25
      ·obtain h28|h28:=lt_or_ge x7 1
       ·linarith only[f32_1,h23,h28]
       ·obtain h29|h29:=lt_or_ge x10 0
        ·linarith only[f31,f32,f34,g11_1,h12,h28,h29]
        ·obtain h30|h30:=lt_or_ge x8 0
         ·linarith only[f31,f32,f33_1,h12,h28,h30]
         ·obtain h31|h31:=lt_or_ge x5 1
          ·linarith only[bad,f10,f15,f18_1,f25,f3,f32,f4_1,f6_1,f9,gdv,h27,h28,h31]
          ·linarith only[f12_1,f18_1,f30,f31,g3_1,h11,h12,h27,h31]
      ·obtain h32|h32:=lt_or_ge x10 0
       ·linarith only[f31,f34,g11_1,h12,h23,h32]
       ·obtain h33|h33:=lt_or_ge x8 0
        ·linarith only[f31,f33_1,f34_1,g11,h12,h32,h33]
        ·obtain h34|h34:=lt_or_ge x4 0
         ·linarith only[f12_1,f14,f25_1,g3_1,h27,h34]
         ·obtain h35|h35:=lt_or_ge x10 1
          ·obtain h36|h36:=lt_or_ge x5 1
           ·linarith only[f25_1,f30_1,h36]
           ·linarith only[f12_1,f18_1,f30,f33,f34,g11_1,g3_1,h11,h27,h33,h35,h36]
          ·linarith only[bad,f10,f14,f15,f18_1,f34_1,f4_1,f6_1,f9,g11,g3_1,g5,h27,h34,h35]
     ·obtain h37|h37:=lt_or_ge t 2
      ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
       ·linarith only[bad,f10,f15,f19,f19_1,f20,f3_1,f4_1,f6_1,f9,h23,h27]
       ·obtain h38|h38:=lt_or_ge x7 1
        ·linarith only[f32_1,h23,h38]
        ·linarith only[f32,h37,h38]
      ·obtain h39|h39:=lt_or_ge x10 0
       ·linarith only[f31,f34,g11_1,h12,h37,h39]
       ·obtain h40|h40:=lt_or_ge x8 0
        ·linarith only[f31,f33_1,h12,h37,h40]
        ·obtain h41|h41:=lt_or_ge a 5
         ·obtain h42|h42:=lt_or_ge x2 2
          ·obtain h43|h43:=lt_or_ge x3 2
           ·obtain h44|h44:=lt_or_ge x5 1
            ·linarith only[bad,f10,f15,f18_1,f20,f3_1,f6_1,f9,g3_1,gdv,h27,h37,h44]
            ·linarith only[f11_1,f30,h43,h44]
           ·obtain f24|f24|f24|f24:=f24
            ·linarith only[f24,g3,h27]
            ·linarith only[f11,f12_1,f18_1,f24,f33,f6_1,g3_1,h11,h40,h42,h43]
            ·linarith only[f11,f24,h43]
            ·obtain f36|f36|f36|f36|f36|f36|f36|f36|f36:=f36
             ·linarith only[f12_1,f18_1,f31,f36,g3_1,h11,h12,h42]
             ·linarith only[f11,f36,h43]
             ·linarith only[f36,g3_1,h42]
             ·linarith only[bad,f10,f11,f16,f18_1,f24,f31,f33,f36,f6_1,g2,h12,h27,h40,h43]
             ·linarith only[bad,f10,f11,f16,f18_1,f24,f33,f36,f3_1,f6_1,g3_1,h40,h42,h43]
             ·linarith only[f11,f14,f36,g3_1,h42,h43]
             ·linarith only[bad,f10,f11,f16,f18_1,f24,f31,f36,f3_1,g3_1,h12,h42,h43]
             ·linarith only[bad,f10,f11,f16,f18_1,f24,f33,f36,f3_1,f6_1,g3_1,h40,h42,h43]
             ·linarith only[bad,f11,f16,f18_1,f24,f31,f33,f36,f3_1,f6_1,g3_1,h12,h40,h42,h43]
          ·obtain h45|h45:=lt_or_ge x4 0
           ·linarith only[bad,f10,f14,f15,f18_1,f20,f3_1,f9,g5_1,h41,h42,h45]
           ·obtain h46|h46:=lt_or_ge x10 1
            ·obtain h47|h47:=lt_or_ge τ 4
             ·obtain h48|h48:=lt_or_ge x3 2
              ·linarith only[bad,f10,f111_1,f11_1,f15,f34,f3_1,f4,f9,g11_1,g5,h37,h42,h45,h46,h48]
              ·linarith only[f11,h47,h48]
             ·obtain f24|f24|f24|f24:=f24
              ·linarith only[f24,g3,h42]
              ·obtain h49|h49:=lt_or_ge t 3
               ·linarith only[bad,f10,f13,f15,f18_1,f33,f3_1,f9,h40,h41,h42,h47,h49]
               ·linarith only[f18_1,f24,f6_1,h41,h49]
              ·linarith only[f24,h47]
              ·obtain h50|h50:=lt_or_ge x6 (-1)
               ·linarith only[f31_1,f33,f34,g11_1,h40,h46,h50]
               ·linarith only[bad,f10,f13,f15,f18_1,f24,f3_1,g7,h41,h42,h47,h50]
            ·linarith only[bad,f10,f15,f16,f18_1,f34_1,f3_1,f6_1,f9,g11,g5,h41,h42,h45,h46]
         ·obtain h51|h51:=lt_or_ge t 3
          ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
           ·linarith only[bad,f10,f13,f15,f19,f19_1,f20,f3_1,f9,g3_1,h41]
           ·linarith only[f13,f19_1,f6,h41,h51]
          ·obtain h52|h52:=lt_or_ge x4 0
           ·linarith only[bad,f10,f12_1,f14,f15,f18_1,f20,f4_1,f9,h41,h52]
           ·obtain h53|h53:=lt_or_ge x7 2
            ·linarith only[f32_1,h51,h53]
            ·obtain f24|f24|f24|f24:=f24
             ·linarith only[f24,h41]
             ·linarith only[bad,f10,f16,f18_1,f20,f24,f32,f4_1,f6_1,f9,g5,h52,h53]
             ·linarith only[bad,f10,f15,f18_1,f24,f32,f4_1,f6_1,f9,g5,h41,h52,h53]
             ·obtain h54|h54:=lt_or_ge x3 3
              ·linarith only[bad,f10,f11_1,f15,f18_1,f24,f32,f4_1,f6_1,g5,h41,h52,h53,h54]
              ·linarith only[bad,f10,f11,f16,f18_1,f20,f24,f31,f32,f4_1,f6_1,h12,h53,h54]
  ·obtain h55|h55:=lt_or_ge x6 (-4)
   ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
    ·linarith only[f14,f18,f19,f31_1,f7,h55]
    ·obtain f17|f17|f17:=f17
     ·obtain h56|h56:=lt_or_ge x3 4
      ·linarith only[f11_1,f14,f19_1,f31_1,f7,h55,h56]
      ·linarith only[f11,f17,h56]
     ·obtain h57|h57:=lt_or_ge x3 5
      ·linarith only[f11_1,f17,h57]
      ·obtain h58|h58:=lt_or_ge x5 3
       ·linarith only[f11,f30_1,h57,h58]
       ·obtain h59|h59:=lt_or_ge t 1
        ·obtain f25|⟨f25,f25_1⟩:=f25
         ·obtain h60|h60:=lt_or_ge ρ 5
          ·linarith only[f19_1,f20,f30,f6,h58,h59,h60]
          ·obtain h61|h61:=lt_or_ge x4 3
           ·obtain h62|h62:=lt_or_ge x6 (-10)
            ·linarith only[f12_1,f19_1,f20,f25,f31_1,f6,h59,h61,h62]
            ·obtain h63|h63:=lt_or_ge x3 7
             ·obtain h64|h64:=lt_or_ge x8 (-4)
              ·linarith only[f11_1,f13,f19_1,f33_1,f6,f7,h60,h63,h64]
              ·linarith only[f12_1,f13,f30,f33,f6,h58,h59,h61,h64]
             ·linarith only[f11,f12_1,f13,f31,f6,h59,h61,h62,h63]
           ·obtain h65|h65:=lt_or_ge x11 2
            ·linarith only[bad,f10,f12,f13,f16,f18_1,f5,f7,f9,gC,h61,h65]
            ·obtain h66|h66:=lt_or_ge ρ 8
             ·linarith only[bad,f10,f13,f19_1,f25,f5,f6,f9,gC_1,h59,h65,h66]
             ·linarith only[bad,f10,f13,f16,f19_1,f25,f5,f6,f9,h59,h66]
         ·linarith only[f19_1,f25,f6,f7,h59]
        ·obtain f25|⟨f25,f25_1⟩:=f25
         ·obtain h67|h67:=lt_or_ge x7 1
          ·linarith only[f32_1,h59,h67]
          ·obtain f24|f24|f24|f24:=f24
           ·obtain h68|h68:=lt_or_ge x4 2
            ·linarith only[f12_1,f24,f25,f30,h58,h68]
            ·obtain h69|h69:=lt_or_ge x10 (-2)
             ·linarith only[bad,f10,f16,f18_1,f24,f25,f32,f34,f5,f6_1,f9,g11_1,h67,h69]
             ·obtain h70|h70:=lt_or_ge x10 (-1)
              ·obtain h71|h71:=lt_or_ge ρ 5
               ·linarith only[f24,f25,f30,h58,h71]
               ·linarith only[bad,f10,f16,f18_1,f24,f25,f32,f5,f6_1,f9,h67,h71]
              ·linarith only[bad,f10,f16,f18_1,f24,f25,f30,f34_1,f5,f6_1,f9,g11,h58,h70]
           ·obtain h72|h72:=lt_or_ge x8 (-3)
            ·obtain h73|h73:=lt_or_ge x3 7
             ·linarith only[f11_1,f19_1,f20,f24,f32,f33_1,f6_1,h67,h72,h73]
             ·obtain h74|h74:=lt_or_ge x5 4
              ·linarith only[f11,f30_1,h73,h74]
              ·linarith only[bad,f10,f16,f18_1,f20,f24,f30,f32,f4_1,f6_1,f9,h67,h74]
            ·linarith only[bad,f10,f13,f16,f18_1,f20,f30,f33,f4_1,f6_1,f9,h58,h72]
           ·linarith only[f17,f24]
           ·obtain h75|h75:=lt_or_ge x2 1
            ·obtain h76|h76:=lt_or_ge x4 2
             ·linarith only[f12_1,f25,f30,g3_1,h58,h75,h76]
             ·obtain h77|h77:=lt_or_ge x10 (-2)
              ·linarith only[bad,f10,f16,f18_1,f24,f25,f32,f34,f4_1,f6_1,g11_1,g3_1,h67,h75,h77]
              ·obtain h78|h78:=lt_or_ge ρ 5
               ·linarith only[f25,f30,g3_1,h58,h75,h78]
               ·linarith only[bad,f10,f16,f18_1,f24,f25,f32,f4_1,f6_1,g3_1,h67,h75,h78]
            ·obtain h79|h79:=lt_or_ge x8 (-3)
             ·obtain h80|h80:=lt_or_ge x3 7
              ·linarith only[f11_1,f19_1,f25,f32,f33_1,g3,h67,h75,h79,h80]
              ·obtain h81|h81:=lt_or_ge x5 4
               ·linarith only[f11,f30_1,h80,h81]
               ·linarith only[bad,f10,f16,f18_1,f20,f24,f30,f32,f3_1,f4_1,f6_1,h67,h75,h81]
             ·linarith only[bad,f10,f13,f16,f18_1,f20,f24,f30,f33,f4_1,f6_1,h58,h79]
         ·obtain f35|f35|f35|⟨f35,f35_1⟩:=f35
          ·obtain h82|h82:=lt_or_ge x4 2
           ·linarith only[bad,f10,f16,f18_1,f25,f30,f35,f4_1,f9,g5_1,h58,h82]
           ·obtain h83|h83:=lt_or_ge x10 (-2)
            ·linarith only[bad,f10,f16,f19_1,f25,f34,f35,f5,f6,f9,g11_1,h59,h83]
            ·obtain h84|h84:=lt_or_ge ρ 5
             ·obtain f24|f24|f24|f24:=f24
              ·linarith only[f24,f30,f35,h58,h84]
              ·linarith only[f24,f25,f7]
              ·linarith only[f17,f24]
              ·linarith only[bad,f10,f16,f18_1,f24,f25,f30,f35,f4_1,h58,h84]
             ·linarith only[bad,f10,f16,f18_1,f25,f34_1,f35,f5,f6_1,f9,g11,h83,h84]
          ·linarith only[f17,f35]
          ·linarith only[bad,f10,f14,f16,f18_1,f25,f30,f34_1,f35,f4_1,f6_1,f9,h58]
          ·obtain h85|h85:=lt_or_ge x10 (-1)
           ·obtain h86|h86:=lt_or_ge x6 (-9)
            ·linarith only[bad,f10,f14,f16,f19_1,f25,f31_1,f34,f35_1,f5,f6,f9,h85,h86]
            ·linarith only[f31,f34,f35_1,h59,h85,h86]
           ·linarith only[bad,f10,f14,f16,f18_1,f25,f30,f34_1,f4_1,f6_1,f9,g11,h58,h85]
     ·linarith only[bad,f10,f13,f17,f19_1,f20,f31_1,f4_1,f5,f9,h55]
   ·obtain h87|h87:=lt_or_ge x5 2
    ·obtain h88|h88:=lt_or_ge x6 (-2)
     ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
      ·linarith only[f14,f18,f19,f31_1,f7,h88]
      ·linarith only[f12,f19_1,f30_1,f31_1,f7,h11,h87,h88]
     ·obtain h89|h89:=lt_or_ge t 1
      ·obtain h90|h90:=lt_or_ge τ 4
       ·linarith only[bad,f10,f12,f13,f15,f18_1,f5,f7,f9,h11,h90]
       ·linarith only[bad,f10,f13,f15,f18_1,f31,f5,f6,f9,h88,h89,h90]
      ·obtain h91|h91:=lt_or_ge x7 1
       ·linarith only[f32_1,h89,h91]
       ·linarith only[bad,f10,f12,f15,f18_1,f30_1,f31,f32,f4_1,f6_1,f9,h11,h87,h88,h91]
    ·obtain f17|f17|f17:=f17
     ·linarith only[f17,f30,h87]
     ·linarith only[bad,f10,f12,f13,f16,f17,f18_1,f31,f4_1,f9,h11,h55]
     ·linarith only[bad,f10,f12,f13,f17,f18_1,f30,f31,f4_1,f9,h11,h55,h87]
 ·obtain f25|⟨f25,f25_1⟩:=f25
  ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
   ·obtain h92|h92:=lt_or_ge x4 0
    ·obtain h93|h93:=lt_or_ge x9 1
     ·linarith only[f12_1,f13,f18,f19,f25,f34,f6,h92,h93]
     ·obtain f21|f21:=f21
      ·linarith only[f19,f21]
      ·obtain h94|h94:=lt_or_ge x8 1
       ·linarith only[f33_1,f34_1,h93,h94]
       ·obtain h95|h95:=lt_or_ge x4 (-1)
        ·obtain h96|h96:=lt_or_ge x7 2
         ·linarith only[f12_1,f13,f18,f21,f32_1,f6,f8,h95,h96]
         ·obtain h97|h97:=lt_or_ge x10 2
          ·linarith only[f12_1,f18,f20,f32,f34,f6_1,f8,g11_1,h95,h96,h97]
          ·obtain h98|h98:=lt_or_ge x4 (-2)
           ·linarith only[bad,f10,f12_1,f13,f15,f19,f19_1,f21,f4_1,f9,h98]
           ·obtain h99|h99:=lt_or_ge x6 3
            ·linarith only[f12_1,f18,f20,f31_1,f32,f6_1,f8,h95,h96,h99]
            ·linarith only[bad,f10,f13,f15,f19_1,f31,f4_1,f8,f9,g5,h98,h99]
        ·obtain h100|h100:=lt_or_ge x2 2
         ·linarith only[bad,f10,f15,f19_1,f20,f3,f33,f4_1,f6_1,f8,f9,h100,h94]
         ·obtain h101|h101:=lt_or_ge x1 1
          ·linarith only[bad,f10,f13,f15,f19,f19_1,f33,f6_1,f9,g5,h101,h94,h95]
          ·linarith only[bad,f10,f13,f15,f19,f19_1,f3_1,f9,g5,h100,h101,h95]
    ·linarith only[bad,f10,f12,f13,f15,f19,f19_1,f5,f7,f9,h92]
   ·obtain h102|h102:=lt_or_ge x3 1
    ·linarith only[f11_1,f19,h102]
    ·linarith only[bad,f10,f11,f13,f15,f18_1,f20,f4_1,f5,f9,h102]
  ·linarith only[bad,f10,f15,f18_1,f20,f25,f25_1,f5,f7,f9]
 ·obtain f25|⟨f25,f25_1⟩:=f25
  ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
   ·obtain h103|h103:=lt_or_ge x4 0
    ·obtain h104|h104:=lt_or_ge x8 1
     ·linarith only[f12_1,f13,f18,f19,f25,f33_1,f6,h103,h104]
     ·obtain h105|h105:=lt_or_ge x2 2
      ·linarith only[bad,f10,f15,f19_1,f20,f33,f4_1,f6_1,f8,f9,g3_1,h104,h105]
      ·linarith only[bad,f10,f13,f15,f19_1,f20,f3_1,f4_1,f8,f9,h105]
    ·linarith only[bad,f10,f12,f13,f15,f19,f19_1,f5,f7,f9,h103]
   ·linarith only[bad,f10,f13,f15,f18_1,f19,f20,f4_1,f5,f9]
  ·linarith only[bad,f10,f15,f18_1,f20,f25,f25_1,f5,f7,f9]
theorem bpSfour3k1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (lev:3 ≤ l∧l ≤ 4) :
 0  ≤  291507*((8*a+20*ρ-8*τ))+1667944*(H)-21233*(y)-1667936*(τ)+2084921*(ucQ76 4 τ)+107903*(i)+426875*(m)-1906817*((a%2))+3725355:=by
 have hL:=bpLfour3k1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFfour1 s dv lev)
 linarith only[hL]
theorem bpLfour3k2 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 xA xC y ρ τ φ:ℤ) (hh:bpHfour2 H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 xA xC y ρ τ φ) :
 0 ≤ 1667944*H+2332056*a+107903*i+426875*m-1906817*x1-728414*xA+2084921*xC-21233*y+5830140*ρ-3999992*τ:=by
 obtain ⟨_,_,_,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,f14,f15,f16,f17,⟨f18,f18_1⟩,f19,f20,f21,f25,f26,⟨f34,f34_1⟩,⟨f35,f35_1⟩,⟨f36,f36_1⟩,⟨f37,f37_1⟩,_,_,f112,_,_,_,_,_,_,⟨g2,g2_1⟩,_,⟨_,g4_1⟩,_,_,_,_,_,⟨_,g10_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0 ≤ -1667944*H-2332056*a-107903*i-426875*m+1906817*x1+728414*xA-2084921*xC+21233*y-5830140*ρ+3999992*τ-1 := by clear * - bad0;omega
 obtain f20|f20|f20|f20:=f20
 ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
  ·obtain f21|f21:=f21
   ·linarith only[f20,f21]
   ·obtain h1|h1:=lt_or_ge t 1
    ·obtain ⟨f25,f25_1⟩|⟨f25,f25_1,f25_2⟩:=f25
     ·linarith only[bad,f10,f13,f15,f19_1,f20,f21,f25,f25_1,f5,f9]
     ·linarith only[f13,f18,f25,f6,h1]
    ·obtain h2|h2:=lt_or_ge x6 1
     ·linarith only[f36_1,h1,h2]
     ·obtain h3|h3:=lt_or_ge x9 2
      ·obtain h4|h4:=lt_or_ge x3 0
       ·obtain h5|h5:=lt_or_ge ρ (-1)
        ·linarith only[f112,f21,g10_1,h3,h5]
        ·linarith only[bad,f10,f15,f19_1,f20,f21,f26,f36,f4_1,f6_1,f9,h2,h5]
       ·linarith only[bad,f10,f12,f15,f19_1,f20,f26,f36,f4_1,f5,f6_1,f9,h2,h4]
      ·obtain h6|h6:=lt_or_ge t 3
       ·linarith only[bad,f10,f13,f15,f18,f20,f21,f26,f6,f9,g2,h3,h6]
       ·obtain h7|h7:=lt_or_ge x6 2
        ·linarith only[f36_1,h6,h7]
        ·obtain h8|h8:=lt_or_ge x9 4
         ·linarith only[bad,f10,f15,f19_1,f20,f21,f26,f36,f4_1,f6_1,f9,g2_1,h7,h8]
         ·obtain h9|h9:=lt_or_ge t 5
          ·linarith only[bad,f10,f13,f15,f18,f20,f21,f26,f6,f9,g2,h8,h9]
          ·linarith only[bad,f10,f13,f15,f19_1,f20,f21,f26,f4_1,f6_1,f9,h9]
  ·linarith only[f19,f20]
 ·obtain h10|h10:=lt_or_ge x6 1
  ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
   ·linarith only[bad,f10,f13,f15,f18,f19,f20,f26,f36_1,f5,f6,f9,h10]
   ·linarith only[f13,f19_1,f36_1,f6,f7,h10]
  ·obtain h11|h11:=lt_or_ge x3 1
   ·obtain h12|h12:=lt_or_ge x7 0
    ·linarith only[f12_1,f14,f18,f20,f37_1,f6,h11,h12]
    ·obtain h13|h13:=lt_or_ge τ 4
     ·obtain h14|h14:=lt_or_ge x2 2
      ·obtain h15|h15:=lt_or_ge x4 1
       ·linarith only[bad,f10,f15,f18_1,f20,f26,f34_1,f36,f4_1,f5,f6_1,f9,h10,h15]
       ·linarith only[f11_1,f34,h14,h15]
      ·linarith only[f11,h13,h14]
     ·obtain h16|h16:=lt_or_ge a 4
      ·obtain h17|h17:=lt_or_ge x5 (-1)
       ·obtain h18|h18:=lt_or_ge ρ 1
        ·linarith only[f14,h13,h16,h18]
        ·obtain h19|h19:=lt_or_ge xC 1
         ·linarith only[bad,f10,f16,f18_1,f26,f35_1,f37,f4_1,f6_1,f9,h12,h17,h18,h19]
         ·linarith only[bad,f10,f18_1,f26,f35_1,f37,f4_1,f6_1,f9,h12,h16,h17,h18,h19]
       ·linarith only[f12_1,f18_1,f35,h11,h13,h16,h17]
      ·obtain h20|h20:=lt_or_ge x9 2
       ·linarith only[g10_1,h16,h20]
       ·obtain h21|h21:=lt_or_ge x6 2
        ·linarith only[f12_1,f13,f36_1,f37,f6,h11,h12,h13,h21]
        ·obtain h22|h22:=lt_or_ge x7 1
         ·obtain h23|h23:=lt_or_ge xC 2
          ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
           ·linarith only[f19,h13]
           ·linarith only[bad,f10,f16,f19_1,f20,f26,f36,f37_1,f6_1,f9,g2,h20,h21,h22,h23]
          ·linarith only[bad,f10,f12_1,f18_1,f20,f26,f36,f37,f4_1,f6_1,f9,h11,h12,h21,h23]
         ·obtain h24|h24:=lt_or_ge H 1
          ·linarith only[bad,f10,f16,f18_1,f20,f26,f36,f4_1,f6_1,f9,h13,h21,h24]
          ·obtain h25|h25:=lt_or_ge a 7
           ·linarith only[bad,f10,f16,f18_1,f20,f26,f37,f4_1,f6_1,f9,h13,h22,h25]
           ·linarith only[bad,f10,f16,f18_1,f20,f26,f4_1,f9,h13,h24,h25]
   ·obtain h26|h26:=lt_or_ge x4 2
    ·obtain h27|h27:=lt_or_ge x7 0
     ·linarith only[bad,f10,f12,f15,f26,f34_1,f36,f37_1,f4,f5,f6_1,f9,h10,h11,h26,h27]
     ·linarith only[bad,f10,f12,f15,f18_1,f26,f34_1,f36,f37,f4_1,f6_1,f9,h10,h11,h26,h27]
    ·obtain f17|f17|f17:=f17
     ·linarith only[f17,f34,h26]
     ·obtain h28|h28:=lt_or_ge x2 5
      ·linarith only[f11_1,f17,h28]
      ·obtain h29|h29:=lt_or_ge x4 3
       ·linarith only[f11,f34_1,h28,h29]
       ·obtain h30|h30:=lt_or_ge ρ 5
        ·obtain h31|h31:=lt_or_ge x3 2
         ·linarith only[bad,f10,f14,f16,f18_1,f20,f26,f34,f4_1,f9,g4_1,h29,h31]
         ·obtain h32|h32:=lt_or_ge x5 (-8)
          ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
           ·linarith only[f17,f19]
           ·linarith only[bad,f10,f14,f16,f19_1,f20,f26,f35_1,f4_1,f9,h30,h32]
          ·obtain h33|h33:=lt_or_ge x6 2
           ·linarith only[f18,f20,f34,f36_1,f6,h29,h30,h33]
           ·linarith only[bad,f10,f12,f16,f18_1,f20,f26,f35,f36,f4_1,f6_1,f9,h31,h32,h33]
        ·obtain h34|h34:=lt_or_ge x3 3
         ·obtain h35|h35:=lt_or_ge x7 (-4)
          ·linarith only[f12_1,f14,f18,f20,f37_1,f6,h34,h35]
          ·obtain h36|h36:=lt_or_ge xC 10
           ·obtain h37|h37:=lt_or_ge x2 7
            ·linarith only[bad,f10,f11_1,f16,f18_1,f26,f36,f4_1,f5,f6_1,f9,h10,h30,h37]
            ·linarith only[f11,f16,h36,h37]
           ·linarith only[bad,f10,f12_1,f13,f18_1,f20,f26,f37,f4_1,f6_1,f9,h34,h35,h36]
         ·obtain h38|h38:=lt_or_ge x7 (-5)
          ·obtain h39|h39:=lt_or_ge ρ 7
           ·linarith only[f14,f18,f20,f37_1,f6,h38,h39]
           ·linarith only[bad,f10,f16,f18_1,f20,f26,f36,f4_1,f5,f6_1,f9,h10,h39]
          ·linarith only[bad,f10,f12,f16,f18_1,f20,f26,f36,f37,f4_1,f6_1,f9,h10,h34,h38]
     ·linarith only[bad,f10,f17,f18_1,f20,f26,f34,f36,f4_1,f5,f6_1,f9,h10,h26]
 ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
  ·obtain f21|f21:=f21
   ·linarith only[f19,f21]
   ·obtain h40|h40:=lt_or_ge t 1
    ·obtain ⟨f25,f25_1⟩|⟨f25,f25_1,f25_2⟩:=f25
     ·linarith only[bad,f10,f13,f15,f19,f19_1,f21,f25,f25_1,f5,f9]
     ·linarith only[f13,f18,f25,f6,h40]
    ·obtain h41|h41:=lt_or_ge x6 1
     ·linarith only[f36_1,h40,h41]
     ·obtain h42|h42:=lt_or_ge x9 2
      ·obtain h43|h43:=lt_or_ge x3 0
       ·obtain h44|h44:=lt_or_ge ρ (-1)
        ·linarith only[f112,f21,g10_1,h42,h44]
        ·linarith only[bad,f10,f15,f19,f19_1,f20,f26,f36,f4_1,f6_1,f9,h41,h44]
       ·linarith only[bad,f10,f12,f15,f19,f19_1,f26,f36,f4_1,f5,f6_1,f9,h41,h43]
      ·obtain h45|h45:=lt_or_ge t 3
       ·linarith only[bad,f10,f13,f15,f18,f19,f21,f26,f6,f9,g2,h42,h45]
       ·obtain h46|h46:=lt_or_ge x6 2
        ·linarith only[f36_1,h45,h46]
        ·obtain h47|h47:=lt_or_ge x9 4
         ·linarith only[bad,f10,f15,f19,f19_1,f21,f26,f36,f4_1,f6_1,f9,g2_1,h46,h47]
         ·obtain h48|h48:=lt_or_ge t 5
          ·linarith only[bad,f10,f13,f15,f18,f19,f21,f26,f6,f9,g2,h47,h48]
          ·linarith only[bad,f10,f13,f15,f19,f19_1,f21,f26,f4_1,f6_1,f9,h48]
  ·obtain h49|h49:=lt_or_ge x2 1
   ·linarith only[f11_1,f19,h49]
   ·linarith only[bad,f10,f11,f13,f15,f18_1,f20,f26,f4_1,f5,f9,h49]
 ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
  ·obtain f21|f21:=f21
   ·linarith only[f19,f21]
   ·obtain h50|h50:=lt_or_ge t 1
    ·obtain ⟨f25,f25_1⟩|⟨f25,f25_1,f25_2⟩:=f25
     ·linarith only[bad,f10,f13,f15,f19,f19_1,f21,f25,f25_1,f5,f9]
     ·linarith only[f13,f18,f25,f6,h50]
    ·obtain h51|h51:=lt_or_ge x6 1
     ·linarith only[f36_1,h50,h51]
     ·obtain h52|h52:=lt_or_ge x9 2
      ·linarith only[bad,f10,f112,f15,f19_1,f20,f26,f36,f4_1,f6_1,f9,g2_1,h51,h52]
      ·linarith only[bad,f10,f112,f13,f15,f19_1,f20,f26,f4_1,f9,g2,h52]
  ·linarith only[bad,f10,f13,f15,f18_1,f19,f20,f26,f4_1,f5,f9]
theorem bpSfour3k2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (lev:3 ≤ l∧l ≤ 4) :
 0  ≤  291507*((8*a+20*ρ-8*τ))+1667944*(H)-21233*(y)-1667936*(τ)+2084921*(ucQ76 4 τ)+107903*(i)+426875*(m)-1906817*((a%2))-728414*(if (1:ℤ) ≤ a then (1:ℤ) else 0)+0:=by
 have hL:=bpLfour3k2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFfour2 s dv lev)
 linarith only[hL]
theorem bpLfour3k3 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ:ℤ) (hh:bpHfour3 H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ) :
 0 ≤ 1667944*H+2332056*a+107903*i+426875*m-1906817*x1+2084921*xC-21233*y+5830140*ρ-3999992*τ-6071933:=by
 obtain ⟨⟨hrz,_⟩,_,_,_,_,⟨f6,f6_1⟩,f8,f9,f10,⟨f11,f11_1⟩,f13,f14,f15,f16,f17,⟨f18,f18_1⟩,f19,⟨f21,f21_1⟩,⟨f23,f23_1⟩,⟨f24,f24_1⟩,⟨f25,f25_1⟩,⟨f26,f26_1⟩,_,⟨_,f111_1⟩,_,_,_,_,⟨gC,gC_1⟩,⟨_,g1_1⟩,⟨g2,_⟩,_,_,_,⟨g6,_⟩,_,_,⟨_,g9_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0 ≤ -1667944*H-2332056*a-107903*i-426875*m+1906817*x1-2084921*xC+21233*y-5830140*ρ+3999992*τ+6071932 := by clear * - bad0;omega
 obtain h1|h1:=lt_or_ge x5 1
 ·linarith only[f13,f18,f21,f25_1,f6,h1]
 ·obtain h2|h2:=lt_or_ge x6 0
  ·obtain h3|h3:=lt_or_ge ρ 3
   ·linarith only[f14,f18,f21_1,f25,f26_1,h1,h2,h3]
   ·obtain h4|h4:=lt_or_ge x6 (-1)
    ·obtain f17|f17|f17:=f17
     ·linarith only[f14,f17,f18,f21,f25,f26_1,h1,h4]
     ·obtain h5|h5:=lt_or_ge x2 5
      ·linarith only[f11_1,f17,h5]
      ·obtain h6|h6:=lt_or_ge x3 3
       ·linarith only[f11,f23_1,h5,h6]
       ·obtain h7|h7:=lt_or_ge x4 (-8)
        ·obtain h8|h8:=lt_or_ge ρ 6
         ·linarith only[f14,f18,f21_1,f24_1,h7,h8]
         ·obtain h9|h9:=lt_or_ge x3 4
          ·linarith only[f18,f21,f23_1,f24_1,h7,h8,h9]
          ·obtain h10|h10:=lt_or_ge x7 2
           ·linarith only[f16,f23,gC,h10,h9]
           ·linarith only[bad,f10,f14,f16,f18_1,f21_1,f25,f6_1,f9,g2,g9_1,gC_1,h1,h10]
        ·linarith only[bad,f10,f16,f18_1,f21_1,f23,f24,f25,f6_1,f9,g2,g9_1,h1,h6,h7]
     ·linarith only[bad,f10,f14,f17,f18_1,f21_1,f25,f26_1,f6_1,f9,g2,g9_1,h1,h4]
    ·obtain h11|h11:=lt_or_ge xC 2
     ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
      ·linarith only[f18,f19,f21,f25,f26_1,h1,h2,h3]
      ·linarith only[f16,f19_1,f21,f25,f26_1,h1,h11,h2,h3]
     ·obtain h12|h12:=lt_or_ge τ 6
      ·linarith only[bad,f10,f111_1,f21,f9,g1_1,g2,g6,g9_1,h1,h11,h12,h2,h3,hrz]
      ·obtain h13|h13:=lt_or_ge x3 2
       ·linarith only[f23_1,h12,h13]
       ·linarith only[bad,f10,f14,f16,f18_1,f21_1,f23,f26,f6_1,f9,g2,g9_1,h13,h4]
  ·obtain h14|h14:=lt_or_ge ρ 2
   ·obtain h15|h15:=lt_or_ge x6 1
    ·linarith only[f14,f18,f21_1,f25,f26_1,h1,h14,h15]
    ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
     ·linarith only[bad,f10,f14,f15,f19_1,f21_1,f26,f6_1,f8,f9,g2,g9_1,h15]
     ·linarith only[bad,f10,f14,f15,f18_1,f19,f21_1,f26,f6_1,f9,g2,g9_1,h15]
   ·obtain h16|h16:=lt_or_ge x2 2
    ·linarith only[bad,f10,f11_1,f15,f18_1,f21,f25,f6_1,f9,g2,g9_1,h1,h14,h16]
    ·linarith only[bad,f10,f11,f16,f18_1,f21_1,f26,f6_1,f9,g2,g9_1,h14,h16,h2]
theorem bpSfour3k3 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (lev:3 ≤ l∧l ≤ 4) :
 0  ≤  291507*((8*a+20*ρ-8*τ))+1667944*(H)-21233*(y)-1667936*(τ)+2084921*(ucQ76 4 τ)+107903*(i)+426875*(m)-1906817*((a%2))-6071933:=by
 have hL:=bpLfour3k3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFfour3 s dv lev)
 linarith only[hL]
theorem bpLfour3k4 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 xC y ρ τ φ:ℤ) (hh:bpHfour4 H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 xC y ρ τ φ) :
 0 ≤ 1667944*H+2332056*a+107903*i+426875*m-1906817*x1+2084921*xC-21233*y+5830140*ρ-3999992*τ:=by
 obtain ⟨_,_,_,_,⟨f3,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,f14,f15,f16,f17,⟨f18,f18_1⟩,f19,_,_,f30,⟨f32,f32_1⟩,⟨f33,f33_1⟩,⟨f34,f34_1⟩,⟨f35,f35_1⟩,_,⟨f111,_⟩,_,_,_,⟨gdv,_⟩,⟨gC,gC_1⟩,_,⟨g2,_⟩,⟨g3,g3_1⟩,_,_,_,_,_,_,⟨g10,_⟩⟩:=hh
 by_contra! bad0
 have bad : 0 ≤ -1667944*H-2332056*a-107903*i-426875*m+1906817*x1-2084921*xC+21233*y-5830140*ρ+3999992*τ-1 := by clear * - bad0;omega
 obtain f30|f30|f30:=f30
 ·obtain h1|h1:=lt_or_ge t 1
  ·obtain h2|h2:=lt_or_ge x8 (-1)
   ·obtain h3|h3:=lt_or_ge x3 3
    ·linarith only[f11_1,f13,f14,f18,f35_1,f6,f7,h2,h3]
    ·obtain h4|h4:=lt_or_ge x5 2
     ·linarith only[f11,f32_1,h3,h4]
     ·obtain f17|f17|f17:=f17
      ·linarith only[f17,f32,h4]
      ·obtain h5|h5:=lt_or_ge x3 5
       ·linarith only[f11_1,f17,h5]
       ·obtain h6|h6:=lt_or_ge x5 3
        ·linarith only[f11,f32_1,h5,h6]
        ·obtain h7|h7:=lt_or_ge x4 3
         ·obtain h8|h8:=lt_or_ge x6 (-9)
          ·obtain h9|h9:=lt_or_ge xC 9
           ·linarith only[f14,f16,f18,f33_1,f7,h8,h9]
           ·obtain h10|h10:=lt_or_ge τ 13
            ·linarith only[f14,f18,f33_1,f7,h10,h8]
            ·linarith only[f12_1,f18,f30,f6,h1,h10,h7]
          ·linarith only[f12_1,f13,f32,f33,f6,h1,h6,h7,h8]
         ·obtain h11|h11:=lt_or_ge x3 8
          ·obtain h12|h12:=lt_or_ge x5 4
           ·linarith only[bad,f10,f12,f13,f16,f5,f6,f7,f9,gdv,h1,h12,h7]
           ·linarith only[f11_1,f32,h11,h12]
          ·obtain h13|h13:=lt_or_ge x9 2
           ·linarith only[f11,f16,gC,h11,h13]
           ·linarith only[bad,f10,f13,f14,f16,f18,f5,f6,f9,gC_1,h1,h13]
      ·linarith only[bad,f10,f13,f14,f17,f18,f32,f5,f6,f9,h1,h4]
   ·obtain h14|h14:=lt_or_ge x4 1
    ·obtain h15|h15:=lt_or_ge τ 3
     ·obtain h16|h16:=lt_or_ge x5 1
      ·linarith only[bad,f10,f13,f15,f18,f30,f5,f6,f9,gdv,h1,h16]
      ·linarith only[f32,h15,h16]
     ·linarith only[f12_1,f13,f35,f6,h1,h14,h15,h2]
    ·obtain h17|h17:=lt_or_ge x3 2
     ·linarith only[bad,f10,f11_1,f12,f13,f15,f5,f6,f7,f9,h1,h14,h17]
     ·linarith only[bad,f10,f11,f13,f16,f35,f5,f6,f7,f9,h1,h17,h2]
  ·obtain h18|h18:=lt_or_ge x7 1
   ·linarith only[f34_1,h1,h18]
   ·obtain f19|f19:=f19
    ·linarith only[bad,f10,f14,f15,f19,f30,f34,f4_1,f5,f6_1,f9,h18]
    ·obtain h19|h19:=lt_or_ge x2 1
     ·obtain h20|h20:=lt_or_ge x4 1
      ·obtain h21|h21:=lt_or_ge x6 (-2)
       ·linarith only[f12_1,f14,f18,f33_1,g3_1,h19,h20,h21]
       ·obtain h22|h22:=lt_or_ge x8 0
        ·linarith only[f33,f34,f35_1,h18,h21,h22]
        ·linarith only[bad,f10,f14,f15,f19,f3,f34,f35,f4_1,f6_1,f9,h18,h19,h22]
      ·obtain h23|h23:=lt_or_ge x5 2
       ·linarith only[bad,f10,f12,f15,f19,f32_1,f34,f4_1,f5,f6_1,f9,h18,h20,h23]
       ·obtain f17|f17|f17:=f17
        ·linarith only[f17,f32,h23]
        ·obtain h24|h24:=lt_or_ge x3 5
         ·linarith only[f11_1,f17,h24]
         ·obtain h25|h25:=lt_or_ge x5 3
          ·linarith only[f11,f32_1,h24,h25]
          ·obtain h26|h26:=lt_or_ge ρ 5
           ·linarith only[f14,f32,g3_1,h19,h25,h26]
           ·linarith only[bad,f10,f14,f16,f19,f34,f4_1,f6_1,f9,g3_1,h18,h19,h26]
        ·linarith only[bad,f10,f14,f17,f19,f32,f34,f4_1,f6_1,f9,g3_1,h18,h19,h23]
     ·obtain h27|h27:=lt_or_ge x8 0
      ·obtain h28|h28:=lt_or_ge x3 3
       ·linarith only[f11_1,f14,f18,f34,f35_1,g3,h18,h19,h27,h28]
       ·obtain h29|h29:=lt_or_ge x5 2
        ·linarith only[f11,f32_1,h28,h29]
        ·obtain f17|f17|f17:=f17
         ·linarith only[f17,f32,h29]
         ·obtain h30|h30:=lt_or_ge x3 5
          ·linarith only[f11_1,f17,h30]
          ·obtain h31|h31:=lt_or_ge x5 3
           ·linarith only[f11,f32_1,h30,h31]
           ·obtain h32|h32:=lt_or_ge x6 (-8)
            ·obtain h33|h33:=lt_or_ge xC 9
             ·linarith only[bad,f10,f16,f18,f30,f33_1,f3_1,f4,f9,h19,h32,h33]
             ·obtain h34|h34:=lt_or_ge x3 7
              ·linarith only[bad,f10,f11_1,f18,f30,f33_1,f3_1,f4,f9,h19,h32,h33,h34]
              ·obtain h35|h35:=lt_or_ge x5 4
               ·linarith only[f11,f32_1,h34,h35]
               ·linarith only[bad,f10,f16,f18,f30,f32,f34,f3_1,f4_1,f6_1,f9,h18,h19,h35]
            ·obtain h36|h36:=lt_or_ge x8 (-3)
             ·linarith only[f33,f34,f35_1,h18,h32,h36]
             ·linarith only[bad,f10,f13,f16,f19,f30,f32,f35,f4_1,f6_1,f9,h31,h36]
         ·linarith only[bad,f10,f17,f18,f30,f32,f34,f3_1,f4_1,f6_1,f9,h18,h19,h29]
      ·obtain h37|h37:=lt_or_ge t 3
       ·obtain h38|h38:=lt_or_ge x2 2
        ·obtain h39|h39:=lt_or_ge τ 3
         ·obtain h40|h40:=lt_or_ge x5 1
          ·linarith only[bad,f10,f15,f18,f30,f34,f3_1,f6_1,f9,g3_1,gdv,h18,h19,h40]
          ·linarith only[f32,h39,h40]
         ·linarith only[bad,f10,f15,f19,f35,f3_1,f6_1,f9,g3_1,h27,h37,h38,h39]
        ·obtain h41|h41:=lt_or_ge ρ 1
         ·linarith only[bad,f10,f111,f13,f15,f18,f30,f9,g2,h37,h38,h41]
         ·linarith only[bad,f10,f111,f13,f15,f19,f35,f9,g2,h27,h37,h38,h41]
       ·obtain h42|h42:=lt_or_ge x6 (-1)
        ·obtain h43|h43:=lt_or_ge x2 2
         ·linarith only[bad,f10,f14,f15,f19,f33_1,f35,f3_1,f6_1,f9,g3_1,h27,h42,h43]
         ·obtain h44|h44:=lt_or_ge xC 1
          ·linarith only[bad,f10,f16,f18,f30,f33_1,f3_1,f4,f9,h42,h43,h44]
          ·obtain h45|h45:=lt_or_ge x3 3
           ·linarith only[bad,f10,f11_1,f18,f30,f33_1,f3_1,f4,f9,h42,h43,h44,h45]
           ·linarith only[bad,f10,f11,f16,f19,f30,f33_1,f35,f4_1,f6_1,f9,h27,h42,h45]
        ·obtain h46|h46:=lt_or_ge x7 2
         ·linarith only[f34_1,h37,h46]
         ·obtain h47|h47:=lt_or_ge x2 3
          ·obtain h48|h48:=lt_or_ge x8 1
           ·linarith only[f33,f34,f35_1,h42,h46,h48]
           ·linarith only[bad,f10,f15,f19,f30,f34,f35,f4_1,f6_1,f9,g3_1,h46,h47,h48]
          ·linarith only[bad,f10,f15,f16,f18,f30,f34,f3_1,f4_1,f6_1,f9,h46,h47]
 ·obtain f19|f19:=f19
  ·obtain h49|h49:=lt_or_ge x7 1
   ·linarith only[bad,f10,f111,f13,f14,f15,f18,f19,f34_1,f5,f9,h49]
   ·obtain h50|h50:=lt_or_ge x4 0
    ·obtain h51|h51:=lt_or_ge x6 2
     ·linarith only[f12_1,f18,f30,f33_1,f34,f6_1,f8,h49,h50,h51]
     ·obtain h52|h52:=lt_or_ge x7 2
      ·linarith only[f12_1,f13,f33,f34_1,f6,f8,h50,h51,h52]
      ·obtain h53|h53:=lt_or_ge ρ (-2)
       ·obtain h54|h54:=lt_or_ge x4 (-1)
        ·obtain h55|h55:=lt_or_ge x2 4
         ·linarith only[f13,f18_1,f30,f8,g3_1,h53,h55]
         ·obtain h56|h56:=lt_or_ge x7 3
          ·linarith only[f13,f18,f30,f34_1,f6,f8,h53,h56]
          ·linarith only[bad,f10,f13,f15,f18_1,f30,f34,f4_1,f6_1,f8,f9,h56]
        ·linarith only[f12,h53,h54]
       ·linarith only[bad,f10,f15,f18_1,f19,f30,f34,f4_1,f6_1,f9,h52,h53]
    ·linarith only[bad,f10,f12,f15,f18_1,f19,f34,f4_1,f5,f6_1,f9,h49,h50]
  ·obtain h57|h57:=lt_or_ge t 1
   ·linarith only[bad,f10,f13,f14,f15,f18,f30,f5,f6,f9,h57]
   ·obtain h58|h58:=lt_or_ge x2 1
    ·linarith only[bad,f10,f15,f19,f30,f4_1,f6_1,f8,f9,g3_1,h57,h58]
    ·obtain h59|h59:=lt_or_ge t 2
     ·linarith only[bad,f10,f111,f13,f15,f18,f30,f3_1,f9,g10,gC,h58,h59]
     ·obtain h60|h60:=lt_or_ge x2 2
      ·linarith only[bad,f10,f15,f19,f30,f3_1,f6_1,f9,g10,g3_1,gC,h59,h60]
      ·obtain h61|h61:=lt_or_ge t 3
       ·linarith only[bad,f10,f111,f13,f15,f18,f30,f3_1,f9,g10,gC,h60,h61]
       ·obtain h62|h62:=lt_or_ge x2 3
        ·linarith only[bad,f10,f15,f19,f30,f3_1,f6_1,f9,g10,g3_1,gC,h61,h62]
        ·linarith only[bad,f10,f13,f15,f19,f30,f3_1,f4_1,f8,f9,h62]
 ·obtain f19|f19:=f19
  ·obtain h63|h63:=lt_or_ge x7 1
   ·linarith only[bad,f10,f111,f13,f14,f15,f18,f19,f34_1,f5,f9,h63]
   ·obtain h64|h64:=lt_or_ge x4 0
    ·obtain h65|h65:=lt_or_ge x6 2
     ·linarith only[f12_1,f30,f33_1,f8,h64,h65]
     ·linarith only[bad,f10,f13,f15,f18_1,f30,f33,f4_1,f8,f9,h65]
    ·linarith only[bad,f10,f12,f15,f18_1,f19,f34,f4_1,f5,f6_1,f9,h63,h64]
  ·obtain h66|h66:=lt_or_ge t 1
   ·linarith only[bad,f10,f13,f14,f15,f30,f5,f6,f9,g10,gC,h66]
   ·obtain h67|h67:=lt_or_ge x2 1
    ·linarith only[bad,f10,f15,f19,f3,f30,f4_1,f6_1,f9,g10,gC,h66,h67]
    ·linarith only[bad,f10,f13,f15,f19,f30,f3_1,f4_1,f9,g10,gC,h67]
theorem bpSfour3k4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (lev:3 ≤ l∧l ≤ 4) :
 0  ≤  291507*((8*a+20*ρ-8*τ))+1667944*(H)-21233*(y)-1667936*(τ)+2084921*(ucQ76 4 τ)+107903*(i)+426875*(m)-1906817*((a%2))+0:=by
 have hL:=bpLfour3k4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFfour4 s dv lev)
 linarith only[hL]
theorem bpCfour3 {h:ℤ} {l:ℕ} (level:h=4) (jl:3≤l∧l≤4):
 uik76 ⟨291507,1667944,0,-21233,-1667936,2084921,0⟩ bpRfour3 h l:=by
 subst h
 intro k a H ρ τ y t φ i m s dv
 have cap:=s.kind
 interval_cases k
 ·have v:=bpSfour3k0 s dv jl
  norm_num [bpRfour3,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=bpSfour3k1 s dv jl
  norm_num [bpRfour3,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=bpSfour3k2 s dv jl
  by_cases ap : (1:ℤ) ≤ a <;> norm_num [bpRfour3,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢ <;> linarith only[v]
 ·have v:=bpSfour3k3 s dv jl
  norm_num [bpRfour3,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=bpSfour3k4 s dv jl
  norm_num [bpRfour3,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
theorem bpEfour3 {W A R H Y₀ S U C B n0 n1 v den E i m:ℤ}
 (b:Bounds W A R H Y₀ S U C B) (uc:4*U≤W+n0+n1) (sc:S≤2097152+8*U)
 (paid:bpRfour3.total
  ((⟨291507,1667944,0,-21233,-1667936,2084921,0⟩:Mix).eval
   (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m):
  boostedPaid76 bpRfour3
   3999993 0 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold boostedPaid76
 simp only[bpRfour3,Rate.total, Mix.eval] at paid ⊢
 norm_num
 rcases ha with ha|ha <;> linarith only[hm,hu,hy,he,hc,hn,hb,ha,paid,uc,sc]
def bpRfour4 : Rate:=⟨6717445,3439292,393693,1274872,5679,728414,22467⟩
theorem bpLfour4k0 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 xC y ρ τ φ:ℤ) (hh:bpHfour0 H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 xC y ρ τ φ) :
 0 ≤ 1836160*H+2163840*a+5679*i+22467*m-1274872*x1+2114873*xC-28720*y+5770240*ρ-3999993*τ+6717445:=by
 obtain ⟨_,_,_,⟨_,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,f14,f15,f16,f17,⟨f18,f18_1⟩,f19,f20,f21,⟨f24,f24_1⟩,⟨f25,f25_1⟩,⟨f26,f26_1⟩,⟨f27,f27_1⟩,_,_,_,_,_,_,_,_,⟨g2,g2_1⟩,_,_,_,_,_,_,_,⟨g10,g10_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0 ≤ -1836160*H-2163840*a-5679*i-22467*m+1274872*x1-2114873*xC+28720*y-5770240*ρ+3999993*τ-6717446 := by clear * - bad0;omega
 obtain f20|f20|f20|f20:=f20
 ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
  ·obtain f21|f21:=f21
   ·linarith only[f20,f21]
   ·linarith only[bad,f10,f13,f14,f15,f19_1,f20,f21,f4_1,f9]
  ·linarith only[f19,f20]
 ·obtain h1|h1:=lt_or_ge t 1
  ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
   ·linarith only[bad,f10,f13,f15,f19,f19_1,f20,f4_1,f5,f9]
   ·obtain h2|h2:=lt_or_ge x3 1
    ·obtain h3|h3:=lt_or_ge x7 (-1)
     ·linarith only[f12_1,f14,f19_1,f20,f27_1,f6,h2,h3]
     ·obtain h4|h4:=lt_or_ge ρ 1
      ·obtain h5|h5:=lt_or_ge x7 0
       ·linarith only[f14,f19_1,f20,f27_1,f6,h4,h5]
       ·linarith only[f13,f19,f27,f6,h1,h4,h5]
      ·obtain h6|h6:=lt_or_ge x2 2
       ·linarith only[bad,f10,f11_1,f13,f15,f18_1,f5,f7,f9,h4,h6]
       ·linarith only[f11,f12_1,f13,f27,f6,h1,h2,h3,h6]
    ·obtain h7|h7:=lt_or_ge x7 (-2)
     ·obtain f17|f17|f17:=f17
      ·linarith only[f13,f14,f17,f19_1,f27_1,f6,f7,h7]
      ·obtain h8|h8:=lt_or_ge x2 5
       ·linarith only[f11_1,f17,h8]
       ·obtain h9|h9:=lt_or_ge x4 3
        ·linarith only[f11,f24_1,h8,h9]
        ·obtain h10|h10:=lt_or_ge x3 2
         ·linarith only[f12_1,f19_1,f20,f24,f6,h1,h10,h9]
         ·obtain h11|h11:=lt_or_ge x5 (-9)
          ·obtain h12|h12:=lt_or_ge ρ 5
           ·linarith only[f14,f19_1,f20,f25_1,f6,h1,h11,h12]
           ·obtain h13|h13:=lt_or_ge x3 3
            ·obtain h14|h14:=lt_or_ge x4 4
             ·linarith only[f19_1,f24_1,f25_1,f7,h11,h12,h14]
             ·linarith only[f12_1,f19_1,f20,f24,f6,h1,h13,h14]
            ·obtain h15|h15:=lt_or_ge x7 (-6)
             ·linarith only[bad,f10,f13,f14,f16,f19_1,f27_1,f5,f6,f9,h1,h15]
             ·linarith only[bad,f10,f12,f13,f16,f18_1,f27,f5,f6,f9,h1,h13,h15]
          ·linarith only[bad,f10,f13,f16,f18_1,f24,f25,f5,f6,f9,h1,h11,h9]
      ·linarith only[bad,f10,f13,f14,f17,f19_1,f27_1,f5,f6,f9,h1,h7]
     ·obtain h16|h16:=lt_or_ge xC 2
      ·obtain h17|h17:=lt_or_ge x2 3
       ·linarith only[bad,f10,f11_1,f12,f13,f15,f18_1,f5,f7,f9,h17,h2]
       ·linarith only[f11,f16,h16,h17]
      ·obtain h18|h18:=lt_or_ge τ 6
       ·linarith only[bad,f10,f12,f13,f18_1,f5,f7,f9,h16,h18,h2]
       ·linarith only[bad,f10,f13,f16,f18_1,f27,f5,f6,f9,h1,h18,h7]
  ·obtain h19|h19:=lt_or_ge x6 1
   ·linarith only[f26_1,h1,h19]
   ·obtain h20|h20:=lt_or_ge x9 1
    ·obtain h21|h21:=lt_or_ge ρ 1
     ·linarith only[bad,f10,f14,f15,f18_1,f26,f4_1,f6_1,f9,g2_1,h19,h20,h21]
     ·obtain h22|h22:=lt_or_ge x2 3
      ·linarith only[bad,f10,f11_1,f15,f18_1,f26,f4_1,f5,f6_1,f9,h19,h21,h22]
      ·obtain h23|h23:=lt_or_ge x4 2
       ·linarith only[f11,f24_1,h22,h23]
       ·linarith only[bad,f10,f14,f16,f18_1,f24,f26,f4_1,f6_1,f9,g2_1,h19,h20,h23]
    ·obtain h24|h24:=lt_or_ge x7 0
     ·obtain h25|h25:=lt_or_ge x3 1
      ·obtain h26|h26:=lt_or_ge xC 2
       ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
        ·linarith only[f14,f18,f19,f27_1,g10,h1,h20,h24]
        ·obtain h27|h27:=lt_or_ge x2 3
         ·linarith only[f11_1,f14,f19_1,f26,f27_1,g10,h19,h20,h24,h27]
         ·linarith only[f11,f16,h26,h27]
       ·obtain h28|h28:=lt_or_ge x4 2
        ·linarith only[f14,f18,f24_1,f26,f27_1,g10,h19,h20,h24,h28]
        ·linarith only[bad,f10,f12_1,f14,f16,f18_1,f20,f24,f4_1,f9,h25,h28]
      ·obtain f17|f17|f17:=f17
       ·linarith only[bad,f10,f12,f16,f17,f18_1,f26,f4_1,f6_1,f9,g2,h19,h20,h25]
       ·obtain h29|h29:=lt_or_ge x2 5
        ·linarith only[f11_1,f17,h29]
        ·obtain h30|h30:=lt_or_ge x4 3
         ·linarith only[f11,f24_1,h29,h30]
         ·linarith only[bad,f10,f16,f18_1,f20,f24,f26,f4_1,f6_1,f9,g2,h19,h20,h30]
       ·linarith only[bad,f10,f12,f17,f18_1,f20,f26,f4_1,f6_1,f9,g2,h19,h20,h25]
     ·obtain h31|h31:=lt_or_ge a 5
      ·obtain h32|h32:=lt_or_ge x9 2
       ·obtain h33|h33:=lt_or_ge x2 2
        ·linarith only[bad,f10,f11_1,f15,f18_1,f20,f26,f6_1,f9,g10_1,g2,h19,h20,h33]
        ·linarith only[bad,f10,f11,f14,f16,f18_1,f27,f6_1,f9,g10_1,g2,h24,h32,h33]
       ·obtain h34|h34:=lt_or_ge τ 4
        ·linarith only[bad,f10,f13,f15,f18_1,f20,f9,g2,h31,h32,h34]
        ·linarith only[bad,f10,f16,f18_1,f20,f27,f6_1,f9,g2,h24,h31,h32,h34]
      ·obtain h35|h35:=lt_or_ge t 3
       ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
        ·linarith only[bad,f10,f13,f15,f19,f19_1,f20,f9,g10_1,g2,h31]
        ·linarith only[f13,f19_1,f6,h31,h35]
       ·obtain h36|h36:=lt_or_ge x6 2
        ·linarith only[f26_1,h35,h36]
        ·linarith only[bad,f10,f15,f16,f18_1,f20,f26,f4_1,f6_1,f9,h31,h36]
 ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
  ·obtain f21|f21:=f21
   ·linarith only[f19,f21]
   ·linarith only[bad,f10,f13,f14,f15,f19,f19_1,f21,f4_1,f9]
  ·linarith only[bad,f10,f13,f15,f18_1,f19,f20,f4_1,f5,f9]
 ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
  ·obtain f21|f21:=f21
   ·linarith only[f19,f21]
   ·linarith only[bad,f10,f13,f14,f15,f19,f19_1,f21,f4_1,f9]
  ·linarith only[bad,f10,f13,f15,f18_1,f19,f20,f4_1,f5,f9]
theorem bpSfour4k0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (lev:3 ≤ l∧l ≤ 4) :
 0  ≤  288512*((8*a+20*ρ-8*τ))+1836160*(H)-144256*(a)-28720*(y)-1691897*(τ)+2114873*(ucQ76 4 τ)+5679*(i)+22467*(m)-1274872*((a%2))+6717445:=by
 have hL:=bpLfour4k0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFfour0 s dv lev)
 linarith only[hL]
theorem bpLfour4k1 (H a i m t x0 x1 x10 x11 x2 x3 x4 x5 x6 x7 x8 x9 xC y ρ τ φ:ℤ) (hh:bpHfour1 H a i m t x0 x1 x10 x11 x2 x3 x4 x5 x6 x7 x8 x9 xC y ρ τ φ) :
 0 ≤ 1836160*H+2163840*a+5679*i+22467*m-1274872*x1+2114873*xC-28720*y+5770240*ρ-3999993*τ+3439292:=by
 obtain ⟨_,_,_,_,⟨f3,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,f14,f15,f16,f17,⟨f18,f18_1⟩,f19,f20,f21,f24,f25,⟨f30,f30_1⟩,⟨f31,f31_1⟩,⟨f32,f32_1⟩,⟨f33,f33_1⟩,⟨f34,f34_1⟩,f35,f36,_,⟨_,f111_1⟩,_,_,_,⟨gdv,_⟩,⟨gC,gC_1⟩,_,⟨g2,_⟩,⟨g3,g3_1⟩,_,⟨g5,g5_1⟩,_,⟨g7,_⟩,_,_,_,⟨g11,g11_1⟩,_⟩:=hh
 by_contra! bad0
 have bad : 0 ≤ -1836160*H-2163840*a-5679*i-22467*m+1274872*x1-2114873*xC+28720*y-5770240*ρ+3999993*τ-3439293 := by clear * - bad0;omega
 obtain f20|f20|f20|f20:=f20
 ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
  ·obtain f21|f21:=f21
   ·linarith only[f20,f21]
   ·obtain f25|⟨f25,f25_1⟩:=f25
    ·obtain h1|h1:=lt_or_ge x2 2
     ·obtain h2|h2:=lt_or_ge x7 1
      ·obtain h3|h3:=lt_or_ge x4 0
       ·linarith only[f12_1,f13,f18,f25,f32_1,f6,f8,h2,h3]
       ·linarith only[bad,f10,f12,f13,f15,f19_1,f20,f5,f7,f9,h3]
      ·linarith only[bad,f10,f15,f19_1,f20,f25,f3,f32,f4_1,f6_1,f9,h1,h2]
     ·obtain h4|h4:=lt_or_ge x6 2
      ·linarith only[f18,f20,f25,f31_1,g3,h1,h4]
      ·obtain h5|h5:=lt_or_ge x9 4
       ·linarith only[bad,f10,f13,f15,f19_1,f31,f34,f4_1,f6,f8,f9,h4,h5]
       ·obtain h6|h6:=lt_or_ge x2 4
        ·linarith only[bad,f10,f15,f19_1,f31,f34_1,f4_1,f6_1,f8,f9,g3_1,h4,h5,h6]
        ·obtain h7|h7:=lt_or_ge x10 2
         ·linarith only[f13,f18,f6,g11_1,g3,h5,h6,h7]
         ·obtain h8|h8:=lt_or_ge x6 3
          ·linarith only[f18,f20,f21,f31_1,g3,h6,h8]
          ·obtain h9|h9:=lt_or_ge x2 5
           ·linarith only[bad,f10,f13,f15,f19_1,f31,f3_1,f8,f9,g3_1,h8,h9]
           ·obtain h10|h10:=lt_or_ge x7 3
            ·linarith only[f13,f18,f32_1,f6,g3,h10,h9]
            ·obtain h11|h11:=lt_or_ge x8 4
             ·linarith only[bad,f10,f15,f18,f20,f21,f32,f33_1,f3_1,f6_1,f9,h10,h11,h9]
             ·obtain h12|h12:=lt_or_ge x7 4
              ·linarith only[bad,f10,f13,f15,f19_1,f32_1,f33,f4_1,f6,f8,f9,h11,h12]
              ·obtain h13|h13:=lt_or_ge ρ (-6)
               ·obtain h14|h14:=lt_or_ge x4 (-3)
                ·obtain h15|h15:=lt_or_ge a 19
                 ·linarith only[f21,f8,h13,h15]
                 ·obtain h16|h16:=lt_or_ge x7 5
                  ·linarith only[f13,f18,f32_1,f6,h15,h16]
                  ·linarith only[bad,f10,f13,f15,f19_1,f20,f21,f32,f4_1,f6_1,f9,h16]
                ·linarith only[f12,h13,h14]
               ·linarith only[bad,f10,f15,f19_1,f20,f21,f32,f4_1,f6_1,f9,h12,h13]
    ·linarith only[f20,f25_1]
  ·linarith only[f19,f20]
 ·obtain h17|h17:=lt_or_ge x4 1
  ·obtain h18|h18:=lt_or_ge x6 (-2)
   ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
    ·linarith only[f14,f18,f19,f31_1,f7,h18]
    ·obtain f25|⟨f25,f25_1⟩:=f25
     ·obtain h19|h19:=lt_or_ge x7 1
      ·linarith only[f12_1,f19_1,f20,f25,f31_1,f32_1,f6,h17,h18,h19]
      ·obtain f24|f24|f24|f24:=f24
       ·linarith only[f12_1,f19_1,f24,f25,f31_1,h17,h18]
       ·obtain h20|h20:=lt_or_ge xC 2
        ·linarith only[f16,f19_1,f20,f24,f31_1,f32,f6_1,h18,h19,h20]
        ·obtain h21|h21:=lt_or_ge τ 6
         ·linarith only[f19_1,f20,f24,f31_1,f32,f6_1,h18,h19,h21]
         ·obtain h22|h22:=lt_or_ge x5 2
          ·linarith only[f30_1,h21,h22]
          ·linarith only[bad,f10,f12_1,f16,f18_1,f20,f24,f30,f4_1,f9,h17,h22]
       ·linarith only[f19_1,f24,f25,f31_1,f7,h18]
       ·obtain h23|h23:=lt_or_ge x3 3
        ·linarith only[f11_1,f12_1,f19_1,f25,f31_1,h17,h18,h23]
        ·obtain h24|h24:=lt_or_ge x5 2
         ·linarith only[f11,f30_1,h23,h24]
         ·linarith only[bad,f10,f12_1,f16,f18_1,f20,f24,f25,f30,f4_1,h17,h24]
     ·obtain h25|h25:=lt_or_ge xC 1
      ·linarith only[f12_1,f14,f16,f19_1,f31_1,h17,h18,h25]
      ·obtain h26|h26:=lt_or_ge τ 5
       ·linarith only[f12_1,f14,f19_1,f31_1,h17,h18,h26]
       ·obtain f24|f24|f24|f24:=f24
        ·linarith only[f12_1,f14,f24,h17,h26]
        ·linarith only[f24,f25,f7]
        ·linarith only[f24,h26]
        ·obtain h27|h27:=lt_or_ge x3 3
         ·linarith only[f11_1,h26,h27]
         ·obtain h28|h28:=lt_or_ge x5 2
          ·linarith only[f11,f30_1,h27,h28]
          ·linarith only[bad,f10,f12_1,f14,f16,f18_1,f24,f25,f30,f4_1,h17,h28]
   ·obtain h29|h29:=lt_or_ge t 1
    ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
     ·obtain h30|h30:=lt_or_ge ρ 0
      ·linarith only[f18,f20,f6,f8,h29,h30]
      ·linarith only[bad,f10,f13,f15,f19,f19_1,f5,f7,f9,h30]
     ·obtain f25|⟨f25,f25_1⟩:=f25
      ·obtain h31|h31:=lt_or_ge x3 2
       ·obtain h32|h32:=lt_or_ge x5 1
        ·linarith only[f19,f30_1,h32]
        ·linarith only[f11_1,f30,h31,h32]
       ·linarith only[f11,f12_1,f13,f31,f6,h17,h18,h29,h31]
      ·linarith only[f19_1,f25,f6,f7,h29]
    ·obtain h33|h33:=lt_or_ge x2 1
     ·obtain f25|⟨f25,f25_1⟩:=f25
      ·obtain h34|h34:=lt_or_ge x7 1
       ·linarith only[f32_1,h29,h34]
       ·obtain h35|h35:=lt_or_ge x10 0
        ·linarith only[f31,f32,f34,g11_1,h18,h34,h35]
        ·obtain h36|h36:=lt_or_ge x8 0
         ·linarith only[f31,f32,f33_1,h18,h34,h36]
         ·linarith only[bad,f10,f15,f18_1,f25,f3,f32,f33,f4_1,f6_1,f9,h33,h34,h36]
      ·obtain h37|h37:=lt_or_ge x10 0
       ·linarith only[f31,f34,g11_1,h18,h29,h37]
       ·obtain h38|h38:=lt_or_ge x8 0
        ·linarith only[f31,f33_1,f34_1,g11,h18,h37,h38]
        ·obtain h39|h39:=lt_or_ge x4 0
         ·linarith only[f12_1,f14,f25_1,g3_1,h33,h39]
         ·obtain h40|h40:=lt_or_ge x10 1
          ·obtain h41|h41:=lt_or_ge x5 1
           ·linarith only[f25_1,f30_1,h41]
           ·linarith only[f12_1,f18_1,f30,f33,f34,g11_1,g3_1,h17,h33,h38,h40,h41]
          ·linarith only[bad,f10,f14,f15,f18_1,f34_1,f4_1,f6_1,f9,g11,g3_1,g5,h33,h39,h40]
     ·obtain h42|h42:=lt_or_ge t 2
      ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
       ·linarith only[bad,f10,f15,f19,f19_1,f20,f3_1,f4_1,f6_1,f9,h29,h33]
       ·obtain h43|h43:=lt_or_ge x7 1
        ·linarith only[f32_1,h29,h43]
        ·linarith only[f32,h42,h43]
      ·obtain h44|h44:=lt_or_ge x10 0
       ·linarith only[f31,f34,g11_1,h18,h42,h44]
       ·obtain h45|h45:=lt_or_ge x8 0
        ·linarith only[f31,f33_1,h18,h42,h45]
        ·obtain h46|h46:=lt_or_ge a 5
         ·obtain h47|h47:=lt_or_ge x2 2
          ·obtain h48|h48:=lt_or_ge x3 2
           ·obtain h49|h49:=lt_or_ge x5 1
            ·linarith only[bad,f10,f15,f18_1,f20,f3_1,f6_1,f9,g3_1,gdv,h33,h42,h49]
            ·linarith only[f11_1,f30,h48,h49]
           ·obtain f24|f24|f24|f24:=f24
            ·linarith only[f24,g3,h33]
            ·linarith only[f11,f12_1,f18_1,f24,f33,f6_1,g3_1,h17,h45,h47,h48]
            ·linarith only[f11,f24,h48]
            ·obtain f36|f36|f36|f36|f36|f36|f36|f36|f36:=f36
             ·linarith only[f12_1,f18_1,f31,f36,g3_1,h17,h18,h47]
             ·linarith only[f11,f36,h48]
             ·linarith only[f36,g3_1,h47]
             ·linarith only[bad,f10,f11,f16,f18_1,f24,f31,f33,f36,f6_1,g2,h18,h33,h45,h48]
             ·linarith only[bad,f10,f11,f16,f18_1,f24,f33,f36,f3_1,f6_1,g3_1,h45,h47,h48]
             ·linarith only[f11,f14,f36,g3_1,h47,h48]
             ·linarith only[bad,f10,f11,f16,f18_1,f24,f31,f36,f3_1,g3_1,h18,h47,h48]
             ·linarith only[bad,f10,f11,f16,f18_1,f24,f33,f36,f3_1,f6_1,g3_1,h45,h47,h48]
             ·linarith only[bad,f11,f16,f18_1,f24,f31,f33,f36,f3_1,f6_1,g3_1,h18,h45,h47,h48]
          ·obtain h50|h50:=lt_or_ge x4 0
           ·linarith only[bad,f10,f14,f15,f18_1,f20,f3_1,f9,g5_1,h46,h47,h50]
           ·obtain h51|h51:=lt_or_ge x10 1
            ·obtain h52|h52:=lt_or_ge τ 4
             ·obtain h53|h53:=lt_or_ge x3 2
              ·linarith only[bad,f10,f111_1,f11_1,f15,f34,f3_1,f4,f9,g11_1,g5,h42,h47,h50,h51,h53]
              ·linarith only[f11,h52,h53]
             ·obtain f24|f24|f24|f24:=f24
              ·linarith only[f24,g3,h47]
              ·obtain h54|h54:=lt_or_ge t 3
               ·linarith only[bad,f10,f13,f15,f18_1,f33,f3_1,f9,h45,h46,h47,h52,h54]
               ·linarith only[f18_1,f24,f6_1,h46,h54]
              ·linarith only[f24,h52]
              ·obtain h55|h55:=lt_or_ge x6 (-1)
               ·linarith only[f31_1,f33,f34,g11_1,h45,h51,h55]
               ·linarith only[bad,f10,f13,f15,f18_1,f24,f3_1,g7,h46,h47,h52,h55]
            ·linarith only[bad,f10,f15,f16,f18_1,f34_1,f3_1,f6_1,f9,g11,g5,h46,h47,h50,h51]
         ·obtain h56|h56:=lt_or_ge t 3
          ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
           ·linarith only[bad,f10,f13,f15,f19,f19_1,f20,f3_1,f9,g3_1,h46]
           ·linarith only[f13,f19_1,f6,h46,h56]
          ·obtain h57|h57:=lt_or_ge x4 0
           ·linarith only[bad,f10,f12_1,f14,f15,f18_1,f20,f4_1,f9,h46,h57]
           ·obtain h58|h58:=lt_or_ge x7 2
            ·linarith only[f32_1,h56,h58]
            ·obtain f24|f24|f24|f24:=f24
             ·linarith only[f24,h46]
             ·obtain h59|h59:=lt_or_ge x3 3
              ·linarith only[bad,f10,f11_1,f15,f18_1,f24,f32,f4_1,f6_1,f9,g5,h57,h58,h59]
              ·obtain h60|h60:=lt_or_ge x5 2
               ·linarith only[f11,f30_1,h59,h60]
               ·linarith only[bad,f10,f13,f16,f18_1,f20,f30,f31,f4_1,f9,h18,h60]
             ·linarith only[bad,f10,f15,f18_1,f24,f32,f4_1,f6_1,f9,g5,h46,h57,h58]
             ·obtain h61|h61:=lt_or_ge x3 3
              ·linarith only[bad,f10,f11_1,f15,f18_1,f24,f32,f4_1,f6_1,g5,h46,h57,h58,h61]
              ·obtain h62|h62:=lt_or_ge x5 2
               ·linarith only[f11,f30_1,h61,h62]
               ·linarith only[bad,f10,f13,f16,f18_1,f20,f24,f30,f31,f4_1,h18,h62]
  ·obtain h63|h63:=lt_or_ge x6 (-4)
   ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
    ·linarith only[f14,f18,f19,f31_1,f7,h63]
    ·obtain f17|f17|f17:=f17
     ·obtain h64|h64:=lt_or_ge x3 4
      ·linarith only[f11_1,f14,f19_1,f31_1,f7,h63,h64]
      ·linarith only[f11,f17,h64]
     ·obtain h65|h65:=lt_or_ge x3 5
      ·linarith only[f11_1,f17,h65]
      ·obtain h66|h66:=lt_or_ge x5 3
       ·linarith only[f11,f30_1,h65,h66]
       ·obtain h67|h67:=lt_or_ge t 1
        ·obtain f25|⟨f25,f25_1⟩:=f25
         ·obtain h68|h68:=lt_or_ge ρ 5
          ·linarith only[f19_1,f20,f30,f6,h66,h67,h68]
          ·obtain h69|h69:=lt_or_ge x4 3
           ·obtain h70|h70:=lt_or_ge x6 (-10)
            ·linarith only[f12_1,f19_1,f20,f25,f31_1,f6,h67,h69,h70]
            ·obtain h71|h71:=lt_or_ge x3 7
             ·obtain h72|h72:=lt_or_ge x8 (-4)
              ·linarith only[f11_1,f13,f19_1,f33_1,f6,f7,h68,h71,h72]
              ·linarith only[f12_1,f13,f30,f33,f6,h66,h67,h69,h72]
             ·linarith only[f11,f12_1,f13,f31,f6,h67,h69,h70,h71]
           ·obtain h73|h73:=lt_or_ge x11 2
            ·linarith only[bad,f10,f12,f13,f16,f18_1,f5,f7,f9,gC,h69,h73]
            ·obtain h74|h74:=lt_or_ge ρ 8
             ·linarith only[bad,f10,f13,f19_1,f25,f5,f6,f9,gC_1,h67,h73,h74]
             ·obtain h75|h75:=lt_or_ge x3 11
              ·linarith only[bad,f10,f11_1,f13,f18_1,f5,f7,f9,gC_1,h73,h74,h75]
              ·linarith only[bad,f10,f11,f13,f16,f19_1,f25,f5,f6,f9,h67,h75]
         ·linarith only[f19_1,f25,f6,f7,h67]
        ·obtain f25|⟨f25,f25_1⟩:=f25
         ·obtain h76|h76:=lt_or_ge x7 1
          ·linarith only[f32_1,h67,h76]
          ·obtain f24|f24|f24|f24:=f24
           ·linarith only[bad,f10,f16,f18_1,f24,f25,f30,f32,f5,f6_1,f9,h66,h76]
           ·obtain h77|h77:=lt_or_ge x8 (-3)
            ·obtain h78|h78:=lt_or_ge x3 7
             ·linarith only[f11_1,f19_1,f20,f24,f32,f33_1,f6_1,h76,h77,h78]
             ·obtain h79|h79:=lt_or_ge x5 4
              ·linarith only[f11,f30_1,h78,h79]
              ·linarith only[bad,f10,f16,f18_1,f20,f24,f30,f32,f4_1,f6_1,f9,h76,h79]
            ·obtain h80|h80:=lt_or_ge t 3
             ·linarith only[bad,f10,f13,f16,f18_1,f30,f33,f4_1,f6,f9,h66,h77,h80]
             ·linarith only[bad,f10,f16,f18_1,f20,f24,f30,f4_1,f6_1,f9,h66,h80]
           ·linarith only[f17,f24]
           ·obtain h81|h81:=lt_or_ge x2 1
            ·linarith only[bad,f10,f16,f18_1,f24,f25,f30,f32,f4_1,f6_1,g3_1,h66,h76,h81]
            ·obtain h82|h82:=lt_or_ge x8 (-3)
             ·obtain h83|h83:=lt_or_ge x3 7
              ·linarith only[f11_1,f19_1,f25,f32,f33_1,g3,h76,h81,h82,h83]
              ·obtain h84|h84:=lt_or_ge x5 4
               ·linarith only[f11,f30_1,h83,h84]
               ·linarith only[bad,f10,f16,f18_1,f20,f24,f30,f32,f3_1,f4_1,f6_1,h76,h81,h84]
             ·obtain h85|h85:=lt_or_ge t 3
              ·linarith only[bad,f10,f13,f16,f18_1,f24,f30,f33,f4_1,f6,h66,h82,h85]
              ·linarith only[bad,f10,f16,f18_1,f20,f24,f30,f33,f4_1,f6_1,h66,h82,h85]
         ·obtain f35|f35|f35|⟨f35,f35_1⟩:=f35
          ·obtain h86|h86:=lt_or_ge x7 1
           ·linarith only[f32_1,h67,h86]
           ·linarith only[bad,f10,f16,f18_1,f25,f30,f32,f35,f4_1,f6_1,f9,h66,h86]
          ·linarith only[f17,f35]
          ·linarith only[bad,f10,f14,f16,f18_1,f25,f30,f34_1,f35,f4_1,f6_1,f9,h66]
          ·obtain h87|h87:=lt_or_ge x7 1
           ·linarith only[f32_1,h67,h87]
           ·obtain h88|h88:=lt_or_ge x10 (-1)
            ·linarith only[bad,f10,f14,f16,f18_1,f25,f32,f34,f35_1,f4_1,f6_1,f9,h87,h88]
            ·linarith only[bad,f10,f14,f16,f18_1,f25,f30,f34_1,f4_1,f6_1,f9,g11,h66,h88]
     ·linarith only[bad,f10,f13,f17,f19_1,f20,f31_1,f4_1,f5,f9,h63]
   ·obtain h89|h89:=lt_or_ge x5 2
    ·obtain h90|h90:=lt_or_ge x6 (-2)
     ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
      ·linarith only[f14,f18,f19,f31_1,f7,h90]
      ·linarith only[f12,f19_1,f30_1,f31_1,f7,h17,h89,h90]
     ·obtain h91|h91:=lt_or_ge t 1
      ·obtain h92|h92:=lt_or_ge τ 4
       ·linarith only[bad,f10,f12,f13,f15,f18_1,f5,f7,f9,h17,h92]
       ·linarith only[bad,f10,f13,f15,f18_1,f31,f5,f6,f9,h90,h91,h92]
      ·obtain h93|h93:=lt_or_ge x7 1
       ·linarith only[f32_1,h91,h93]
       ·linarith only[bad,f10,f12,f15,f18_1,f30_1,f31,f32,f4_1,f6_1,f9,h17,h89,h90,h93]
    ·obtain f17|f17|f17:=f17
     ·linarith only[f17,f30,h89]
     ·linarith only[bad,f10,f12,f13,f16,f17,f18_1,f31,f4_1,f9,h17,h63]
     ·linarith only[bad,f10,f12,f13,f17,f18_1,f30,f31,f4_1,f9,h17,h63,h89]
 ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
  ·obtain f21|f21:=f21
   ·linarith only[f19,f21]
   ·obtain f25|⟨f25,f25_1⟩:=f25
    ·obtain h94|h94:=lt_or_ge x2 2
     ·obtain h95|h95:=lt_or_ge x7 1
      ·obtain h96|h96:=lt_or_ge x4 0
       ·linarith only[f12_1,f13,f18,f25,f32_1,f6,f8,h95,h96]
       ·linarith only[bad,f10,f12,f13,f15,f19,f19_1,f5,f7,f9,h96]
      ·linarith only[bad,f10,f15,f19_1,f20,f32,f4_1,f6_1,f8,f9,g3_1,h94,h95]
     ·obtain h97|h97:=lt_or_ge x6 2
      ·linarith only[f18,f19,f25,f31_1,g3,h94,h97]
      ·obtain h98|h98:=lt_or_ge x9 4
       ·linarith only[bad,f10,f13,f15,f19_1,f31,f34,f4_1,f6,f8,f9,h97,h98]
       ·obtain h99|h99:=lt_or_ge x2 4
        ·linarith only[bad,f10,f15,f19_1,f20,f3,f34_1,f4_1,f6_1,f8,f9,h98,h99]
        ·obtain h100|h100:=lt_or_ge x10 2
         ·linarith only[f13,f18,f6,g11_1,g3,h100,h98,h99]
         ·obtain h101|h101:=lt_or_ge x6 3
          ·linarith only[f18,f19,f21,f31_1,g3,h101,h99]
          ·obtain h102|h102:=lt_or_ge x2 5
           ·linarith only[bad,f10,f13,f15,f19_1,f31,f3_1,f8,f9,g3_1,h101,h102]
           ·obtain h103|h103:=lt_or_ge x7 3
            ·linarith only[f13,f18,f32_1,f6,g3,h102,h103]
            ·obtain h104|h104:=lt_or_ge x8 4
             ·linarith only[f18,f19,f20,f32,f33_1,f6_1,g3,h102,h103,h104]
             ·obtain h105|h105:=lt_or_ge x7 4
              ·linarith only[bad,f10,f13,f15,f19_1,f32_1,f33,f4_1,f6,f8,f9,h104,h105]
              ·obtain h106|h106:=lt_or_ge ρ (-6)
               ·obtain h107|h107:=lt_or_ge x4 (-3)
                ·obtain h108|h108:=lt_or_ge a 19
                 ·linarith only[f21,f8,h106,h108]
                 ·obtain h109|h109:=lt_or_ge x7 5
                  ·linarith only[f13,f18,f32_1,f6,h108,h109]
                  ·linarith only[bad,f10,f13,f15,f19,f19_1,f21,f32,f4_1,f6_1,f9,h109]
                ·linarith only[f12,h106,h107]
               ·linarith only[bad,f10,f15,f19,f19_1,f20,f32,f4_1,f6_1,f9,h105,h106]
    ·linarith only[f19,f25_1]
  ·obtain h110|h110:=lt_or_ge x3 1
   ·linarith only[f11_1,f19,h110]
   ·linarith only[bad,f10,f11,f13,f15,f18_1,f20,f4_1,f5,f9,h110]
 ·obtain f25|⟨f25,f25_1⟩:=f25
  ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
   ·obtain h111|h111:=lt_or_ge x8 1
    ·obtain h112|h112:=lt_or_ge ρ 0
     ·linarith only[f13,f18,f19,f25,f33_1,f6,h111,h112]
     ·linarith only[bad,f10,f13,f15,f19,f19_1,f5,f7,f9,h112]
    ·obtain h113|h113:=lt_or_ge x2 2
     ·linarith only[bad,f10,f15,f19_1,f20,f3,f33,f4_1,f6_1,f8,f9,h111,h113]
     ·obtain h114|h114:=lt_or_ge x6 2
      ·linarith only[f18,f20,f31_1,g3,h113,h114]
      ·linarith only[bad,f10,f13,f15,f19_1,f20,f31,f4_1,f8,f9,h114]
   ·linarith only[bad,f10,f13,f15,f18_1,f19,f20,f4_1,f5,f9]
  ·linarith only[bad,f10,f15,f18_1,f20,f25,f25_1,f5,f7,f9]
theorem bpSfour4k1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (lev:3 ≤ l∧l ≤ 4) :
 0  ≤  288512*((8*a+20*ρ-8*τ))+1836160*(H)-144256*(a)-28720*(y)-1691897*(τ)+2114873*(ucQ76 4 τ)+5679*(i)+22467*(m)-1274872*((a%2))+3439292:=by
 have hL:=bpLfour4k1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFfour1 s dv lev)
 linarith only[hL]
theorem bpLfour4k2 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 xA xC y ρ τ φ:ℤ) (hh:bpHfour2 H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 xA xC y ρ τ φ) :
 0 ≤ 1836160*H+2163840*a+5679*i+22467*m-1274872*x1-728414*xA+2114873*xC-28720*y+5770240*ρ-3999993*τ:=by
 obtain ⟨_,_,_,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,f14,f15,f16,f17,⟨f18,f18_1⟩,f19,f20,f21,f25,f26,⟨f34,f34_1⟩,⟨f35,f35_1⟩,⟨f36,f36_1⟩,⟨f37,f37_1⟩,_,_,f112,_,_,_,_,_,_,⟨g2,g2_1⟩,_,⟨_,g4_1⟩,_,_,_,_,_,⟨g10,g10_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0 ≤ -1836160*H-2163840*a-5679*i-22467*m+1274872*x1+728414*xA-2114873*xC+28720*y-5770240*ρ+3999993*τ-1 := by clear * - bad0;omega
 obtain f20|f20|f20|f20:=f20
 ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
  ·obtain f21|f21:=f21
   ·linarith only[f20,f21]
   ·obtain h1|h1:=lt_or_ge t 1
    ·obtain ⟨f25,f25_1⟩|⟨f25,f25_1,f25_2⟩:=f25
     ·linarith only[bad,f10,f13,f15,f19_1,f20,f21,f25,f25_1,f5,f9]
     ·linarith only[f13,f18,f25,f6,h1]
    ·obtain h2|h2:=lt_or_ge x6 1
     ·linarith only[f36_1,h1,h2]
     ·obtain h3|h3:=lt_or_ge x9 2
      ·linarith only[bad,f10,f15,f19_1,f20,f21,f26,f36,f4_1,f6_1,f9,g2_1,h2,h3]
      ·obtain h4|h4:=lt_or_ge t 3
       ·obtain h5|h5:=lt_or_ge ρ (-1)
        ·linarith only[f112,f13,f18,f21,f6,h4,h5]
        ·linarith only[bad,f10,f13,f15,f19_1,f20,f26,f9,g10,g2,h3,h5]
       ·obtain h6|h6:=lt_or_ge x6 2
        ·linarith only[f36_1,h4,h6]
        ·obtain h7|h7:=lt_or_ge x9 4
         ·linarith only[bad,f10,f15,f19_1,f20,f21,f26,f36,f4_1,f6_1,f9,g2_1,h6,h7]
         ·obtain h8|h8:=lt_or_ge t 5
          ·linarith only[bad,f10,f13,f15,f18,f20,f21,f26,f6,f9,g2,h7,h8]
          ·obtain h9|h9:=lt_or_ge x6 3
           ·linarith only[f36_1,h8,h9]
           ·obtain h10|h10:=lt_or_ge x9 6
            ·linarith only[bad,f10,f15,f19_1,f20,f21,f26,f36,f4_1,f6_1,f9,g2_1,h10,h9]
            ·obtain h11|h11:=lt_or_ge t 7
             ·linarith only[bad,f10,f13,f15,f18,f20,f21,f26,f6,f9,g2,h10,h11]
             ·linarith only[bad,f10,f13,f15,f19_1,f20,f21,f26,f4_1,f6_1,f9,h11]
  ·linarith only[f19,f20]
 ·obtain h12|h12:=lt_or_ge x6 1
  ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
   ·linarith only[bad,f10,f13,f15,f18,f19,f20,f26,f36_1,f5,f6,f9,h12]
   ·linarith only[f13,f19_1,f36_1,f6,f7,h12]
  ·obtain h13|h13:=lt_or_ge x3 1
   ·obtain h14|h14:=lt_or_ge x7 0
    ·linarith only[f12_1,f14,f18,f20,f37_1,f6,h13,h14]
    ·obtain h15|h15:=lt_or_ge τ 4
     ·obtain h16|h16:=lt_or_ge x2 2
      ·obtain h17|h17:=lt_or_ge x4 1
       ·linarith only[bad,f10,f15,f18_1,f20,f26,f34_1,f36,f4_1,f5,f6_1,f9,h12,h17]
       ·linarith only[f11_1,f34,h16,h17]
      ·linarith only[f11,h15,h16]
     ·obtain h18|h18:=lt_or_ge a 4
      ·obtain h19|h19:=lt_or_ge x5 (-1)
       ·obtain h20|h20:=lt_or_ge ρ 1
        ·linarith only[f14,h15,h18,h20]
        ·linarith only[bad,f10,f16,f18_1,f26,f35_1,f37,f4_1,f6_1,f9,h14,h18,h19,h20]
       ·linarith only[f12_1,f18_1,f35,h13,h15,h18,h19]
      ·obtain h21|h21:=lt_or_ge x9 2
       ·linarith only[g10_1,h18,h21]
       ·obtain h22|h22:=lt_or_ge x6 2
        ·linarith only[f12_1,f13,f36_1,f37,f6,h13,h14,h15,h22]
        ·obtain h23|h23:=lt_or_ge x7 1
         ·obtain h24|h24:=lt_or_ge xC 2
          ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
           ·linarith only[f19,h15]
           ·obtain h25|h25:=lt_or_ge x2 3
            ·linarith only[f11_1,f19_1,f20,f36,f37_1,f6,h18,h22,h23,h25]
            ·linarith only[f11,f16,h24,h25]
          ·linarith only[bad,f10,f12_1,f18_1,f20,f26,f36,f37,f4_1,f6_1,f9,h13,h14,h22,h24]
         ·obtain h26|h26:=lt_or_ge H 1
          ·obtain h27|h27:=lt_or_ge ρ 1
           ·linarith only[bad,f10,f16,f18_1,f20,f26,f4_1,f9,h15,h26,h27]
           ·linarith only[bad,f10,f13,f16,f18_1,f26,f36,f37,f4_1,f6_1,f9,h22,h23,h27]
          ·obtain h28|h28:=lt_or_ge a 7
           ·linarith only[bad,f10,f16,f18_1,f20,f26,f37,f4_1,f6_1,f9,h15,h23,h28]
           ·linarith only[bad,f10,f16,f18_1,f20,f26,f4_1,f9,h15,h26,h28]
   ·obtain h29|h29:=lt_or_ge x4 2
    ·obtain h30|h30:=lt_or_ge x7 0
     ·linarith only[bad,f10,f12,f15,f26,f34_1,f36,f37_1,f4,f5,f6_1,f9,h12,h13,h29,h30]
     ·linarith only[bad,f10,f12,f15,f18_1,f26,f34_1,f36,f37,f4_1,f6_1,f9,h12,h13,h29,h30]
    ·obtain f17|f17|f17:=f17
     ·linarith only[f17,f34,h29]
     ·obtain h31|h31:=lt_or_ge x2 5
      ·linarith only[f11_1,f17,h31]
      ·obtain h32|h32:=lt_or_ge x4 3
       ·linarith only[f11,f34_1,h31,h32]
       ·obtain h33|h33:=lt_or_ge ρ 5
        ·obtain h34|h34:=lt_or_ge x3 2
         ·linarith only[bad,f10,f14,f16,f18_1,f20,f26,f34,f4_1,f9,g4_1,h32,h34]
         ·obtain h35|h35:=lt_or_ge x5 (-8)
          ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
           ·linarith only[f17,f19]
           ·linarith only[bad,f10,f14,f16,f19_1,f20,f26,f35_1,f4_1,f9,h33,h35]
          ·linarith only[bad,f10,f16,f18_1,f20,f26,f34,f35,f4_1,f9,h32,h33,h35]
        ·obtain h36|h36:=lt_or_ge x3 3
         ·obtain h37|h37:=lt_or_ge x7 (-4)
          ·linarith only[f12_1,f14,f18,f20,f37_1,f6,h36,h37]
          ·obtain h38|h38:=lt_or_ge xC 10
           ·linarith only[bad,f10,f16,f18_1,f26,f36,f37,f4_1,f6_1,f9,h12,h33,h37,h38]
           ·linarith only[bad,f10,f12_1,f13,f18_1,f20,f26,f37,f4_1,f6_1,f9,h36,h37,h38]
         ·obtain h39|h39:=lt_or_ge x7 (-5)
          ·linarith only[bad,f10,f16,f18_1,f20,f26,f36,f37_1,f4_1,f5,f6_1,f9,h12,h39]
          ·linarith only[bad,f10,f12,f16,f18_1,f20,f26,f36,f37,f4_1,f6_1,f9,h12,h36,h39]
     ·linarith only[bad,f10,f17,f18_1,f20,f26,f34,f36,f4_1,f5,f6_1,f9,h12,h29]
 ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
  ·obtain f21|f21:=f21
   ·linarith only[f19,f21]
   ·obtain h40|h40:=lt_or_ge t 1
    ·obtain ⟨f25,f25_1⟩|⟨f25,f25_1,f25_2⟩:=f25
     ·linarith only[bad,f10,f13,f15,f19,f19_1,f21,f25,f25_1,f5,f9]
     ·linarith only[f13,f18,f25,f6,h40]
    ·obtain h41|h41:=lt_or_ge x6 1
     ·linarith only[f36_1,h40,h41]
     ·obtain h42|h42:=lt_or_ge x9 2
      ·linarith only[bad,f10,f15,f19,f19_1,f21,f26,f36,f4_1,f6_1,f9,g2_1,h41,h42]
      ·obtain h43|h43:=lt_or_ge t 3
       ·obtain h44|h44:=lt_or_ge ρ (-1)
        ·linarith only[f112,f13,f18,f21,f6,h43,h44]
        ·linarith only[bad,f10,f13,f15,f19,f19_1,f26,f9,g10,g2,h42,h44]
       ·obtain h45|h45:=lt_or_ge x6 2
        ·linarith only[f36_1,h43,h45]
        ·obtain h46|h46:=lt_or_ge x9 4
         ·linarith only[bad,f10,f15,f19,f19_1,f21,f26,f36,f4_1,f6_1,f9,g2_1,h45,h46]
         ·obtain h47|h47:=lt_or_ge t 5
          ·linarith only[bad,f10,f13,f15,f18,f19,f21,f26,f6,f9,g2,h46,h47]
          ·obtain h48|h48:=lt_or_ge x6 3
           ·linarith only[f36_1,h47,h48]
           ·obtain h49|h49:=lt_or_ge x9 6
            ·linarith only[bad,f10,f15,f19,f19_1,f21,f26,f36,f4_1,f6_1,f9,g2_1,h48,h49]
            ·obtain h50|h50:=lt_or_ge t 7
             ·linarith only[bad,f10,f13,f15,f18,f19,f21,f26,f6,f9,g2,h49,h50]
             ·linarith only[bad,f10,f13,f15,f19,f19_1,f21,f26,f4_1,f6_1,f9,h50]
  ·linarith only[bad,f10,f13,f15,f18_1,f19,f20,f26,f4_1,f5,f9]
 ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
  ·obtain f21|f21:=f21
   ·linarith only[f19,f21]
   ·obtain h51|h51:=lt_or_ge t 1
    ·obtain ⟨f25,f25_1⟩|⟨f25,f25_1,f25_2⟩:=f25
     ·linarith only[bad,f10,f13,f15,f19,f19_1,f21,f25,f25_1,f5,f9]
     ·linarith only[f13,f18,f25,f6,h51]
    ·obtain h52|h52:=lt_or_ge x6 1
     ·linarith only[f36_1,h51,h52]
     ·obtain h53|h53:=lt_or_ge x9 2
      ·linarith only[bad,f10,f112,f15,f19_1,f20,f26,f36,f4_1,f6_1,f9,g2_1,h52,h53]
      ·linarith only[bad,f10,f112,f13,f15,f19_1,f20,f26,f4_1,f9,g2,h53]
  ·linarith only[bad,f10,f13,f15,f18_1,f19,f20,f26,f4_1,f5,f9]
theorem bpSfour4k2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (lev:3 ≤ l∧l ≤ 4) :
 0  ≤  288512*((8*a+20*ρ-8*τ))+1836160*(H)-144256*(a)-28720*(y)-1691897*(τ)+2114873*(ucQ76 4 τ)+5679*(i)+22467*(m)-1274872*((a%2))-728414*(if (1:ℤ) ≤ a then (1:ℤ) else 0)+0:=by
 have hL:=bpLfour4k2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFfour2 s dv lev)
 linarith only[hL]
theorem bpLfour4k3 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ:ℤ) (hh:bpHfour3 H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ) :
 0 ≤ 1836160*H+2163840*a+5679*i+22467*m-1274872*x1+2114873*xC-28720*y+5770240*ρ-3999993*τ-393693:=by
 obtain ⟨_,_,_,_,_,⟨f6,f6_1⟩,_,f9,f10,_,f13,f14,f15,f16,_,⟨f18,f18_1⟩,_,⟨f21,f21_1⟩,_,_,⟨f25,f25_1⟩,⟨f26,f26_1⟩,_,_,_,_,_,_,_,_,⟨g2,_⟩,_,_,_,_,_,_,⟨_,g9_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0 ≤ -1836160*H-2163840*a-5679*i-22467*m+1274872*x1-2114873*xC+28720*y-5770240*ρ+3999993*τ+393692 := by clear * - bad0;omega
 obtain h1|h1:=lt_or_ge x5 1
 ·linarith only[f13,f18,f21,f25_1,f6,h1]
 ·obtain h2|h2:=lt_or_ge x6 0
  ·linarith only[bad,f10,f14,f16,f18_1,f21_1,f25,f26_1,f6_1,f9,g2,g9_1,h1,h2]
  ·linarith only[bad,f10,f14,f15,f18_1,f21_1,f25,f26,f6_1,f9,g2,g9_1,h1,h2]
theorem bpSfour4k3 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (lev:3 ≤ l∧l ≤ 4) :
 0  ≤  288512*((8*a+20*ρ-8*τ))+1836160*(H)-144256*(a)-28720*(y)-1691897*(τ)+2114873*(ucQ76 4 τ)+5679*(i)+22467*(m)-1274872*((a%2))-393693:=by
 have hL:=bpLfour4k3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFfour3 s dv lev)
 linarith only[hL]
theorem bpLfour4k4 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 xC y ρ τ φ:ℤ) (hh:bpHfour4 H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 xC y ρ τ φ) :
 0 ≤ 1836160*H+2163840*a+5679*i+22467*m-1274872*x1+2114873*xC-28720*y+5770240*ρ-3999993*τ:=by
 obtain ⟨_,_,_,_,⟨f3,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,f14,f15,f16,f17,⟨f18,f18_1⟩,f19,_,_,f30,⟨f32,f32_1⟩,⟨f33,f33_1⟩,⟨f34,f34_1⟩,⟨f35,f35_1⟩,_,⟨f111,_⟩,_,_,_,⟨gdv,_⟩,⟨gC,gC_1⟩,_,⟨g2,_⟩,⟨g3,g3_1⟩,_,⟨g5,_⟩,_,_,_,_,⟨g10,_⟩⟩:=hh
 by_contra! bad0
 have bad : 0 ≤ -1836160*H-2163840*a-5679*i-22467*m+1274872*x1-2114873*xC+28720*y-5770240*ρ+3999993*τ-1 := by clear * - bad0;omega
 obtain f30|f30|f30:=f30
 ·obtain h1|h1:=lt_or_ge t 1
  ·obtain h2|h2:=lt_or_ge x8 (-1)
   ·obtain h3|h3:=lt_or_ge x3 3
    ·linarith only[f11_1,f13,f14,f18,f35_1,f6,f7,h2,h3]
    ·obtain h4|h4:=lt_or_ge x5 2
     ·linarith only[f11,f32_1,h3,h4]
     ·obtain f17|f17|f17:=f17
      ·linarith only[f17,f32,h4]
      ·obtain h5|h5:=lt_or_ge x3 5
       ·linarith only[f11_1,f17,h5]
       ·obtain h6|h6:=lt_or_ge x5 3
        ·linarith only[f11,f32_1,h5,h6]
        ·obtain h7|h7:=lt_or_ge x4 3
         ·obtain h8|h8:=lt_or_ge x6 (-9)
          ·obtain h9|h9:=lt_or_ge xC 9
           ·linarith only[f14,f16,f18,f33_1,f7,h8,h9]
           ·obtain h10|h10:=lt_or_ge τ 13
            ·linarith only[f14,f18,f33_1,f7,h10,h8]
            ·linarith only[f12_1,f18,f30,f6,h1,h10,h7]
          ·linarith only[f12_1,f13,f32,f33,f6,h1,h6,h7,h8]
         ·obtain h11|h11:=lt_or_ge x3 8
          ·obtain h12|h12:=lt_or_ge x5 4
           ·linarith only[bad,f10,f12,f13,f16,f5,f6,f7,f9,gdv,h1,h12,h7]
           ·linarith only[f11_1,f32,h11,h12]
          ·obtain h13|h13:=lt_or_ge x9 2
           ·linarith only[f11,f16,gC,h11,h13]
           ·linarith only[bad,f10,f13,f14,f16,f18,f5,f6,f9,gC_1,h1,h13]
      ·linarith only[bad,f10,f13,f14,f17,f18,f32,f5,f6,f9,h1,h4]
   ·obtain h14|h14:=lt_or_ge x4 1
    ·obtain h15|h15:=lt_or_ge τ 3
     ·obtain h16|h16:=lt_or_ge x5 1
      ·linarith only[bad,f10,f13,f15,f18,f30,f5,f6,f9,gdv,h1,h16]
      ·linarith only[f32,h15,h16]
     ·linarith only[f12_1,f13,f35,f6,h1,h14,h15,h2]
    ·obtain h17|h17:=lt_or_ge x3 2
     ·linarith only[bad,f10,f11_1,f12,f13,f15,f5,f6,f7,f9,h1,h14,h17]
     ·linarith only[bad,f10,f11,f13,f16,f35,f5,f6,f7,f9,h1,h17,h2]
  ·obtain h18|h18:=lt_or_ge x7 1
   ·linarith only[f34_1,h1,h18]
   ·obtain h19|h19:=lt_or_ge x2 1
    ·obtain f19|f19:=f19
     ·linarith only[bad,f10,f14,f15,f19,f3,f30,f34,f4_1,f6_1,f9,h18,h19]
     ·obtain h20|h20:=lt_or_ge x4 1
      ·obtain h21|h21:=lt_or_ge x6 (-2)
       ·linarith only[f12_1,f14,f18,f33_1,g3_1,h19,h20,h21]
       ·obtain h22|h22:=lt_or_ge x8 0
        ·linarith only[f33,f34,f35_1,h18,h21,h22]
        ·linarith only[bad,f10,f14,f15,f19,f3,f34,f35,f4_1,f6_1,f9,h18,h19,h22]
      ·obtain h23|h23:=lt_or_ge x5 2
       ·linarith only[bad,f10,f12,f15,f19,f32_1,f34,f4_1,f5,f6_1,f9,h18,h20,h23]
       ·obtain f17|f17|f17:=f17
        ·linarith only[f17,f32,h23]
        ·obtain h24|h24:=lt_or_ge x3 5
         ·linarith only[f11_1,f17,h24]
         ·obtain h25|h25:=lt_or_ge x5 3
          ·linarith only[f11,f32_1,h24,h25]
          ·linarith only[bad,f10,f14,f16,f19,f32,f34,f4_1,f6_1,f9,g3_1,h18,h19,h25]
        ·linarith only[bad,f10,f14,f17,f19,f32,f34,f4_1,f6_1,f9,g3_1,h18,h19,h23]
    ·obtain h26|h26:=lt_or_ge x8 0
     ·obtain h27|h27:=lt_or_ge x3 3
      ·linarith only[f11_1,f14,f18,f34,f35_1,g3,h18,h19,h26,h27]
      ·obtain h28|h28:=lt_or_ge x5 2
       ·linarith only[f11,f32_1,h27,h28]
       ·obtain f17|f17|f17:=f17
        ·linarith only[f17,f32,h28]
        ·obtain h29|h29:=lt_or_ge x3 5
         ·linarith only[f11_1,f17,h29]
         ·obtain h30|h30:=lt_or_ge x5 3
          ·linarith only[f11,f32_1,h29,h30]
          ·obtain h31|h31:=lt_or_ge x6 (-8)
           ·obtain h32|h32:=lt_or_ge xC 9
            ·linarith only[bad,f10,f16,f18,f30,f33_1,f3_1,f4,f9,h19,h31,h32]
            ·obtain h33|h33:=lt_or_ge x3 7
             ·linarith only[bad,f10,f11_1,f18,f30,f33_1,f3_1,f4,f9,h19,h31,h32,h33]
             ·obtain h34|h34:=lt_or_ge x5 4
              ·linarith only[f11,f32_1,h33,h34]
              ·linarith only[bad,f10,f16,f18,f30,f32,f34,f3_1,f4_1,f6_1,f9,h18,h19,h34]
           ·obtain f19|f19:=f19
            ·linarith only[f17,f19]
            ·obtain h35|h35:=lt_or_ge x8 (-3)
             ·linarith only[f33,f34,f35_1,h18,h31,h35]
             ·linarith only[bad,f10,f13,f16,f19,f30,f32,f35,f4_1,f6_1,f9,h30,h35]
        ·linarith only[bad,f10,f17,f18,f30,f32,f34,f3_1,f4_1,f6_1,f9,h18,h19,h28]
     ·obtain f19|f19:=f19
      ·linarith only[bad,f10,f15,f18,f19,f30,f34,f3_1,f4_1,f6_1,f9,h18,h19]
      ·obtain h36|h36:=lt_or_ge t 3
       ·obtain h37|h37:=lt_or_ge x2 2
        ·obtain h38|h38:=lt_or_ge τ 3
         ·obtain h39|h39:=lt_or_ge x5 1
          ·linarith only[bad,f10,f15,f18,f30,f34,f3_1,f6_1,f9,g3_1,gdv,h18,h19,h39]
          ·linarith only[f32,h38,h39]
         ·linarith only[bad,f10,f15,f19,f35,f3_1,f6_1,f9,g3_1,h26,h36,h37,h38]
        ·obtain h40|h40:=lt_or_ge ρ 1
         ·linarith only[bad,f10,f111,f13,f15,f18,f30,f9,g2,h36,h37,h40]
         ·linarith only[bad,f10,f111,f13,f15,f19,f35,f9,g2,h26,h36,h37,h40]
       ·obtain h41|h41:=lt_or_ge x6 (-1)
        ·obtain h42|h42:=lt_or_ge x2 2
         ·linarith only[bad,f10,f14,f15,f19,f33_1,f35,f3_1,f6_1,f9,g3_1,h26,h41,h42]
         ·obtain h43|h43:=lt_or_ge xC 1
          ·linarith only[bad,f10,f16,f18,f30,f33_1,f3_1,f4,f9,h41,h42,h43]
          ·obtain h44|h44:=lt_or_ge x3 3
           ·linarith only[bad,f10,f11_1,f18,f30,f33_1,f3_1,f4,f9,h41,h42,h43,h44]
           ·linarith only[bad,f10,f11,f16,f19,f30,f33_1,f35,f4_1,f6_1,f9,h26,h41,h44]
        ·obtain h45|h45:=lt_or_ge x7 2
         ·linarith only[f34_1,h36,h45]
         ·obtain h46|h46:=lt_or_ge x2 3
          ·linarith only[bad,f10,f15,f19,f30,f33,f34,f4_1,f6_1,f9,g3_1,h41,h45,h46]
          ·obtain h47|h47:=lt_or_ge x6 0
           ·obtain h48|h48:=lt_or_ge x8 1
            ·linarith only[f33,f34,f35_1,h41,h45,h48]
            ·linarith only[bad,f10,f16,f18,f30,f33_1,f35,f3_1,f4_1,f6_1,f9,h46,h47,h48]
           ·linarith only[bad,f10,f13,f15,f19,f30,f33,f34,f4_1,f6_1,f9,h45,h47]
 ·obtain h49|h49:=lt_or_ge x4 0
  ·obtain h50|h50:=lt_or_ge x6 2
   ·obtain h51|h51:=lt_or_ge t 2
    ·linarith only[f12_1,f13,f18,f30,f6,f8,h49,h51]
    ·linarith only[f12_1,f18,f30,f33_1,f6_1,f8,h49,h50,h51]
   ·obtain h52|h52:=lt_or_ge x7 2
    ·linarith only[f12_1,f13,f33,f34_1,f6,f8,h49,h50,h52]
    ·obtain h53|h53:=lt_or_ge ρ (-2)
     ·obtain h54|h54:=lt_or_ge x4 (-1)
      ·obtain h55|h55:=lt_or_ge x2 4
       ·linarith only[f13,f18_1,f30,f8,g3_1,h53,h55]
       ·obtain h56|h56:=lt_or_ge x7 3
        ·linarith only[f13,f18,f30,f34_1,f6,f8,h53,h56]
        ·obtain h57|h57:=lt_or_ge x8 4
         ·linarith only[f18,f30,f34,f35_1,f6_1,f8,h53,h56,h57]
         ·obtain h58|h58:=lt_or_ge x7 4
          ·linarith only[f13,f34_1,f35,f6,f8,h53,h57,h58]
          ·obtain h59|h59:=lt_or_ge ρ (-5)
           ·linarith only[bad,f10,f13,f15,f18_1,f30,f4_1,f9,g10,gC,h59]
           ·linarith only[bad,f10,f13,f15,f18_1,f30,f34,f4_1,f6_1,f9,h58,h59]
      ·linarith only[f12,h53,h54]
     ·linarith only[bad,f10,f13,f15,f18_1,f30,f34,f4_1,f6_1,f9,h52,h53]
  ·obtain f19|f19:=f19
   ·obtain h60|h60:=lt_or_ge x6 1
    ·linarith only[bad,f10,f13,f15,f19,f33_1,f5,f7,f9,g5,h49,h60]
    ·linarith only[bad,f10,f12,f13,f15,f18_1,f33,f4_1,f8,f9,h49,h60]
   ·obtain h61|h61:=lt_or_ge t 1
    ·linarith only[bad,f10,f13,f14,f15,f18,f30,f5,f6,f9,h61]
    ·linarith only[bad,f10,f12,f13,f15,f19,f30,f4_1,f6_1,f9,h49,h61]
 ·obtain f19|f19:=f19
  ·obtain h62|h62:=lt_or_ge x7 1
   ·linarith only[bad,f10,f111,f13,f14,f15,f18,f19,f34_1,f5,f9,h62]
   ·obtain h63|h63:=lt_or_ge x4 0
    ·obtain h64|h64:=lt_or_ge x6 2
     ·linarith only[f12_1,f30,f33_1,f8,h63,h64]
     ·linarith only[bad,f10,f13,f15,f18_1,f30,f33,f4_1,f8,f9,h64]
    ·linarith only[bad,f10,f12,f15,f18_1,f19,f34,f4_1,f5,f6_1,f9,h62,h63]
  ·obtain h65|h65:=lt_or_ge t 1
   ·linarith only[bad,f10,f13,f14,f15,f30,f5,f6,f9,g10,gC,h65]
   ·linarith only[bad,f10,f13,f15,f19,f30,f4_1,f6_1,f9,g10,gC,h65]
theorem bpSfour4k4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (lev:3 ≤ l∧l ≤ 4) :
 0  ≤  288512*((8*a+20*ρ-8*τ))+1836160*(H)-144256*(a)-28720*(y)-1691897*(τ)+2114873*(ucQ76 4 τ)+5679*(i)+22467*(m)-1274872*((a%2))+0:=by
 have hL:=bpLfour4k4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFfour4 s dv lev)
 linarith only[hL]
theorem bpCfour4 {h:ℤ} {l:ℕ} (level:h=4) (jl:3≤l∧l≤4):
 uik76 ⟨288512,1836160,-144256,-28720,-1691897,2114873,0⟩ bpRfour4 h l:=by
 subst h
 intro k a H ρ τ y t φ i m s dv
 have cap:=s.kind
 interval_cases k
 ·have v:=bpSfour4k0 s dv jl
  norm_num [bpRfour4,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=bpSfour4k1 s dv jl
  norm_num [bpRfour4,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=bpSfour4k2 s dv jl
  by_cases ap : (1:ℤ) ≤ a <;> norm_num [bpRfour4,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢ <;> linarith only[v]
 ·have v:=bpSfour4k3 s dv jl
  norm_num [bpRfour4,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=bpSfour4k4 s dv jl
  norm_num [bpRfour4,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
theorem bpEfour4 {W A R H Y₀ S U C B n0 n1 v den E i m:ℤ}
 (b:Bounds W A R H Y₀ S U C B) (uc:4*U≤W+n0+n1) (sc:S≤2097152+8*U)
 (paid:bpRfour4.total
  ((⟨288512,1836160,-144256,-28720,-1691897,2114873,0⟩:Mix).eval
   (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m):
  boostedPaid76 bpRfour4
   3999990 0 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold boostedPaid76
 simp only[bpRfour4,Rate.total, Mix.eval] at paid ⊢
 norm_num
 rcases ha with ha|ha <;> linarith only[hm,hu,hy,he,hc,hn,hb,ha,paid,uc,sc]
-- BPROWS77 }
end ProximityPrize.SubmissionBinaryLower.ufn.J60
