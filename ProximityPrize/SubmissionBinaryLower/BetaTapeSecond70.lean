import ProximityPrize.SubmissionBinaryLower.TerminalCompanion6407
import ProximityPrize.SubmissionBinaryLower.BetaLocal0Step63
set_option Elab.async false
set_option linter.all false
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
 exact _go 120 (_B 6 (_B 3 (_B 1 (_L (a%2)) (_B 2 (_L (a)) (_L (t)))) (_B 4 (_L (H)) (_B 5 (_L (y)) (_L (τ))))) (_B 9 (_B 7 (_L (i)) (_B 8 (_L (m)) (_L (τ/2)))) (_B 11 (_B 10 (_L (ρ)) (_L (t/2))) (_B 12 (_L (φ)) (_L (((ucQ 2 τ)))))))) (_B 15 (_B 7 (_B 3 (_B 1 (_L (_le (_n 0) (_v 0))) (_B 2 (_L (_le (_n 0) (_s (_n 1) (_v 0)))) (_L (_le (_n 0) (_s (_v 1) (_v 0)))))) (_B 5 (_B 4 (_L (_le (_n 0) (_s (_s (_s (_m 2 (_v 2)) (_v 1)) (_v 3)) (_v 4)))) (_L (_le (_n 0) (_g (_s (_s (_s (_m 2 (_v 2)) (_v 1)) (_v 3)) (_v 4)))))) (_B 6 (_L (_le (_n 0) (_v 1))) (_L (_le (_n 0) (_v 5)))))) (_B 11 (_B 9 (_B 8 (_L (_le (_n 0) (_v 6))) (_L (_le (_n 0) (_v 7)))) (_B 10 (_L (_le (_n 0) (_s (_v 5) (_m 2 (_v 8))))) (_L (_le (_n 0) (_g (_s (_v 5) (_m 2 (_v 8)))))))) (_B 13 (_B 12 (_L (_le (_n 0) (_a (_v 3) (_n 1)))) (_L (_le (_n 0) (_a (_s (_a (_m 8 (_v 1)) (_m 20 (_v 9))) (_m 8 (_v 5))) (_n 12))))) (_B 14 (_L (_le (_n 0) (_v 4))) (_L (_le (_n 0) (_s (_n 1) (_v 4)))))))) (_B 23 (_B 19 (_B 17 (_B 16 (_L (_al (_bo (_le (_n 0) (_g (_v 5))) (_le (_n 0) (_g (_v 4)))) (_bo (_le (_n 0) (_s (_v 5) (_n 1))) (_le (_n 0) (_s (_v 4) (_n 1)))))) (_L (_al (_le (_n 0) (_s (_v 5) (_n 1))) (_le (_n 0) (_a (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 9))) (_m 8 (_v 5))) (_v 1)) (_n 13)))))) (_B 18 (_L (_al (_le (_n 0) (_g (_v 5))) (_al (_le (_n 0) (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 9))) (_m 8 (_v 5))) (_v 1))) (_le (_n 0) (_a (_a (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 9))) (_m 8 (_v 5))) (_m 4 (_v 1))) (_m 4 (_v 3))) (_n 16)))))) (_L (_le (_n 0) (_s (_v 2) (_m 2 (_v 10))))))) (_B 21 (_B 20 (_L (_le (_n 0) (_a (_s (_n 1) (_v 2)) (_m 2 (_v 10))))) (_L (_le (_n 0) (_s (_a (_v 11) (_v 2)) (_m 2 (_v 10)))))) (_B 22 (_L (_le (_n 0) (_a (_v 11) (_n 1)))) (_L (_al (_le (_n 0) (_g (_v 5))) (_al (_le (_n 0) (_s (_g (_v 2)) (_n 1))) (_al (_le (_n 0) (_s (_s (_s (_n 1) (_v 1)) (_v 9)) (_m 6 (_v 5)))) (_al (_le (_n 0) (_s (_g (_a (_a (_a (_m 4 (_v 1)) (_m 3 (_v 4))) (_m 4 (_v 9))) (_n 1))) (_n 1))) (_al (_le (_n 0) (_s (_g (_s (_a (_v 2) (_m 4 (_v 5))) (_v 4))) (_n 1))) (_al (_le (_n 0) (_s (_g (_a (_s (_a (_v 2) (_m 4 (_v 5))) (_v 4)) (_s (_a (_a (_v 1) (_v 4)) (_v 9)) (_m 2 (_v 5))))) (_n 1))) (_al (_le (_n 0) (_s (_a (_a (_v 1) (_v 4)) (_v 9)) (_m 2 (_v 5)))) (_al (_le (_n 0) (_s (_a (_a (_a (_m 2 (_v 11)) (_m 2 (_s (_a (_a (_v 1) (_v 4)) (_v 9)) (_m 2 (_v 5))))) (_m 2 (_v 2))) (_n 3)) (_a (_m 3 (_v 1)) (_n 1)))) (_al (_le (_n 0) (_s (_a (_a (_a (_m 2 (_v 11)) (_m 2 (_s (_a (_a (_v 1) (_v 4)) (_v 9)) (_m 2 (_v 5))))) (_m 2 (_v 2))) (_n 3)) (_a (_a (_a (_m 4 (_v 1)) (_m 3 (_v 4))) (_m 4 (_v 9))) (_n 1)))) (_al (_le (_n 0) (_s (_a (_a (_a (_v 11) (_s (_a (_a (_v 1) (_v 4)) (_v 9)) (_m 2 (_v 5)))) (_v 2)) (_n 1)) (_s (_a (_v 2) (_m 4 (_v 5))) (_v 4)))) (_al (_le (_n 0) (_s (_a (_a (_a (_v 11) (_s (_a (_a (_v 1) (_v 4)) (_v 9)) (_m 2 (_v 5)))) (_v 2)) (_n 1)) (_a (_s (_a (_v 2) (_m 4 (_v 5))) (_v 4)) (_s (_a (_a (_v 1) (_v 4)) (_v 9)) (_m 2 (_v 5)))))) (_le (_n 0) (_a (_v 11) (_s (_a (_a (_v 1) (_v 4)) (_v 9)) (_m 2 (_v 5)))))))))))))))))))) (_B 27 (_B 25 (_B 24 (_L (_al (_le (_n 0) (_g (_v 5))) (_al (_le (_n 0) (_a (_s (_a (_s (_a (_m 8 (_v 1)) (_m 20 (_v 9))) (_m 8 (_v 5))) (_m 4 (_v 3))) (_m 4 (_v 1))) (_n 16))) (_al (_le (_n 0) (_a (_s (_s (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 9))) (_m 8 (_v 5))) (_v 1)) (_m 16 (_v 5))) (_m 3 (_v 3))) (_n 13))) (_le (_n 0) (_a (_s (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 9))) (_m 8 (_v 5))) (_m 3 (_v 1))) (_m 32 (_v 5))) (_n 20))))))) (_L (_al (_le (_n 0) (_s (_n 3) (_v 5))) (_al (_le (_n 0) (_s (_v 5) (_n 5))) (_le (_n 0) (_s (_v 12) (_v 5))))))) (_B 26 (_L (_le (_n 0) (_s (_g (_n 1)) (_a (_s (_a (_a (_a (_s (_a (_a (_m 316136 (_s (_a (_m 8 (_v 1)) (_m 20 (_v 9))) (_m 8 (_v 5)))) (_m 1470912 (_v 3))) (_m 316136 (_v 4))) (_m 1468734 (_v 5))) (_m 1562000 (_v 11))) (_m 56791 (_v 6))) (_m 224671 (_v 7))) (_m 1003588 (_v 0))) (_n 6291243))))) (_L _0))) (_B 29 (_B 28 (_L _0) (_L _0)) (_B 30 (_L _0) (_L _0)))))) (_E (_v 10) (-1) (_V 6 0x41a010501030213010d010b) (_J 15 (_J 16 (_Z 15 16) (_E (_v 9) (-2) (_E (_v 2) 1 (_V 7 0x101d141c08060803080d010c080b) (_E (_v 10) 0 (_V 3 0x21e011d0113) (_V 11 0x134ba00e7b775c28704d2e80e103d41103810e2fc00e5426974039404d2e80e4059a4f838f119ed80e2c0db67c3880119))) (_V 12 0x2209cf039c5f56400e6806eeb838717d5900e107a82203822fab200e5038bf0039b6348940e3c0b5c3438c150df00e2c1b6cf83880219))) (_J 22 (_Z 15 22) (_J 22 (_V 5 0x10501030216011b010b) (_J 22 (_V 4 0xc051416800f010c) (_J 22 (_V 5 0xc0505160f1b080f010c) (_J 22 (_V 6 0x10501030216080f010e010b) (_J 22 (_V 7 0x16050a0314160a1b300f010c0a0b) (_J 22 (_E (_v 8) 0 (_V 3 0x21c010f010a) (_J 17 (_Z 15 17) (_J 17 (_J 23 (_Z 23 15) (_J 23 (_V 10 0xa6614038702df0cc012040a81551049604780b00125605c04039101b8c9c412380c8d76d048b447d930e5e9237403883019) (_J 23 (_V 10 0x1687d6038706389ba012040c0f440049609aec2801254062a65b4491010e22c0123827aebae448b447d930e5c059222604886819) (_V 10 0xa6614038702df0cc0120406397be049604780b00125717b68c391a6d3780e3810d5500048b0db2b70e5e9237403883019)))) (_V 11 0x205c040e73775c2870f50440e04607a2039617d5900e540e78b8391134ba00e381fe42038b102e020e240db67c3880119)))) (_J 22 (_J 17 (_Z 15 17) (_J 17 (_V 11 0xddd70a1c2fab203840d2a740e080897403810beac80e580e87503910fb9420e3c7bb5c038e0a86f80e2c0db67c3880119) (_V 11 0xddd70a1c2fab203840f50440e082fab203960171e90e443ee50838f1eed700e3808bfac38c04bf540e2c0db67c3880119))) (_J 22 (_V 11 0xddd70a1c2fab203840262280e0833b8703810beac80e58134ba039b22ca820e3c180ff038c0a86f80e2c0db67c3880119) (_J 22 (_J 17 (_Z 15 17) (_J 17 (_V 10 0x2d0fac387c713740e0581e880396d55e300e54e78b80391f8ed5a0e3e08f9e038e0123c6c0122cb2444c3880d19) (_V 10 0x3775c2870f50440e045f564039603933c0e45bc3e0838f2ad8380e383a6028c0824d00e2c0db67c3880119))) (_J 22 (_V 9 0xddd70a1c3d411038117d5900e5923b40838f1302a80e38134ba038c1671c00e2c0db67c3880119) (_J 17 (_Z 15 17) (_J 17 (_J 24 (_V 10 0x2d0fac387c713740e0581e880396d55e300e54e78b8039121c4580e38048f1b0048b88fb260e60b2444c3880d19) (_J 24 (_J 23 (_Z 23 15) (_J 23 (_V 10 0xa66143872df0cc0e051e02c03963a600a44e41fe038e18a8d00e2c2aac703972f2bc60e602923743880319) (_J 23 (_V 10 0x2d0fac387c713740e0581e880396d55e300e5487116038e01d16f60122ce78b80397031532da1260b2444c3880d19) (_V 10 0x1154cc3874c91540e0581e88039616b1b00e55216e6038e7038c00e2c4d2e803970293c2ca126044906c3880519)))) (_J 23 (_Z 23 15) (_J 23 (_V 10 0xa6614038702df0cc012040a81551049601d7b5bc125605c04039101b8c9c412380c8d76d048b447d930e5e9237403883019) (_J 23 (_V 10 0x1687d6038706389ba012040c0f440049606aaf1801254062a65b4491010e22c0123827aebae448b447d930e5c059222604886819) (_V 10 0xa6614038702df0cc0120406397be049602e9ac08125717b68c391a6d3780e3810d5500048b0db2b70e5e9237403883019)))))) (_V 10 0x3775c2873a600a083c579038117d5900e580e87503910fb9420e3c4c0aa038e07ea700e2c0db67c3880119)))))))))))))))) 26 ⟨⟨⟨⟨f4.1,⟨f4.2,f5⟩⟩,⟨⟨f6.1,f6.2⟩,⟨f7,f8⟩⟩⟩,⟨⟨⟨f9,f10⟩,⟨f11.1,f11.2⟩⟩,⟨⟨f13,f14⟩,⟨f19.1,f19.2⟩⟩⟩⟩,⟨⟨⟨⟨f20,f22⟩,⟨f23,f26.1⟩⟩,⟨⟨f26.2,f27⟩,⟨f28,f39⟩⟩⟩,⟨⟨⟨f116,f104⟩,⟨bad,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)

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
 exact _go 120 (_B 7 (_B 3 (_B 1 (_L (a%2)) (_B 2 (_L (a)) (_L (a/2)))) (_B 5 (_B 4 (_L (t)) (_L (H))) (_B 6 (_L (y)) (_L (τ))))) (_B 11 (_B 9 (_B 8 (_L (i)) (_L (m))) (_B 10 (_L (τ/2)) (_L (ρ)))) (_B 13 (_B 12 (_L (ρ/2)) (_L ((a+y+ρ-2*τ)/2))) (_B 14 (_L (t/2)) (_L (φ)))))) (_B 27 (_B 13 (_B 6 (_B 3 (_B 1 (_L (_le (_n 0) (_a (_s (_v 0) (_v 1)) (_m 2 (_v 2))))) (_B 2 (_L (_le (_n 0) (_g (_a (_s (_v 0) (_v 1)) (_m 2 (_v 2)))))) (_L (_le (_n 0) (_v 0))))) (_B 4 (_L (_le (_n 0) (_s (_n 1) (_v 0)))) (_B 5 (_L (_le (_n 0) (_s (_v 1) (_v 0)))) (_L (_le (_n 0) (_s (_s (_s (_m 2 (_v 3)) (_v 1)) (_v 4)) (_v 5))))))) (_B 9 (_B 7 (_L (_le (_n 0) (_g (_s (_s (_s (_m 2 (_v 3)) (_v 1)) (_v 4)) (_v 5))))) (_B 8 (_L (_le (_n 0) (_v 1))) (_L (_le (_n 0) (_v 6))))) (_B 11 (_B 10 (_L (_le (_n 0) (_v 7))) (_L (_le (_n 0) (_v 8)))) (_B 12 (_L (_le (_n 0) (_s (_v 6) (_m 2 (_v 9))))) (_L (_le (_n 0) (_g (_s (_v 6) (_m 2 (_v 9)))))))))) (_B 20 (_B 16 (_B 14 (_L (_le (_n 0) (_s (_v 10) (_m 2 (_v 11))))) (_B 15 (_L (_le (_n 0) (_a (_s (_n 1) (_v 10)) (_m 2 (_v 11))))) (_L (_le (_n 0) (_a (_v 4) (_n 1)))))) (_B 18 (_B 17 (_L (_le (_n 0) (_a (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_n 8)))) (_L (_le (_n 0) (_v 5)))) (_B 19 (_L (_le (_n 0) (_s (_n 1) (_v 5)))) (_L (_al (_bo (_le (_n 0) (_g (_v 6))) (_le (_n 0) (_g (_v 5)))) (_bo (_le (_n 0) (_s (_v 6) (_n 1))) (_le (_n 0) (_s (_v 5) (_n 1))))))))) (_B 23 (_B 21 (_L (_al (_le (_n 0) (_g (_v 6))) (_al (_le (_n 0) (_a (_s (_a (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_m 4 (_v 4))) (_m 4 (_v 1))) (_n 12))) (_al (_le (_n 0) (_a (_s (_s (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_v 1)) (_m 16 (_v 6))) (_m 3 (_v 4))) (_n 11))) (_le (_n 0) (_a (_s (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_m 3 (_v 1))) (_m 32 (_v 6))) (_n 15))))))) (_B 22 (_L (_al (_le (_n 0) (_g (_v 6))) (_al (_le (_n 0) (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_v 1))) (_le (_n 0) (_a (_a (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_m 4 (_v 1))) (_m 4 (_v 4))) (_n 12)))))) (_L (_al (_le (_n 0) (_a (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_v 1)) (_n 11))) (_le (_n 0) (_a (_a (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_m 4 (_v 1))) (_m 4 (_v 4))) (_n 12))))))) (_B 25 (_B 24 (_L (_al (_le (_n 0) (_a (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_n 7))) (_bo (_le (_n 0) (_s (_s (_v 4) (_v 1)) (_n 1))) (_le (_n 0) (_s (_v 6) (_n 1)))))) (_L (_al (_le (_n 0) (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_g (_n 3)))) (_al (_le (_n 0) (_s (_g (_n 5)) (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))))) (_al (_le (_n 0) (_s (_v 6) (_n 1))) (_al (_le (_n 0) (_s (_g (_n 1)) (_v 6))) (_al (_le (_n 0) (_s (_v 1) (_n 8))) (_al (_le (_n 0) (_s (_n 6) (_v 1))) (_le (_n 0) (_s (_v 4) (_n 5))))))))))) (_B 26 (_L (_le (_n 0) (_s (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))) (_m 2 (_v 12))))) (_L (_le (_n 0) (_g (_s (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))) (_m 2 (_v 12))))))))))) (_B 41 (_B 34 (_B 30 (_B 28 (_L (_le (_n 0) (_s (_v 3) (_m 2 (_v 13))))) (_B 29 (_L (_le (_n 0) (_a (_s (_n 1) (_v 3)) (_m 2 (_v 13))))) (_L (_le (_n 0) (_s (_a (_v 14) (_v 3)) (_m 2 (_v 13))))))) (_B 32 (_B 31 (_L (_le (_n 0) (_a (_v 14) (_n 1)))) (_L (_al (_le (_n 0) (_g (_v 6))) (_al (_le (_n 0) (_s (_g (_v 3)) (_n 1))) (_al (_le (_n 0) (_s (_s (_s (_n 1) (_v 1)) (_v 10)) (_m 6 (_v 6)))) (_al (_le (_n 0) (_s (_g (_a (_a (_a (_m 4 (_v 1)) (_m 3 (_v 5))) (_m 4 (_v 10))) (_n 1))) (_n 1))) (_al (_le (_n 0) (_s (_g (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5))) (_n 1))) (_al (_le (_n 0) (_s (_g (_a (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5)) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))))) (_n 1))) (_al (_le (_n 0) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6)))) (_al (_le (_n 0) (_s (_a (_a (_a (_m 2 (_v 14)) (_m 2 (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))))) (_m 2 (_v 3))) (_n 3)) (_a (_m 3 (_v 1)) (_n 1)))) (_al (_le (_n 0) (_s (_a (_a (_a (_m 2 (_v 14)) (_m 2 (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))))) (_m 2 (_v 3))) (_n 3)) (_a (_a (_a (_m 4 (_v 1)) (_m 3 (_v 5))) (_m 4 (_v 10))) (_n 1)))) (_al (_le (_n 0) (_s (_a (_a (_a (_v 14) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6)))) (_v 3)) (_n 1)) (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5)))) (_al (_le (_n 0) (_s (_a (_a (_a (_v 14) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6)))) (_v 3)) (_n 1)) (_a (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5)) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6)))))) (_le (_n 0) (_a (_v 14) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6)))))))))))))))))) (_B 33 (_L (_le (_n 0) (_s (_g (_n 1)) (_a (_s (_a (_a (_a (_s (_a (_a (_m 316136 (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6)))) (_m 1470912 (_v 4))) (_m 316136 (_v 5))) (_m 1468734 (_v 6))) (_m 1562000 (_v 14))) (_m 56791 (_v 7))) (_m 224671 (_v 8))) (_m 1003588 (_v 0))) (_n 3002490))))) (_L _0)))) (_B 37 (_B 35 (_L _0) (_B 36 (_L _0) (_L _0))) (_B 39 (_B 38 (_L _0) (_L _0)) (_B 40 (_L _0) (_L _0))))) (_B 48 (_B 44 (_B 42 (_L _0) (_B 43 (_L _0) (_L _0))) (_B 46 (_B 45 (_L _0) (_L _0)) (_B 47 (_L _0) (_L _0)))) (_B 51 (_B 49 (_L _0) (_B 50 (_L _0) (_L _0))) (_B 53 (_B 52 (_L _0) (_L _0)) (_B 54 (_L _0) (_L _0))))))) (_E (_v 3) (-1) (_V 5 0x221010701050111010f) (_J 19 (_E (_v 13) (-1) (_V 3 0x2230121011c) (_J 23 (_E (_v 10) (-1) (_E (_v 11) (-1) (_E (_v 14) (-1) (_E (_v 1) 1 (_V 4 0x827142408080117) (_E (_v 12) 0 (_V 6 0x28280c27141a011720131411) (_E (_s (_a (_m 2 (_v 1)) (_m 5 (_v 10))) (_m 2 (_v 6))) 0 (_E (_v 10) (-2) (_J 22 (_E (_v 3) 1 (_V 7 0x102b142a0808080501170811080f) (_E (_v 13) 0 (_V 3 0x22c012b011c) (_E (_s (_a (_m 2 (_v 1)) (_m 5 (_v 10))) (_m 2 (_v 6))) (-2) (_V 2 0x42d0117) (_E (_v 12) 1 (_V 6 0x102e0c2a081a011708130811) (_E (_v 11) (-2) (_J 24 (_E (_v 2) 3 (_V 7 0x1030282f0808080308000118140e) (_E (_v 3) 3 (_V 7 0x23102300105010201010111010f) (_E (_v 13) 1 (_V 3 0x2320131011c) (_E (_v 2) 4 (_V 13 0x150df00e98b38e003b359c7000ecb775c2891671c00e189708103832ce3800e7459c70038004d2e80e60467b603a216693e0e4c0db67c38a0120) (_E (_v 4) (-1) (_E (_v 2) 5 (_E (_v 10) (-5) (_V 6 0x143610350808080308000118) (_V 13 0x16b8680e9981e8803b6d53c0ad07a82203b35d1bf00ecb775c2891746fc0e18ba37e039d0f50440e0449d0503a23d007e0e4c0db67c38a0120)) (_V 5 0x4290235010201010116)) (_V 11 0x1671c00ed02697403b3ddd70a2429f57038317d5900e78134ba038104d2e80e5859a4f839304d2e80e440db67c38a0120)))))) (_J 24 (_V 2 0x42d0118) (_J 24 (_Z 19 24) (_J 24 (_Z 24 8) (_J 24 (_E (_v 2) 3 (_V 4 0x230010301000118) (_E (_v 13) 1 (_V 6 0x4310105021c01180111010f) (_E (_v 10) (-5) (_V 4 0x729053202080216) (_V 12 0x5437c03a63258200ec9671c003b1ddd70a2459c7003860f50440e0cb38e0039d024e800e58467b603a22a8c7e0e4c0db67c38a0120)))) (_J 24 (_V 5 0x282f080808180117140e) (_V 9 0xddd70a243d411038317d5900e7859c70039804d2e80e5c59a4f839304d2e80e440db67c38a0120))))))) (_V 12 0x1cf17003af4d2e800ebb775c289102e020e203d411038317d5900e789a5d0039921c4580e8859c70038f39e2e00e340db67c38a0120)))))) (_V 10 0xe071803aaddd70a2422082880f50440e0c5f564039e0204b00e5c1671c039604d2e80e440db67c38a0120)) (_V 11 0x4d2e800ea0e78b803aaddd70a2440b8083880f50440e0c5f564039e2697400e648711603a21671c00e3c0db67c38a0120)) (_V 9 0x134ba00ea7775c2890f50440e0c5f564039e16693e0e4c134ba03911671c00e3c0db67c38a0120)))) (_E (_v 1) 1 (_V 4 0x827142408080117) (_E (_v 3) 0 (_V 5 0x228012701050111010f) (_E (_v 2) 0 (_V 4 0x229012701030100) (_E (_v 12) 0 (_V 13 0x5be1980ea61aaa003a84780b00e9805e650a04aa0299850e250d5500386bcca140e68b7c33038117e9390e5c05c52f6849387ed8c0e4429237438a0320) (_E (_v 2) 1 (_V 12 0x5f56403a673c5c00eaf03d1003aaddd70a260fcf083884933240e0d81e88039939e2e00e016e9ce03a21671c00e3c0db67c38a0120) (_E (_v 3) 1 (_V 7 0x22c022b0105010201010111010f) (_J 22 (_E (_v 13) 0 (_V 3 0x22d012c011c) (_E (_v 1) 4 (_V 12 0x5f56403a625c2040eb8b38e003ac1ea0880eaf775c2891671c00e183d411038104d2e80e5c467b603a216693e0e4c0db67c38a0120) (_E (_v 12) 1 (_V 6 0x282f0c2e141a011720131411) (_E (_s (_a (_m 2 (_v 1)) (_m 5 (_v 10))) (_m 2 (_v 6))) (-1) (_J 24 (_V 2 0x4300118) (_J 24 (_V 6 0x282f200814190d180c161422) (_J 24 (_Z 19 24) (_J 24 (_Z 24 8) (_J 24 (_V 3 0x43001180116) (_J 24 (_V 11 0x17d5900e9b03d1003afddd70a260fcf083880f50440e0d81e88039939e2e00e616e9ce03a21671c00e3c0db67c38a0120) (_V 9 0x17d5900e9b775c2890f50440e0c59c70039804d2e80e5c59a4f839304d2e80e440db67c38a0120))))))) (_V 9 0x17d5900e984d2e803b0ddd70a243d411038316693e0e4c134ba03911671c00e3c0db67c38a0120))))) (_V 12 0xbeac803a60e42f80eb0f504403ab01bbae0e241c85f03861ea0880e04d53c2970970810e58b349f03930284540e441b6cf838a0220))))))))) (_V 3 0x2250124010d)) (_V 11 0x607a200e90b38e003a1ddd70a244096003871671c00e183d411038317d5900e78467b603a23d007e0e4c0db67c38a0120)) (_Z 19 36))) (_J 23 (_E (_v 9) 0 (_V 3 0x2230113010c) (_J 31 (_Z 19 31) (_J 31 (_Z 31 33) (_J 31 (_V 5 0x4002a30c07141f0117800b) (_J 31 (_V 6 0x10230c07051f01170f22080b) (_J 31 (_V 5 0x8230121011f0112040b) (_J 31 (_V 6 0x602314210c07141f0117300b) (_J 31 (_E (_v 3) 1 (_V 12 0x1cf17003a40107e784128f775c28939e2e00e1581e88039f0f50440e0c5f564039e21c4580e4941528038f83f3c20e2c0db67c38a0120) (_E (_v 13) 0 (_V 3 0x2250124011c) (_J 21 (_Z 19 21) (_J 21 (_E (_v 1) 3 (_V 13 0x5054a00e98beac803a5150df00e90041f9e104a3ddd70a2459c700386607a200e7c3d411038317d5900e75c863e039283f3c20e2c0db67c38a0120) (_E (_v 2) 1 (_V 4 0x227012601030100) (_J 20 (_Z 19 20) (_J 20 (_E (_v 3) 2 (_V 13 0x1ea0880129c0beac8004a50264816012a03775c03897394300e178071b039f017d59001277d4110038141f9e10e507d66f0392d2c8ac0e3cdb67c038a1020) (_E (_v 12) 0 (_E (_v 3) 3 (_E (_v 10) (-1) (_V 8 0x102b062a08290305041a01150722030f) (_V 11 0x41f9e10eac40b8083a8ddd70a24205c043861e803f0e7c3d411038317d5900e788711603920e5abf0e3c0db67c38a0120)) (_V 11 0x646bb6812a984384038903235db4121818831bd049f06b31dc0120c29b5bc0049e223b940e5406ae664c4940727df28124805ffd64048a7020)) (_V 12 0x8170103a3303d100ea7775c2890f50440e0c5f564039e181e880e640e78b8394134ba00e481fe42038f102e020e2c0db67c38a0120))) (_J 20 (_V 12 0x4d2e803a56d8a840e8f775c28904d2e80e183d41103830e2fc00e7826974039d04d2e80e50805e4038f36c5420e2c0db67c38a0120) (_V 14 0x146f803a72fab200e94041f9e104a3ddd70a242fab203860cc2540e0c5f564039d028df00e04134ba03940717e00e482a1be038f83f3c20e2c0db67c38a0120)))))) (_E (_v 1) 3 (_V 13 0x5054a00e98beac803a5150df00e90041f9e104a3ddd70a2459c700386607a200e7c3d411038317d5900e75c863e039283f3c20e2c0db67c38a0120) (_E (_v 2) 1 (_V 4 0x227012601030100) (_E (_v 3) 2 (_V 13 0x1ea0880129c0beac8004a50264816012a03775c03897394300e178071b039f017d59001277d4110038141f9e10e547d66f0392d2c8ac0e3cdb67c038a1020) (_E (_v 12) 0 (_E (_v 6) 2 (_V 12 0x7a82203a71093dc0e98be68f83aa1f7d400ea7775c28917d5900e783efa8039a0f50440e041671c03951491880e880db67c38a0120) (_E (_v 9) 1 (_V 3 0x22b012a010c) (_V 11 0x205c040eaf775c289181e880e7c3d411038317d5900e780e78b8395134ba00e481fe42038f102e020e2c0db67c38a0120))) (_V 12 0x8170103a3303d100ea7775c2890f50440e0c5f564039e181e880e640e78b8395134ba00e481fe42038f102e020e2c0db67c38a0120))))))))) (_J 31 (_E (_v 10) 0 (_J 21 (_Z 19 21) (_J 21 (_V 12 0x41d44404a401aec8dc128c184384389536b780e194dade039f6b31dc0e0c9a5d00395d87e100e4926c32038fd7646e0e2c5ffd6438a0720) (_E (_v 14) 1 (_V 12 0x5437c03a52ce3800e921aee103a3ddd70a2459c7003861671c00e7c3d411038304d2e80e5cfa0960392435dc20e2c0db67c38a0120) (_V 10 0x5f56403a5381c600e93775c2890f50440e0c0812c0397059c700e54134ba03a208820a4c0db67c38a0120)))) (_V 11 0x9d3c940e900ddd7038927c6780e1cbeac803863d41100e10beac8039f06aaaf0e5deed7003922a1be00e3c36d9f038a0420)) (_J 31 (_V 12 0x11654103a304c4500e87775c2890e4cf00e182fab2039f0f50440e0c180ff03970270c00e8820934038f22ca820e2c0db67c38a0120) (_J 31 (_J 22 (_J 21 (_Z 19 21) (_J 21 (_V 11 0x1f1dab4128c2d0fac389607a200e7f1c4dd0383d55e300e78e78b80395823e780e48048f1b0048ff8ed5a0e2cb2444c38a0d20) (_V 11 0x29a5d0c128c0a66143894780b00e7cb7c3303833a600a582aac703958088a80e4862a34038f014d2e86122c29237438a0320))) (_V 11 0xde1f040e8f775c28917d5900e7c3d41103830e980a5c0e4cf03962ad8380e4820934038f6f0f820e2c0db67c38a0120)) (_J 31 (_V 10 0x24768103a3ddd70a245f564039f0f50440e0c134ba03971302a80e4859c70038f48ed020e2c0db67c38a0120) (_J 21 (_Z 19 21) (_J 21 (_E (_s (_a (_m 2 (_v 1)) (_m 5 (_v 10))) (_m 2 (_v 6))) 0 (_V 11 0x2aac700e907dca103a3ddd70a245f564039f0f50440e0c3933c03951302a80e4859c70038f0fb9420e2c0db67c38a0120) (_J 20 (_Z 19 20) (_J 20 (_E (_v 2) 1 (_E (_v 3) 1 (_V 12 0x7267803a60e87500e907dca103a3ddd70a243933c038517d5900e7c3d411038304b5b80e4892fac038f0fb9420e2c0db67c38a0120) (_V 13 0x2ce3800e9908e6e03a51f72840e8f775c2891671c00e185f564039f306d200e0c84737038003a1d40e54a5d1a03920fb9420e2c0db67c38a0120)) (_E (_v 10) (-1) (_V 11 0x3de0a00e9812b8103a3ddd70a243d411038317d5900e78093a00395059c700e50134ba03a20257020e2c0db67c38a0120) (_V 11 0x9d3c940e9862dfb83a503775c0e257d590039f30e5190e0c316fdc38106aaaf0e55302a8039259c7000e3c36d9f038a0420))) (_J 20 (_V 11 0x62a65b4128c2d0fac389607a200e7f1c4dd0383d55e300e78e78b8039421c4580e480745bd8048f031532da122cb2444c38a0d20) (_V 11 0x5278594128c1154cc389607a200e7d32455038316b1b00e784d2e80394485b980e49c0e30038f0293c2ca122c44906c38a0520))))) (_E (_v 4) (-1) (_E (_v 1) 0 (_V 11 0x1d9d340e947dca103a3ddd70a243d411038417d5900e7c0e87503971302a80e4859c70038f0fb9420e2c0db67c38a0120) (_E (_v 3) 0 (_V 5 0x226012501050122010f) (_E (_v 2) 0 (_V 7 0x227022601240106010301000112) (_E (_v 1) 2 (_V 12 0x7a82203a71f72840e8c3c57903a8ddd70a245f564039f0f50440e040e87503951302a80e481fa9c038f0fb9420e2c0db67c38a0120) (_E (_v 3) 1 (_V 5 0x229012801050122010f) (_E (_v 2) 1 (_V 7 0x124022a02290106010301000112) (_E (_v 3) 2 (_V 13 0x1f72840e8c78af203ab1ea0880eab775c2890f15e40e145f564039f0f50440e040e875039503ecc40e485c015038f0fb9420e2c0db67c38a0120) (_V 11 0x223b940e90040b80804ab0ddd700e2605c040386e01c6c0e7fd411003839d3c940e7907e78439501145dfc1248db67c038a1020)))))))) (_E (_s (_a (_m 2 (_v 1)) (_m 5 (_v 10))) (_m 2 (_v 6))) (-2) (_V 2 0x4250117) (_E (_v 2) 0 (_V 12 0x7267803a61671c00e907dca103a3ddd70a245f564039f1d9d340e0c3933c038003a1d40e5c4c0aa03920fb9420e2c0db67c38a0120) (_V 12 0x1d3002a607ea700e907dca103a3ddd70a245f564039f0f15e40e0ce98028103a1d40e544c0aa03920fb9420e2c0db67c38a0120)))))))))))))))))) (_E (_v 9) 0 (_V 3 0x2240113010c) (_J 31 (_Z 19 31) (_J 31 (_Z 31 33) (_J 31 (_V 5 0x4002a40c07141f0110800b) (_J 31 (_V 6 0x10240c07051f0f220110080b) (_J 31 (_V 7 0x102402070105021f01170112080b) (_J 31 (_V 8 0x602420070a05141f0a170a220110300b) (_J 31 (_V 11 0x4ae1840e93775c2892568400e7c3d411038317d5900e7859c7003972095580e480bd0603902570c20e2c0db67c38a0120) (_J 31 (_V 12 0x7dca103a4ddd70a2412fd503870beac80e183d41103840beac80e7c2a1be03971eed700e480e87503900fb9420e2c0db67c38a0120) (_J 31 (_V 12 0x11654103a4ddd70a2433a4803870beac80e182fab2039f0f50440e0c2a1be039704d2e80e88180ff039022ca820e2c0db67c38a0120) (_J 31 (_V 11 0xde1f040e93775c2890824d00e1c5f564039f0f50440e0c59c7003972ad8380e480e87503906f0f820e2c0db67c38a0120) (_J 31 (_V 11 0x91da040e93775c2891671c00e1c5f564039f0f50440e0c59c7003971302a80e48134ba039048ed020e2c0db67c38a0120) (_V 11 0x1f72840e93775c2890824d00e1c5f564039f0f50440e0c59c7003971302a80e480e87503900fb9420e2c0db67c38a0120)))))))))))))))) 33 ⟨⟨⟨⟨⟨f3.1,⟨f3.2,f4.1⟩⟩,⟨f4.2,⟨f5,f6.1⟩⟩⟩,⟨⟨f6.2,⟨f7,f8⟩⟩,⟨⟨f9,f10⟩,⟨f11.1,f11.2⟩⟩⟩⟩,⟨⟨⟨f12.1,⟨f12.2,f13⟩⟩,⟨⟨f14,f19.1⟩,⟨f19.2,f20⟩⟩⟩,⟨⟨f21,⟨f23,f24⟩⟩,⟨⟨f26,f27⟩,⟨f31.1,f31.2⟩⟩⟩⟩⟩,⟨⟨⟨⟨f32.1,⟨f32.2,f33⟩⟩,⟨⟨f34,f45⟩,⟨bad,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩,⟨⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)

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
 exact _go 120 (_B 8 (_B 4 (_B 2 (_B 1 (_L (a%2)) (_L (a))) (_B 3 (_L (a/2)) (_L (t)))) (_B 6 (_B 5 (_L (H)) (_L (y))) (_B 7 (_L (τ)) (_L (i))))) (_B 12 (_B 10 (_B 9 (_L (m)) (_L (τ/2))) (_B 11 (_L (ρ)) (_L (((if (1:ℤ) ≤ a then (1:ℤ) else 0)))))) (_B 14 (_B 13 (_L ((a+y+ρ-2*τ)/2)) (_L (t/2))) (_B 15 (_L (φ)) (_B 16 (_L ((a+y+ρ-2*τ+t)/2)) (_L (((a+y+ρ-2*τ+t)/2+t)/2))))))) (_B 26 (_B 13 (_B 6 (_B 3 (_B 1 (_L (_le (_n 0) (_a (_s (_v 0) (_v 1)) (_m 2 (_v 2))))) (_B 2 (_L (_le (_n 0) (_g (_a (_s (_v 0) (_v 1)) (_m 2 (_v 2)))))) (_L (_le (_n 0) (_v 0))))) (_B 4 (_L (_le (_n 0) (_s (_n 1) (_v 0)))) (_B 5 (_L (_le (_n 0) (_s (_v 1) (_v 0)))) (_L (_le (_n 0) (_s (_s (_s (_m 2 (_v 3)) (_v 1)) (_v 4)) (_v 5))))))) (_B 9 (_B 7 (_L (_le (_n 0) (_g (_s (_s (_s (_m 2 (_v 3)) (_v 1)) (_v 4)) (_v 5))))) (_B 8 (_L (_le (_n 0) (_v 1))) (_L (_le (_n 0) (_v 6))))) (_B 11 (_B 10 (_L (_le (_n 0) (_v 7))) (_L (_le (_n 0) (_v 8)))) (_B 12 (_L (_le (_n 0) (_s (_v 6) (_m 2 (_v 9))))) (_L (_le (_n 0) (_g (_s (_v 6) (_m 2 (_v 9)))))))))) (_B 19 (_B 16 (_B 14 (_L (_le (_n 0) (_v 4))) (_B 15 (_L (_le (_n 0) (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))))) (_L (_le (_n 0) (_v 5))))) (_B 17 (_L (_le (_n 0) (_s (_n 1) (_v 5)))) (_B 18 (_L (_al (_bo (_le (_n 0) (_g (_v 6))) (_le (_n 0) (_g (_v 5)))) (_bo (_le (_n 0) (_s (_v 6) (_n 1))) (_le (_n 0) (_s (_v 5) (_n 1)))))) (_L (_al (_le (_n 0) (_g (_v 6))) (_al (_le (_n 0) (_a (_s (_a (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_m 4 (_v 4))) (_m 4 (_v 1))) (_g (_n 4)))) (_al (_le (_n 0) (_a (_s (_s (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_v 1)) (_m 16 (_v 6))) (_m 3 (_v 4))) (_n 3))) (_le (_n 0) (_a (_s (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_m 3 (_v 1))) (_m 32 (_v 6))) (_n 5)))))))))) (_B 22 (_B 20 (_L (_al (_le (_n 0) (_s (_v 6) (_n 1))) (_le (_n 0) (_a (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_v 1)) (_n 0))))) (_B 21 (_L (_al (_bo (_le (_n 0) (_g (_v 1))) (_le (_n 0) (_g (_v 11)))) (_bo (_le (_n 0) (_s (_v 1) (_n 1))) (_bo (_le (_n 0) (_s (_v 11) (_n 1))) (_le (_n 0) (_s (_n 1) (_v 11))))))) (_L (_le (_n 0) (_s (_n 1) (_v 11)))))) (_B 24 (_B 23 (_L (_al (_le (_n 0) (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_n 1))) (_al (_le (_n 0) (_g (_v 6))) (_le (_n 0) (_s (_s (_v 4) (_v 1)) (_n 1)))))) (_L (_le (_n 0) (_s (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))) (_m 2 (_v 12)))))) (_B 25 (_L (_le (_n 0) (_g (_s (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))) (_m 2 (_v 12)))))) (_L (_le (_n 0) (_s (_v 3) (_m 2 (_v 13)))))))))) (_B 39 (_B 32 (_B 29 (_B 27 (_L (_le (_n 0) (_a (_s (_n 1) (_v 3)) (_m 2 (_v 13))))) (_B 28 (_L (_le (_n 0) (_s (_a (_v 14) (_v 3)) (_m 2 (_v 13))))) (_L (_le (_n 0) (_a (_v 14) (_n 1)))))) (_B 30 (_L (_le (_n 0) (_s (_a (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))) (_v 3)) (_m 2 (_v 15))))) (_B 31 (_L (_le (_n 0) (_a (_s (_n 1) (_a (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))) (_v 3))) (_m 2 (_v 15))))) (_L (_le (_n 0) (_s (_a (_v 15) (_v 3)) (_m 2 (_v 16)))))))) (_B 35 (_B 33 (_L (_le (_n 0) (_a (_s (_n 1) (_a (_v 15) (_v 3))) (_m 2 (_v 16))))) (_B 34 (_L (_al (_le (_n 0) (_g (_v 6))) (_al (_le (_n 0) (_s (_g (_v 3)) (_n 1))) (_al (_le (_n 0) (_s (_s (_s (_n 1) (_v 1)) (_v 10)) (_m 6 (_v 6)))) (_al (_le (_n 0) (_s (_g (_a (_a (_a (_m 4 (_v 1)) (_m 3 (_v 5))) (_m 4 (_v 10))) (_n 1))) (_n 1))) (_al (_le (_n 0) (_s (_g (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5))) (_n 1))) (_al (_le (_n 0) (_s (_g (_a (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5)) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))))) (_n 1))) (_al (_le (_n 0) (_a (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))) (_v 3))) (_le (_n 0) (_s (_s (_m 2 (_v 15)) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6)))) (_v 3))))))))))) (_L (_al (_le (_n 0) (_g (_v 6))) (_al (_le (_n 0) (_s (_g (_v 3)) (_n 1))) (_al (_le (_n 0) (_s (_s (_s (_n 1) (_v 1)) (_v 10)) (_m 6 (_v 6)))) (_al (_le (_n 0) (_s (_g (_a (_a (_a (_m 4 (_v 1)) (_m 3 (_v 5))) (_m 4 (_v 10))) (_n 1))) (_n 1))) (_al (_le (_n 0) (_s (_g (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5))) (_n 1))) (_al (_le (_n 0) (_s (_g (_a (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5)) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))))) (_n 1))) (_al (_le (_n 0) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6)))) (_al (_le (_n 0) (_s (_a (_a (_a (_m 2 (_v 14)) (_m 2 (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))))) (_m 2 (_v 3))) (_n 3)) (_a (_m 3 (_v 1)) (_n 1)))) (_al (_le (_n 0) (_s (_a (_a (_a (_m 2 (_v 14)) (_m 2 (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))))) (_m 2 (_v 3))) (_n 3)) (_a (_a (_a (_m 4 (_v 1)) (_m 3 (_v 5))) (_m 4 (_v 10))) (_n 1)))) (_al (_le (_n 0) (_s (_a (_a (_a (_v 14) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6)))) (_v 3)) (_n 1)) (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5)))) (_al (_le (_n 0) (_s (_a (_a (_a (_v 14) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6)))) (_v 3)) (_n 1)) (_a (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5)) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6)))))) (_le (_n 0) (_a (_v 14) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))))))))))))))))))) (_B 37 (_B 36 (_L (_le (_n 0) (_s (_g (_n 1)) (_a (_s (_s (_a (_a (_a (_s (_a (_a (_m 316136 (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6)))) (_m 1470912 (_v 4))) (_m 316136 (_v 5))) (_m 1468734 (_v 6))) (_m 1562000 (_v 14))) (_m 56791 (_v 7))) (_m 224671 (_v 8))) (_m 1003588 (_v 0))) (_m 283376 (_v 11))) (_n 0))))) (_L _0)) (_B 38 (_L _0) (_L _0))))) (_B 45 (_B 42 (_B 40 (_L _0) (_B 41 (_L _0) (_L _0))) (_B 43 (_L _0) (_B 44 (_L _0) (_L _0)))) (_B 48 (_B 46 (_L _0) (_B 47 (_L _0) (_L _0))) (_B 50 (_B 49 (_L _0) (_L _0)) (_B 51 (_L _0) (_L _0))))))) (_J 20 (_E (_v 14) (-1) (_E (_v 13) (-1) (_V 6 0x42601070105021a010f010d) (_J 17 (_V 13 0x59c7000e985437c03a5ddd70a2459c7003860f50440e10b38e0039b0452f00e90970810394119ed80e9c59a4f839104d2e80e380db67c38a0123) (_E (_v 9) 0 (_V 3 0x2280111010c) (_J 34 (_Z 17 34) (_J 34 (_V 5 0x107010502220127010d) (_J 34 (_V 5 0x4002a80c071422010e800b) (_J 34 (_V 6 0x10280c0705220f27010e080b) (_J 34 (_V 7 0x828022601250122011b0110040b) (_J 34 (_V 8 0x6028282614250c071422141b010e300b) (_J 34 (_V 14 0x41f9e104a859c7000e985437c03a5ddd70a2459c700386607a200e883d41103832ce3800e6c114bc03a45054a00e51c863e039083f3c20e2c0db67c38a0123) (_J 34 (_V 13 0x1ee1b9412a1a516c03a50455330e2434d6b03877038c00e193245503847038c00e88567ac03a401388bb812403396a038ef70dca0e2c44906c38a0523) (_J 34 (_V 13 0x355379412a1a516c03a50455330e2459c7003877038c00e19c0e3003a24c91540e0c567ac03a4181e880e9c8d5da038e01aa9bca122c44906c38a0523) (_J 34 (_V 14 0x102ee2104a859c7000e99d620403a5ddd70a2459c700386607a200e883d41103832ce3800e6c114bc03a45054a00e534a4c603900205dc42122c0db67c38a0123) (_J 34 (_V 5 0x828012501220110040b) (_V 14 0x41f9e104a859c7000e99d620403a5ddd70a2459c700386607a200e883d41103832ce3800e6c114bc03a45054a00e51c863e039083f3c20e2c0db67c38a0123))))))))))))))) (_J 17 (_V 11 0x17d5900e97775c2890f50440e10114bc03a40f50440e5059a4f839104d2e80e3c134ba038e1671c00e340db67c38a0123) (_J 22 (_J 18 (_Z 17 18) (_J 18 (_E (_v 3) 0 (_V 5 0x227010701050126010d) (_E (_v 6) 1 (_V 12 0x59a4f83a82ce3800e9c5f56403a5ddd70a2459c7003860f50440e10134ba03960452f00e90970810394119ed80e400db67c38a0123) (_J 34 (_Z 17 34) (_J 34 (_Z 34 39) (_J 34 (_V 4 0x80280c0714220116) (_J 34 (_V 5 0x8280c07052201160f26) (_J 34 (_V 4 0x428012701220110) (_J 34 (_V 5 0x302814270c0714220116) (_J 34 (_V 12 0x20fcf083a82ce3800e9c5f56403a5ddd70a2459c700386607a200e883d41103830452f00e914152803947218f80e400db67c38a0123) (_J 34 (_E (_v 15) (-1) (_J 33 (_Z 17 33) (_J 33 (_Z 33 39) (_J 33 (_V 4 0x80280c0714210116) (_J 33 (_V 5 0x8280c07052101160f26) (_J 33 (_V 4 0x428012701210110) (_J 33 (_V 5 0x302814270c0714210116) (_J 33 (_V 12 0x3dc37283a8772bd00e941154cc3897038c00e19324550384e071800e843396a0396159eb00e90050dd25049401388bb8124044906c38a0523) (_E (_v 12) (-2) (_V 13 0x150df00129c04e9e4a04aa0ddd700e24059c7000486f504400e12fab2003a29d3c940e6107e784396452f000e929a48d039401fa09ec1240db67c038a1023) (_V 13 0x83f3c20ea0b38e003a7c0f4400ea85f56403a5ddd70a2459c7003860f50440e1181e8803970452f00e917e93903947218f80e400db67c38a0123))))))))) (_V 13 0x1c0e30012a7dc37283a8772bd00e941154cc3897038c00e19324550384e071800e743396a0396159eb00e90050dd25049401388bb8124044906c38a0523)) (_J 34 (_V 12 0x8b2a083a8150df00e9f775c2891671c00e182fab203a20f50440e0c180ff03960452f00e9020934039405b4100e400db67c38a0123) (_J 34 (_V 12 0x1bc3e083a82ce3800e9f775c2891671c00e185f56403a20f50440e0c0e87503960452f00e9092fac03944149f80e400db67c38a0123) (_J 34 (_V 12 0x123b4083a82ce3800e9f775c2891671c00e185f56403a20f50440e0c134ba03960452f00e9059c7003942974680e400db67c38a0123) (_V 12 0x3ee5083a82ce3800e9f775c2891671c00e185f56403a20f50440e0c0e87503960452f00e9092fac03942974680e400db67c38a0123)))))))))))))) (_J 18 (_V 11 0x17d5900e97775c28904d2e80e1c3d41103830452f00e90134ba039204d2e80e98db150839124ea780e340db67c38a0123) (_V 11 0x17d5900e97775c2890e78b80e1c3d41103830452f00e90134ba039204d2e80e9a0fcf083911671c00e340db67c38a0123)))) (_J 22 (_Z 17 22) (_E (_v 10) 0 (_V 4 0x142708140811010e) (_J 34 (_Z 17 34) (_J 34 (_V 5 0x107010502220126010d) (_J 34 (_V 4 0x127010701220611) (_J 34 (_V 4 0x427040701220326) (_J 34 (_V 12 0x607a2004a75f56400e940ddd70389f3e36e0e1c7a00fc3853d41100e10f401f83a278473f0e58452f003a40b349f0e4036d9f038a0423) (_J 34 (_V 7 0x227040701050222011601260411) (_J 34 (_V 11 0x41f9e10e9c5f56403a5ddd70a243ce1f43870f50440e107a00fc3a21671c00e58114bc03a419ad570e400db67c38a0123) (_J 34 (_E (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5)) 8 (_V 12 0x3555783a801229240129c0ddd70389948d2e0e1ca401c43863d41100e10beac803a230c68f0e58452f003a482606f0e4036d9f038a0423) (_E (_v 14) 0 (_V 12 0x3555783a983f3c20e9c06eeb83893cf1390e1c7a00fc3861ea0880e107a00fc3a20e63410e582297803a451daed0e401b6cf838a0223) (_E (_v 6) 2 (_V 11 0x3d007e0ea85f56403a9607a200e9f775c2891746fc0e1c3d41103840452f00e90134ba03a61671c00e340db67c38a0123) (_V 12 0x3ee5083aaddd70a2412fd503870beac80e183d41103840beac80e882a1be03960452f00e907bb5c039003a1d40e380db67c38a0123)))) (_J 34 (_V 12 0x56fa4504a703775c0e260635e03872fab200e18f504403842fab200e88a86f80396114bc00e904d2e803a606aaaf0e3836d9f038a0423) (_J 34 (_V 11 0x102ee21129ca401c43a50299850e25aaa7d43872df0cc0e107a00fc3a24355400e5833e3403a42e87c60e4029237438a0323) (_J 34 (_V 11 0xc0f4400e9c44ab843a501bbae0e256dc5e03871ea0880e107a00fc3a22ce3800e582297803a414da6f0e401b6cf838a0223) (_V 11 0x9d3c940e9c0ddd703892237380e1cf504403845f56400e89671c00396114bc00e91302a8039006aaaf0e3836d9f038a0423))))))))))))))))) (_E (_v 3) 0 (_V 5 0x22601050114010f010d) (_J 17 (_E (_v 12) 0 (_V 6 0x282814180c142011140f010e) (_E (_v 1) 2 (_V 13 0x5054a00ea703d1003a82ce3800e9b775c28983f3c20e2059c7003860f50440e0c5f564039c607a200e5c114bc03957218f80e9c0db67c38a0123) (_E (_v 3) 1 (_V 5 0x22a01290105010f010d) (_E (_v 13) 0 (_V 3 0x22b012a011a) (_J 19 (_Z 17 19) (_E (_v 2) 1 (_V 14 0xb38e003ac2fab200eac5437c03aaddd70a2459c70038625c2040e0c5f564039b1671c00e00114bc0395119ed80e9c59a4f839104d2e80e380db67c38a0123) (_E (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))) 3 (_V 14 0x7008b404ad018e26e812b009aec2804ab0b43eb0e266bb0a03860135d850126f1c4dd03813836300e555477b039303f05ca61244058fb1c048f88da980e34b2444c38a0d23) (_E (_s (_a (_m 2 (_v 1)) (_m 5 (_v 10))) (_m 2 (_v 6))) 1 (_V 5 0x52d0d2e080803130527) (_E (_v 16) 2 (_V 15 0x1ad09b012b63c05803ab022e6d4012bc0a6614389018bdb461222b6a280385011736a01280b7c3303838b9b500e791e02c039b0cf8d00e559534203a7f0fde00e3429237438a0323) (_E (_v 2) 2 (_V 16 0xb2c1b804ab029977e812c006945b004af0cff990e240542a900486d28b600e7c08c9bfc04836945b00e7405960dc049b014cbbf4120103704039543181c0e4c05c651604a7a7bb220e44cdb14438a0f23) (_E (_v 3) 3 (_V 13 0x14fab80ec47a82203b0ddd70a2429f57038517d5900e703d41103810452f00e54134ba039316693e0e443d411038f20ef1c0e340db67c38a0123) (_E (_v 2) 3 (_V 13 0x233db00ec8b38e003b1ddd70a2459c70038620ef1c0e0c5f564039c119ed80e00114bc039504d2e80e4c467b603a716693e0e440db67c38a0123) (_E (_v 3) 4 (_V 13 0x14fab80ecc7a82203b2ddd70a2429f57038517d5900e703d41103810452f00e54134ba039316693e0e443d411038f20ef1c0e340db67c38a0123) (_V 11 0x9a5d00ecf775c28904d2e80e183d411038317d5900e70114bc039504d2e80e4c59a4f8391119ed80e340db67c38a0123)))))))))))))) (_J 22 (_J 18 (_Z 17 18) (_J 18 (_E (_v 9) 0 (_V 3 0x2280111010c) (_J 34 (_Z 17 34) (_J 34 (_Z 34 38) (_J 34 (_V 5 0x4002a8142201160c14800b) (_J 34 (_V 6 0x1028052201160c140f27080b) (_J 34 (_V 5 0x828012601220110040b) (_J 34 (_V 8 0x60280a0514221a1401120a27060d300b) (_J 34 (_E (_v 2) 0 (_V 13 0x73c5c00ea4041f9e104a8ddd70a2581e8803a24933240e0c5f564039c39e2e00e00114bc03955ba7380e4059c70038d83f3c20e2c0db67c38a0123) (_E (_v 16) 0 (_V 10 0x82a06290305022204200302021e03010327030d) (_E (_v 1) 2 (_V 13 0x4933240eac7a82203a90107e78412a3775c289607a200e885f564039c0f50440e04114bc03955ba7380e4059c70038d83f3c20e2c0db67c38a0123) (_E (_v 13) 0 (_V 6 0x12b042c0105021a0127010d) (_V 13 0x223b940eac05f347c04ac0ddd700e257cd1f0386e01c6c0e8bd41100383bef0080e72f9a3e039b452f000e5507e784392f222680e40db67c038a1023))))) (_J 34 (_E (_v 16) 0 (_J 33 (_Z 17 33) (_J 33 (_Z 33 38) (_J 33 (_V 9 0x80a43014d08440802078f0500c48509c0500291) (_J 33 (_V 9 0x1029060504210820041e161401121627020d) (_J 33 (_V 5 0x828012601210110040b) (_J 33 (_V 7 0xa0514211a1401120a273011060d) (_J 33 (_E (_v 3) 1 (_V 13 0x8cbf300ea8041f9e104a8ddd70a24588a203850beac80e892292403a10f50440e0c114bc03954584b00e40b2512038d83f3c20e2c0db67c38a0123) (_V 14 0xca252f04aa0274f25012a43775c038901671c00121afab2003a2013a79281283d411003839d3c940e7907e784396452f000e9539c83039401fa09ec1240db67c038a1023)) (_E (_v 6) 2 (_E (_v 12) (-1) (_V 6 0x202a282b141801160c141427) (_V 16 0x26974003a90107e78412a004388b004abddd70a24e78b803852697400e8534ba003a00f50440e0c5f564039c8711600e5c114bc039521c4580e4141528038d83f3c20e2c0db67c38a0123)) (_V 14 0x2318b683aaa00dc00ea42d0fac3895ee7000e1a6bb0a03a22803700e85401b803a0c713740e0ce0d8c03a50194d7181250c4dfc0392012e06181240b2444c38a0d23))))))))) (_E (_v 10) 0 (_V 13 0x3226fc0ea91e46d03a8ddd70a242fab203860beac80e883d41103830382090e58114bc039502a1be0e487bb5c039023c8da0e2c0db67c38a0123) (_V 14 0x41f9e104aa731a080ea40ddd7038959c7000e18ba74f43a2398d040e7cf504403831cc6820e74086f1839c114bc00e9549b2ec394c07c5c0e4036d9f038a0423))) (_J 34 (_V 13 0x4595040ea3775c2890beac80e182fab203a20f50440e0c0d88f83960452f00e9433a48039402a1be0e48134ba03a722ca820e2c0db67c38a0123) (_J 34 (_V 12 0x3787c103a8ddd70a245f56403a20f50440e0c114bc03953a600a500e87503922ad8380e401fa9c038d6f0f820e2c0db67c38a0123) (_J 34 (_V 12 0x24768103a8ddd70a245f56403a20f50440e0c114bc0395134ba00e50134ba03921302a80e400c988038d48ed020e2c0db67c38a0123) (_V 12 0x7dca103a8ddd70a245f56403a20f50440e0c114bc03953a600a500e87503921302a80e401fa9c038d0fb9420e2c0db67c38a0123))))))))))))) (_J 18 (_V 11 0xddd70a243d411038317d5900e70114bc039504d2e80e50134ba039204d2e80e9cdb150839124ea780e340db67c38a0123) (_V 11 0xddd70a243d411038317d5900e70114bc03950e78b80e50134ba039204d2e80e9e0fcf083911671c00e340db67c38a0123)))) (_J 22 (_Z 17 22) (_E (_v 9) 0 (_V 3 0x2280111010c) (_J 34 (_Z 17 34) (_J 34 (_Z 34 38) (_J 34 (_V 5 0x4002a814220c14010e800b) (_J 34 (_V 6 0x102805220c140f27010e080b) (_J 34 (_V 7 0x102801050222011602140110080b) (_J 34 (_V 8 0x60280a0514220a1620140a27010e300b) (_J 34 (_V 12 0x12b86103a8ddd70a2495a1003a20f50440e0c5f564039c1671c00e58114bc03952095580e400bd06038e2570c20e2c0db67c38a0123) (_J 34 (_E (_v 10) 0 (_V 13 0x3226fc0ea51e46d03a8ddd70a242fab203860beac80e883d41103830a86f80e58114bc03951eed700e40188f1c38e23c8da0e2c0db67c38a0123) (_V 12 0x274f2503a903775c0e24beac803862fab200e88f504403832a1be00e58452f003a58f23680e51eed70039006aaaf0e3836d9f038a0423)) (_J 34 (_V 13 0x4595040ea3775c2890beac80e182fab203a20f50440e0c2a1be03960452f00e5433a48039404d2e80e9c180ff038e22ca820e2c0db67c38a0123) (_J 34 (_V 12 0x3787c103a8ddd70a245f56403a20f50440e0c59c7003960452f00e942093403942ad8380e400e875038e6f0f820e2c0db67c38a0123) (_J 34 (_V 12 0x24768103a8ddd70a245f56403a20f50440e0c59c7003960452f00e5459c7003941302a80e40134ba038e48ed020e2c0db67c38a0123) (_V 12 0x7dca103a8ddd70a245f56403a20f50440e0c59c7003960452f00e942093403941302a80e400e875038e0fb9420e2c0db67c38a0123)))))))))))))))))) 36 ⟨⟨⟨⟨⟨f3.1,⟨f3.2,f4.1⟩⟩,⟨f4.2,⟨f5,f6.1⟩⟩⟩,⟨⟨f6.2,⟨f7,f8⟩⟩,⟨⟨f9,f10⟩,⟨f11.1,f11.2⟩⟩⟩⟩,⟨⟨⟨f13,⟨f14,f19.1⟩⟩,⟨f19.2,⟨f20,f21⟩⟩⟩,⟨⟨f22,⟨f26,f27⟩⟩,⟨⟨f28,f35.1⟩,⟨f35.2,f36.1⟩⟩⟩⟩⟩,⟨⟨⟨⟨f36.2,⟨f37,f38⟩⟩,⟨f39.1,⟨f39.2,f42.1⟩⟩⟩,⟨⟨f42.2,⟨f48,f49⟩⟩,⟨⟨bad,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩,⟨⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)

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
 exact _go 120 (_B 6 (_B 3 (_B 1 (_L (a%2)) (_B 2 (_L (t)) (_L (a)))) (_B 4 (_L (H)) (_B 5 (_L (y)) (_L (i))))) (_B 9 (_B 7 (_L (m)) (_B 8 (_L (τ)) (_L (τ/2)))) (_B 10 (_L (ρ)) (_B 11 (_L (φ)) (_L ((a+y+ρ-2*τ)/2)))))) (_B 13 (_B 6 (_B 3 (_B 1 (_L (_le (_n 0) (_v 0))) (_B 2 (_L (_le (_n 0) (_s (_n 1) (_v 0)))) (_L (_le (_n 0) (_s (_s (_s (_m 2 (_v 1)) (_v 2)) (_v 3)) (_v 4)))))) (_B 4 (_L (_le (_n 0) (_g (_s (_s (_s (_m 2 (_v 1)) (_v 2)) (_v 3)) (_v 4))))) (_B 5 (_L (_le (_n 0) (_v 5))) (_L (_le (_n 0) (_v 6)))))) (_B 9 (_B 7 (_L (_le (_n 0) (_s (_v 7) (_m 2 (_v 8))))) (_B 8 (_L (_le (_n 0) (_g (_s (_v 7) (_m 2 (_v 8)))))) (_L (_le (_n 0) (_v 3))))) (_B 11 (_B 10 (_L (_le (_n 0) (_s (_s (_a (_m 8 (_v 2)) (_m 20 (_v 9))) (_m 8 (_v 7))) (_n 16)))) (_L (_le (_n 0) (_v 4)))) (_B 12 (_L (_le (_n 0) (_s (_n 1) (_v 4)))) (_L (_al (_bo (_le (_n 0) (_g (_v 7))) (_le (_n 0) (_g (_v 4)))) (_bo (_le (_n 0) (_s (_v 7) (_n 1))) (_le (_n 0) (_s (_v 4) (_n 1)))))))))) (_B 19 (_B 16 (_B 14 (_L (_le (_n 0) (_s (_v 2) (_n 1)))) (_B 15 (_L (_le (_n 0) (_g (_s (_v 2) (_n 1))))) (_L (_le (_n 0) (_a (_v 10) (_n 1)))))) (_B 17 (_L (_al (_le (_n 0) (_g (_v 7))) (_al (_le (_n 0) (_s (_g (_v 1)) (_n 1))) (_al (_le (_n 0) (_s (_s (_s (_n 1) (_v 2)) (_v 9)) (_m 6 (_v 7)))) (_al (_le (_n 0) (_s (_g (_a (_a (_a (_m 4 (_v 2)) (_m 3 (_v 4))) (_m 4 (_v 9))) (_n 1))) (_n 1))) (_al (_le (_n 0) (_s (_g (_s (_a (_v 1) (_m 4 (_v 7))) (_v 4))) (_n 1))) (_al (_le (_n 0) (_s (_g (_a (_s (_a (_v 1) (_m 4 (_v 7))) (_v 4)) (_s (_a (_a (_v 2) (_v 4)) (_v 9)) (_m 2 (_v 7))))) (_n 1))) (_al (_le (_n 0) (_s (_a (_a (_v 2) (_v 4)) (_v 9)) (_m 2 (_v 7)))) (_al (_le (_n 0) (_s (_a (_a (_a (_m 2 (_v 10)) (_m 2 (_s (_a (_a (_v 2) (_v 4)) (_v 9)) (_m 2 (_v 7))))) (_m 2 (_v 1))) (_n 3)) (_a (_m 3 (_v 2)) (_n 1)))) (_al (_le (_n 0) (_s (_a (_a (_a (_m 2 (_v 10)) (_m 2 (_s (_a (_a (_v 2) (_v 4)) (_v 9)) (_m 2 (_v 7))))) (_m 2 (_v 1))) (_n 3)) (_a (_a (_a (_m 4 (_v 2)) (_m 3 (_v 4))) (_m 4 (_v 9))) (_n 1)))) (_al (_le (_n 0) (_s (_a (_a (_a (_v 10) (_s (_a (_a (_v 2) (_v 4)) (_v 9)) (_m 2 (_v 7)))) (_v 1)) (_n 1)) (_s (_a (_v 1) (_m 4 (_v 7))) (_v 4)))) (_al (_le (_n 0) (_s (_a (_a (_a (_v 10) (_s (_a (_a (_v 2) (_v 4)) (_v 9)) (_m 2 (_v 7)))) (_v 1)) (_n 1)) (_a (_s (_a (_v 1) (_m 4 (_v 7))) (_v 4)) (_s (_a (_a (_v 2) (_v 4)) (_v 9)) (_m 2 (_v 7)))))) (_le (_n 0) (_a (_v 10) (_s (_a (_a (_v 2) (_v 4)) (_v 9)) (_m 2 (_v 7))))))))))))))))) (_B 18 (_L (_le (_n 0) (_s (_s (_a (_a (_v 2) (_v 4)) (_v 9)) (_m 2 (_v 7))) (_m 2 (_v 11))))) (_L (_le (_n 0) (_s (_m 2 (_v 11)) (_s (_a (_a (_v 2) (_v 4)) (_v 9)) (_m 2 (_v 7))))))))) (_B 22 (_B 20 (_L (_le (_n 0) (_s (_g (_n 1)) (_s (_s (_a (_a (_a (_s (_a (_a (_m 316136 (_s (_a (_m 8 (_v 2)) (_m 20 (_v 9))) (_m 8 (_v 7)))) (_m 1470912 (_v 3))) (_m 316136 (_v 4))) (_m 1468734 (_v 7))) (_m 1562000 (_v 10))) (_m 56791 (_v 5))) (_m 224671 (_v 6))) (_m 1003588 (_v 0))) (_n 3936928))))) (_B 21 (_L _0) (_L _0))) (_B 24 (_B 23 (_L _0) (_L _0)) (_B 25 (_L _0) (_L _0)))))) (_E (_v 1) 0 (_V 5 0x2140102010d010a0108) (_J 12 (_V 11 0x2ce3800e53775c2841671c00e0c3d411038117d5900e3c59c70038e119ed80e5459a4f838c04d2e80e240db67c3850113) (_E (_v 8) 0 (_V 3 0x216010c0107) (_J 16 (_Z 12 16) (_J 16 (_Z 16 20) (_J 16 (_V 5 0x40029614100c0d01098006) (_J 16 (_V 6 0x101605100c0d0f1501090806) (_J 16 (_V 5 0x81601140110010b0406) (_J 16 (_V 6 0x6016141414100c0d01093006) (_J 16 (_V 11 0x107e784125b775c2840f50440e0581e88039017d5900e3ce78b8038e5ba7380e2c59c70038883f3c20e180db67c3850113) (_J 16 (_E (_v 3) 0 (_E (_v 11) (-1) (_E (_v 9) 1 (_V 5 0x14191016080e01090806) (_V 11 0x9d3c940e640ddd703842fab200e0cf504403812fab200e41941e2038d7bb5c00e2c1aaabc3892a1be00e2036d9f03850413)) (_V 12 0x303d1003980107e784125b775c2840f50440e045f564038f39e2e00e396e9ce038b1671c00e2181e88039183f3c20e180db67c3850113)) (_E (_v 1) 1 (_V 5 0x21801170102010d0115) (_E (_v 11) (-1) (_V 12 0x4e9e4a04990150df0012603775c038401671c00120fd41100381beac800e4139c83038d01fa09ec122d07e7843899d3c940e48db67c03851013) (_V 13 0xc0f4400e64b38e003980107e784125b775c2841671c00e0c3d411038117d5900e3d41528038e7218f80e2d81e88039183f3c20e180db67c3850113)))) (_J 16 (_V 12 0x1165410396ddd70a102fab203830f50440e042fab203900262280e34134ba03950603fc0e242a1be038822ca820e180db67c3850113) (_J 16 (_V 11 0xde1f040e5b775c2840f50440e045f56403900e4cf00e38ab60e038b03a1d40e2459c7003886f0f820e180db67c3850113) (_J 16 (_V 10 0x2476810396ddd70a103d411038117d5900e404c0aa038b04d2e80e2459c70038848ed020e180db67c3850113) (_E (_v 11) (-1) (_E (_v 9) 1 (_V 5 0x14181016080e01090806) (_V 10 0x274f25039803775c0e10f504403815f56400e4016c52038d4c0aa00e2c1aaabc38959c7000e2036d9f03850413)) (_V 12 0x303d1003970107e784125b775c2840f50440e045f564038f39e2e00e396e9ce038b1671c00e2181e88039183f3c20e180db67c3850113)))))))))))))))) 20 ⟨⟨⟨⟨f4.1,⟨f4.2,f6.1⟩⟩,⟨f6.2,⟨f9,f10⟩⟩⟩,⟨⟨f11.1,⟨f11.2,f13⟩⟩,⟨⟨f14,f19.1⟩,⟨f19.2,f20⟩⟩⟩⟩,⟨⟨⟨f22.1,⟨f22.2,f27⟩⟩,⟨f38,⟨f113.1,f113.2⟩⟩⟩,⟨⟨bad,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)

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
