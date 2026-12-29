import ProximityPrize.SubmissionBinaryLower.TerminalCompanion6407
import ProximityPrize.SubmissionBinaryLower.BetaPlans76x3
import ProximityPrize.SubmissionBinaryLower.BetaReceiptEarlyOther76
set_option Elab.async false
set_option linter.all false
noncomputable section
open ProximityPrize.SubmissionBinaryLower.CutSumF
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
def wgO:Rate:=⟨6226243,2964490,3936928,933588,76791,348376,244671⟩
private theorem qvl {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:wdd j a ρ τ y t φ) (lev:2 <= j):
 0  <=  217832*((8*a+20*ρ-8*τ))+2257344*(H)-255312*(y)-2257169*(τ)+2906816*((wci 2 τ))+76791*(i)+244671*(m)-933588*((a%2))+2964490:=by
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
 have ze:=info.floor.firstEven (by omega)
 unfold zz at ze
 have te:=info.floor.secondEven lev
 have f0:0 <= (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ/\0 <= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f1:0 <= (a+y+ρ-2*τ)-a-y-ρ+2*τ/\0 <= -((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
 have f2:0 <= (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)/\0 <= -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)):=by omega
 have f3:0 <= (a%2)-a+2*(a/2)/\0 <= -((a%2)-a+2*(a/2)):=by omega
 have f4:0 <= (a%2)/\0 <= 1-(a%2):=by omega
 have f5:0 <= a-(a%2):=by clear*-ha;omega
 have f6:0 <= 2*t-a-H-y/\0 <= -(2*t-a-H-y):=by clear*-tt0;omega
 have f7:0 <= a:=by clear*-ha;omega
 have f8:0 <= τ:=by clear*-ht;omega
 have f9:0 <= i:=by clear*-hn;omega
 have f10:0 <= m:=by clear*-mn;omega
 have f11:0 <= τ-2*(τ/2)/\0 <= -(τ-2*(τ/2)):=by clear*-dv;omega
 have f13:0 <= H+1:=by clear*-mh;omega
 have f14:0 <= (8*a+20*ρ-8*τ)+8:=by clear*-d;omega
 have f15:0 <= (wci 2 τ):=by unfold wci ucQ;split_ifs<;>omega
 have f16:0 <= (wci 2 τ)-τ+2:=by unfold wci ucQ;split_ifs<;>omega
 have f17:0 <= 3-τ\/0 <= τ-5\/0 <= (wci 2 τ)-τ:=by unfold wci ucQ;split_ifs<;>omega
 have f18:0 <= 7-τ\/0 <= τ-9\/0 <= (wci 2 τ)-τ:=by unfold wci ucQ;split_ifs<;>omega
 have f19:0 <= y/\0 <= 1-y:=by clear*-hy;split_ifs at hy<;>omega
 have f20:0 <= -τ/\0 <= -y\/0 <= τ-1/\0 <= y-1:=by clear*-hy;split_ifs at hy<;>omega
 have f21:0 <= -τ\/0 <= (8*a+20*ρ-8*τ)+4*H-4*a+12\/0 <= (8*a+20*ρ-8*τ)-a-16*τ-3*H+11\/0 <= (8*a+20*ρ-8*τ)-3*a-32*τ+15:=by clear*-hp;omega
 have f22:0 <= τ-1\/0 <= (8*a+20*ρ-8*τ)-a+11:=by clear*-pol;omega
 have f26:0 <= (8*a+20*ρ-8*τ)+7\/0 <= H-a-1/\0 <= τ-1:=by clear*-d pos;omega
 have f31:0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0 <= -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=by clear*-ze;omega
 have f32:0 <= t-2*(t/2)/\0 <= -(t-2*(t/2)):=by clear*-te;omega
 have f33:0 <= ((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2)/\0 <= 1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2):=by omega
 have f34:0 <= ((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)/\0 <= -(((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)):=by omega
 have f35:0 <= (((a+y+ρ-2*τ+t)/2))-2*((a+y+ρ-2*τ+t)/4)/\0 <= 1-(((a+y+ρ-2*τ+t)/2))+2*((a+y+ρ-2*τ+t)/4):=by omega
 have f38:0 <= (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)/\0 <= -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)):=by omega
 have f39:0 <= (t+4*τ-y)-(t+4*τ-y)/\0 <= -((t+4*τ-y)-(t+4*τ-y)):=by omega
 have f40:0 <= (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))/\0 <= -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))):=by omega
 have f42:0 <= -τ\/0 <= -t-1\/0 <= 1-a-ρ-6*τ\/0 <= -(4*a+3*y+4*ρ+1)-1\/0 <= -(t+4*τ-y)-1\/0 <= -(t+4*τ-y+(a+y+ρ-2*τ))-1\/0 <= (a+y+ρ-2*τ)+t\/0 <= 2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t:=by
  clear*-info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.2
   simp only[zz,wd1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f43:0 <= -τ\/0 <= -t-1\/0 <= 1-a-ρ-6*τ\/0 <= -(4*a+3*y+4*ρ+1)-1\/0 <= -(t+4*τ-y)-1\/0 <= -(t+4*τ-y+(a+y+ρ-2*τ))-1\/0 <= ((a+y+ρ-2*τ+t)/2)\/0 <= 2*((a+y+ρ-2*τ+t)/4)-((a+y+ρ-2*τ+t)/2):=by
  clear*-info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).shifted lev |>.1
   simp only[zz,wd1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f97:0 <= 1-τ\/0 <= τ-3\/0 <= 1-t\/0 <= t-3\/0 <= 3-a-y\/0 <= a+y-5\/0 <= ρ-1\/0 <= -ρ-1\/0 <= -y-1\/0 <= y-2:=by have q0:=info.zfI lev;clear*-q0;by_contra! bad;apply q0<;>omega
 have f98:0 <= (wci 2 τ):=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 have f110:0 <= τ-2*(τ/2)/\0 <= 2*(τ/2)-τ:=by clear*-dv;omega
 have f111:0 <= 2*t-a-H-y/\0 <= a+H+y-2*t:=by have xx:=s.intt;clear*-xx;omega
 have f112:0 <= τ:=by exact s.ht
 have f113:0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0 <= 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear*-xx;omega
 have f114:0 <= t-2*(t/2)/\0 <= 2*(t/2)-t:=by have xx:=info.floor.secondEven lev;clear*-xx;omega
 have f104:0 <= 3-τ\/0 <= τ-5\/0 <= (wci 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 have f108:0 <= 7-τ\/0 <= τ-9\/0 <= (wci 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 by_contra! bad64
 have bad:0 <= -1-(217832*((8*a+20*ρ-8*τ))+2257344*(H)-255312*(y)-2257169*(τ)+2906816*((wci 2 τ))+76791*(i)+244671*(m)-933588*((a%2))+2964490):=by clear*-bad64;omega
 exact _go 120 (_B 8 (_B 4 (_B 2 (_B 1 (_L (a%2)) (_L (a))) (_B 3 (_L (a/2)) (_L (t)))) (_B 6 (_B 5 (_L (H)) (_L (y))) (_B 7 (_L (τ)) (_L (i))))) (_B 12 (_B 10 (_B 9 (_L (m)) (_L (τ/2))) (_B 11 (_L (ρ)) (_L (((wci 2 τ)))))) (_B 14 (_B 13 (_L ((a+y+ρ-2*τ)/2)) (_L (t/2))) (_B 15 (_L ((a+y+ρ-2*τ+t)/2)) (_L ((a+y+ρ-2*τ+t)/4)))))) (_B 27 (_B 13 (_B 6 (_B 3 (_B 1 (_L (_p (_a (_s _v0 _v1) (_m 2 _v2)))) (_B 2 (_L (_p (_g (_a (_s _v0 _v1) (_m 2 _v2))))) (_L (_p _v0)))) (_B 4 (_L (_p (_s (_n 1) _v0))) (_B 5 (_L (_p (_s _v1 _v0))) (_L (_p (_s (_s (_s (_m 2 _v3) _v1) _v4) _v5)))))) (_B 9 (_B 7 (_L (_p (_g (_s (_s (_s (_m 2 _v3) _v1) _v4) _v5)))) (_B 8 (_L (_p _v1)) (_L (_p _v6)))) (_B 11 (_B 10 (_L (_p _v7)) (_L (_p _v8))) (_B 12 (_L (_p (_s _v6 (_m 2 _v9)))) (_L (_p (_g (_s _v6 (_m 2 _v9))))))))) (_B 20 (_B 16 (_B 14 (_L (_p (_a _v4 (_n 1)))) (_B 15 (_L (_p (_a (_s (_a (_m 8 _v1) (_m 20 _v10)) (_m 8 _v6)) (_n 8)))) (_L (_p _v11)))) (_B 18 (_B 17 (_L (_p (_a (_s _v11 _v6) (_n 2)))) (_L (_al (_p (_s (_n 3) _v6)) (_al (_p (_s _v6 (_n 5))) (_p (_s _v11 _v6)))))) (_B 19 (_L (_al (_p (_s (_n 7) _v6)) (_al (_p (_s _v6 (_n 9))) (_p (_s _v11 _v6))))) (_L (_p _v5))))) (_B 23 (_B 21 (_L (_p (_s (_n 1) _v5))) (_B 22 (_L (_al (_bo (_p (_g _v6)) (_p (_g _v5))) (_bo (_p (_s _v6 (_n 1))) (_p (_s _v5 (_n 1)))))) (_L (_al (_p (_g _v6)) (_al (_p (_a (_s (_a (_s (_a (_m 8 _v1) (_m 20 _v10)) (_m 8 _v6)) (_m 4 _v4)) (_m 4 _v1)) (_n 12))) (_al (_p (_a (_s (_s (_s (_s (_a (_m 8 _v1) (_m 20 _v10)) (_m 8 _v6)) _v1) (_m 16 _v6)) (_m 3 _v4)) (_n 11))) (_p (_a (_s (_s (_s (_a (_m 8 _v1) (_m 20 _v10)) (_m 8 _v6)) (_m 3 _v1)) (_m 32 _v6)) (_n 15))))))))) (_B 25 (_B 24 (_L (_al (_p (_s _v6 (_n 1))) (_p (_a (_s (_s (_a (_m 8 _v1) (_m 20 _v10)) (_m 8 _v6)) _v1) (_n 11))))) (_L (_al (_p (_a (_s (_a (_m 8 _v1) (_m 20 _v10)) (_m 8 _v6)) (_n 7))) (_bo (_p (_s (_s _v4 _v1) (_n 1))) (_p (_s _v6 (_n 1))))))) (_B 26 (_L (_p (_s (_s (_a (_a _v1 _v5) _v10) (_m 2 _v6)) (_m 2 _v12)))) (_L (_p (_g (_s (_s (_a (_a _v1 _v5) _v10) (_m 2 _v6)) (_m 2 _v12)))))))))) (_B 41 (_B 34 (_B 30 (_B 28 (_L (_p (_s _v3 (_m 2 _v13)))) (_B 29 (_L (_p (_g (_s _v3 (_m 2 _v13))))) (_L (_p (_s (_a (_s (_a (_a _v1 _v5) _v10) (_m 2 _v6)) _v3) (_m 2 _v14)))))) (_B 32 (_B 31 (_L (_p (_a (_s (_n 1) (_a (_s (_a (_a _v1 _v5) _v10) (_m 2 _v6)) _v3)) (_m 2 _v14)))) (_L (_p (_s _v14 (_m 2 _v15))))) (_B 33 (_L (_p (_a (_s (_n 1) _v14) (_m 2 _v15)))) (_L (_al (_p (_g _v6)) (_al (_p (_s (_g _v3) (_n 1))) (_al (_p (_s (_s (_s (_n 1) _v1) _v10) (_m 6 _v6))) (_al (_p (_s (_g (_a (_a (_a (_m 4 _v1) (_m 3 _v5)) (_m 4 _v10)) (_n 1))) (_n 1))) (_al (_p (_s (_g (_s (_a _v3 (_m 4 _v6)) _v5)) (_n 1))) (_al (_p (_s (_g (_a (_s (_a _v3 (_m 4 _v6)) _v5) (_s (_a (_a _v1 _v5) _v10) (_m 2 _v6)))) (_n 1))) (_al (_p (_a (_s (_a (_a _v1 _v5) _v10) (_m 2 _v6)) _v3)) (_p (_s (_s (_m 2 _v14) (_s (_a (_a _v1 _v5) _v10) (_m 2 _v6))) _v3))))))))))))) (_B 37 (_B 35 (_L (_al (_p (_g _v6)) (_al (_p (_s (_g _v3) (_n 1))) (_al (_p (_s (_s (_s (_n 1) _v1) _v10) (_m 6 _v6))) (_al (_p (_s (_g (_a (_a (_a (_m 4 _v1) (_m 3 _v5)) (_m 4 _v10)) (_n 1))) (_n 1))) (_al (_p (_s (_g (_s (_a _v3 (_m 4 _v6)) _v5)) (_n 1))) (_al (_p (_s (_g (_a (_s (_a _v3 (_m 4 _v6)) _v5) (_s (_a (_a _v1 _v5) _v10) (_m 2 _v6)))) (_n 1))) (_al (_p _v14) (_p (_s (_m 2 _v15) _v14)))))))))) (_B 36 (_L (_al (_p (_s (_n 1) _v6)) (_al (_p (_s _v6 (_n 3))) (_al (_p (_s (_n 1) _v3)) (_al (_p (_s _v3 (_n 3))) (_al (_p (_s (_s (_n 3) _v1) _v5)) (_al (_p (_s (_a _v1 _v5) (_n 5))) (_al (_p (_s _v10 (_n 1))) (_al (_p (_s (_g _v10) (_n 1))) (_al (_p (_s (_g _v5) (_n 1))) (_p (_s _v5 (_n 2))))))))))))) (_L (_p (_s (_g (_n 1)) (_a (_s (_a (_a (_a (_s (_s (_a (_m 217832 (_s (_a (_m 8 _v1) (_m 20 _v10)) (_m 8 _v6))) (_m 2257344 _v4)) (_m 255312 _v5)) (_m 2257169 _v6)) (_m 2906816 _v11)) (_m 76791 _v7)) (_m 244671 _v8)) (_m 933588 _v0)) (_n 2964490))))))) (_B 39 (_B 38 (_L _0) (_L _0)) (_B 40 (_L _0) (_L _0))))) (_B 48 (_B 44 (_B 42 (_L _0) (_B 43 (_L _0) (_L _0))) (_B 46 (_B 45 (_L _0) (_L _0)) (_B 47 (_L _0) (_L _0)))) (_B 51 (_B 49 (_L _0) (_B 50 (_L _0) (_L _0))) (_B 53 (_B 52 (_L _0) (_L _0)) (_B 54 (_L _0) (_L _0))))))) (_E _v3 (-1) (_V 5 0x225010701050113010d) (_J 21 (_J 24 (_E _v10 (-1) (_E _v1 1 (_V 4 0x828142708080118) (_E _v3 0 (_V 5 0x229012801050113010d) (_E _v13 0 (_V 3 0x22a0129011c) (_J 23 (_Z 21 23) (_E _v14 1 (_V 13 0x72d0800eaff25e003aa012bf70e2489c7003860e3ed40e0ce5a10039e7e4bc00e6c18c6e03987e4b110e544c44c03932c5ac00e3c0eeefc38a0124) (_E _v15 0 (_V 3 0x22c012b0120) (_E _v2 1 (_V 13 0x89c7000ea9138e003ad012bf70e2489c70038630b0940e0d138e0039b2271c00e000d4ba03982657100e9889c4443952c5ac00e3c0eeefc38a0124) (_E _v1 4 (_V 13 0x89c7000ea8c2c2503ae1c7da80eb404afdc3892271c00e19138e0039b0e3ed40e040d4ba03982657100e9889c4443952c5ac00e3c0eeefc38a0124) (_E _v12 1 (_V 6 0x282f0c2e141a011820151413) (_E _v10 (-3) (_E _v2 3 (_E _v13 1 (_V 8 0x4320130022f02080105021c0119010d) (_V 14 0x2271c003b294a9400ec613d1003af012bf70e251fafbc3882271c00e19624dd038344e3800e6d09e8803994a54a00e01a344c03a62c5ac00e3c0eeefc38a0124)) (_E _v3 3 (_V 7 0x23202310105010201010113010d) (_E _v15 1 (_V 14 0x51264c04b39609cc0ec871f6a03b1012bf70e2489c700386a24c980e8144993039e0e3ed40e041d867c398a447f10e54ab3cf03932c5ac00e3c0eeefc38a0124) (_E (_s (_a (_m 2 _v1) (_m 5 _v10)) (_m 2 _v6)) (-1) (_V 12 0x2d5dac03b444e3800ec871f6a03b1012bf70e2489c7003860e3ed40e04c2c2503972657100e9889c4443952c5ac00e3c0eeefc38a0124) (_E _v13 2 (_E _v10 (-4) (_V 8 0x1436203508080805101c01180813080d) (_V 11 0x427a200ed8d4ba003b1012bf70e243161b03821a97400e040f95403a63d08510e54b16b0038f2271c00e340eeefc38a0124)) (_V 12 0x352e803b5012bf70e240d4ba03860e3ed40e0c1a974039b0352e80e5c1ce0e03a62271110e54b16b0038f1f1ed80e340eeefc38a0124)))))) (_V 11 0x27e2e00ec0d4ba003af012bf70e2438fb503831a97400e6479f2403a607d9d10e54b16b0038f2271c00e340eeefc38a0124))))))))))) (_V 10 0x109e8803a7012bf70e243161b03870e3ed40e100f95403a63d08510e54b16b0038f2271c00e340eeefc38a0124)) (_Z 21 39)) (_J 24 (_E _v9 0 (_V 3 0x2270115010c) (_E _v10 0 (_J 22 (_Z 21 22) (_J 22 (_E _v13 0 (_V 9 0x2029142810270805101c01180826080d080b) (_E (_s (_a (_m 2 _v1) (_m 5 _v10)) (_m 2 _v6)) (-2) (_V 2 0x42a0118) (_E _v1 1 (_V 5 0x82b142810270118080b) (_E _v2 0 (_V 4 0x22c012b01030100) (_E (_s (_a (_m 2 _v1) (_m 5 _v10)) (_m 2 _v6)) (-1) (_E _v12 (-1) (_E _v6 2 (_V 6 0xc2b202f282e141a01181426) (_E _v9 1 (_V 3 0x230012f010c) (_V 12 0x18790803a84901de0ec03ed4003ae012bf70e2438fb5038307da800e682271c039603f5300e98b16b003902480ef0e2c0eeefc38a0124))) (_V 12 0x1cb47783a772d0800eb88285803ad012bf70e2438fb503833968400e642271c03963d4d900e50b16b0038f3968ef0e2c0eeefc38a0124)) (_J 35 (_V 3 0x2270123010b) (_J 35 (_E _v9 1 (_V 3 0x22e0123010c) (_J 17 (_V 3 0x22e0111010b) (_J 17 (_V 10 0x109e8803a8012bf70e2438fb5038306a5d00e580f95403942480ef0e44b16b0039007da800e340eeefc38a0124) (_V 10 0x4f4d783ae012bf70e2438fb503830352e80e600f95403942c5ac00e4489c70038d09e9af0e2c0eeefc38a0124)))) (_J 35 (_V 3 0x2290123011b) (_J 35 (_E _v13 1 (_V 3 0x22e0123011c) (_V 12 0xd4ba003ae012bf70e24352e803860e3ed40e0c6a5d0039b0352e80e5844c3c03942271110e4027a6bc38f07da800e340eeefc38a0124)) (_J 35 (_V 13 0x1c7da80eb2271c003a90d4ba00eb4c2c2503a3012bf70e2489c70038644e3800e6c38fb503810a59840e9889c44439009e9af0e3c0eeefc38a0124) (_J 35 (_E _v2 1 (_V 5 0x22e0123010301000114) (_E _v12 0 (_E (_s (_a _v3 (_m 4 _v6)) _v5) 10 (_V 9 0x830282f282e04051402141a140101161026) (_E _v4 0 (_E _v3 2 (_E _v6 2 (_V 9 0x20330431282f202e1002141a100101161426) (_E _v9 1 (_V 3 0x2340133010c) (_V 7 0x142810340832040501160426080b))) (_E _v10 (-1) (_V 6 0x10330431082f041a01160426) (_J 17 (_V 11 0x427a200eccd4ba003b2012bf70e246a5d003860e3ed40e0c79f24039410ad910e44b16b0039007da800e340eeefc38a0124) (_J 17 (_V 10 0x109e8803a8012bf70e2438fb5038306a5d00e580f95403942480ef0e44b16b0039007da800e340eeefc38a0124) (_V 11 0xc641ac0ece7a6bc03ae095fb80e248aa4a03834f4d780e0442b6443981f2a800e50058b580049101138e0012347777e038a0824))))) (_V 11 0x1526200ec46a5d003ae012bf70e27ccd02830d4ba00e040d4ba039603e5500e5089c44439009e9af0e3c0eeefc38a0124))) (_E _v3 2 (_V 13 0x8fd7de0e9d3f17003b084f4400ebc04afdc38927e2e00e1438fb50383427a200e6479f2403942c5ac00e3d29528038d47ebef0e2c0eeefc38a0124) (_E _v13 1 (_V 3 0x2310130011c) (_V 12 0xd4ba003b1012bf70e24352e803860e3ed40e0c6a5d0039b0352e80e5844c3c03942271110e4027a6bc38f07da800e340eeefc38a0124))))) (_J 35 (_Z 35 40) (_J 35 (_E _v3 3 (_V 7 0x1027082e1423040501160426080b) (_V 11 0x1a97400eb804afdc3890d4ba00e1838fb503830352e80e5844c3c03942271110e4027a6bc38f07da800e340eeefc38a0124)) (_J 35 (_Z 19 35) (_Z 20 35))))))))))))))) (_J 22 (_E _v3 2 (_V 8 0xe29142830270705011607260a0d180b) (_V 12 0x1a97403a9257ade0e9c04afdc3890352e80e1838fb503830352e80e581ce0e03942c5ac00e3ca45e4038d12bd6f0e2c0eeefc38a0124)) (_V 11 0xc76e600ea017b3c3584a705dbd30e251ce8903831a97400e584dea40394ddc5c00e3eb0e30038d02f6786b122c4aaaec38a0524)))) (_E _v15 (-1) (_J 34 (_Z 21 34) (_J 34 (_Z 34 37) (_J 34 (_V 5 0x1280c2701070122060b) (_J 34 (_V 4 0x428040701220326) (_J 34 (_V 5 0x827012501220114040b) (_J 34 (_V 6 0x1280427012501070122020b) (_J 34 (_V 3 0x22901220120) (_J 33 (_Z 21 33) (_J 33 (_Z 33 37) (_J 33 (_V 4 0x128010701210615) (_J 33 (_V 4 0x428040701210326) (_J 33 (_V 8 0x42901280225010702220121011e0215) (_J 33 (_V 5 0x1280125010701210215) (_J 33 (_V 4 0x42902220121011e) (_E _v9 1 (_V 9 0x42a0429012801250107022201210126020c) (_J 17 (_V 3 0x22a0111010b) (_J 17 (_E _v9 2 (_V 3 0x22b0111010c) (_E _v12 (-5) (_E _v15 (-3) (_J 18 (_V 8 0x502d14250c0728221421011814262012) (_J 18 (_E _v9 4 (_V 3 0x22e0112010c) (_E _v10 3 (_J 22 (_Z 21 22) (_J 22 (_V 11 0x427a200ebd2407783ae012bf70e2438fb5038306a5d00e580f95403942c5ac00e401f6a0038d2480ef0e2c0eeefc38a0124) (_J 22 (_V 11 0x427a200ebc104b78484ae0833c10e258edf303831a97400e586d14c039401367b4012400503880048d02096f09122c6888e438a0724) (_V 11 0xc76e600ebc1ea1f1584ae05dbd30e251ce8903831a97400e584dea40394ddc5c00e42b0e30038d03d43e2b122c4aaaec38a0524)))) (_J 22 (_Z 21 22) (_J 22 (_V 10 0x31906b03af095fb80e25c7da803840803470e6022a9283961f2a800e50058b5800490f0e4d80e347777e038a0824) (_J 22 (_V 10 0x4a532ab04af9f5b380e241e458280484b38b290e608aa4a03960211d28012505e40d80049012b46978123407eef5e048a8824) (_V 10 0x15ad9f704af2ede980e2408e744804843aa1dd0e6013ce603969bd4800e501bb8b8004900561c600123655576038a2824)))))) (_V 10 0x4f4d783ab012bf70e2438fb503830352e80e600f95403942c5ac00e4889c70038d09e9af0e2c0eeefc38a0124))) (_J 18 (_V 14 0x44e38004adfc97800eb004afdc3892271c00e1838fb5038389c7000e7d138e0039d7e4bc00e6818c6e03981311300e9947c1443922c5ac00e400eeefc38a0124) (_J 18 (_J 22 (_Z 21 22) (_J 22 (_V 13 0x213d10012b43cee2c389427a200e1ae4c3103830109e880127e13d10039d248ff80e5be84dc0394015597e3124809026f00490eb0cc00e34c222cc38a0d24) (_J 22 (_V 10 0x4afdc3890352e80e1c38fb503830352e80e580f95403943f182f0e48b16b003902c6a780e340eeefc38a0124) (_V 13 0x31db98012b4752c7c38963b7300e1805908ad0483018edcc0127f1db98039d491ff00e58063229804940b5ae71712481153730049002f96490123575569c38a1924)))) (_V 10 0x4f4d783ab012bf70e2438fb503830352e80e600f95403942c5ac00e4889c70038d09e9af0e2c0eeefc38a0124)))) (_E _v3 0 (_V 13 0x4fc5c00eb613d1003ace88d5e0eac04afdc38927e2e00e1438fb50383427a200e6479f2403942c5ac00e4129528038d7446af0e2c0eeefc38a0124) (_E _v13 0 (_V 3 0x22e012d011c) (_J 22 (_Z 21 22) (_J 22 (_E _v12 (-4) (_V 13 0x18c835812bc2480ef004ae257ee00e2409203bc048601c7da80120c1240778049bc641ac0e69d11abc39601fe77441250162d6000490350e540e35dddf8038a2024) (_E _v2 1 (_V 13 0x4fc5c00ec213d1003afe88d5e0eac04afdc3893621b40e0d09e88039927e2e00e01197dc03942c5ac00e4089c70038d7446af0e2c0eeefc38a0124) (_V 12 0x1300103a81c7da80ec0401a383ab012bf70e2438fb5038103161b0e580f95403942c5ac00e4058655038d0803470e2c0eeefc38a0124))) (_J 22 (_V 13 0xd4ba00eb9f8c1783ab012bf70e240d4ba03860e3ed40e0c1a974039b0352e80e581ce0e03942c5ac00e40a45e4038d3f182f0e2c0eeefc38a0124) (_V 13 0x27e2e00ebba235783ab012bf70e2427e2e03860e3ed40e0c4fc5c039b0352e80e583778203942c5ac00e4061e42038d7446af0e2c0eeefc38a0124)))))))) (_V 10 0x31906b03a8095fb80e253d35e038422a9280e0c42b6443981f2a800e50058b580049101138e0012347777e038a0824)))))))))))))))))) (_E _v3 0 (_V 14 0x248ff803aa0109e88012a63f5f783a7012bf70e249f8b803850e3ed40e0e13d10039f427a200e7479f2403942c5ac00e3d29528038d47ebef0e2c0eeefc38a0124) (_E _v13 0 (_V 3 0x22b012a011c) (_V 14 0x1c2a2683ab42b6440ea5d11abc3a80257ee0e249203bc3861c7da80e0c856c8839f10ad910e74e1513439b3cf9200e5162d6003902062910e341dddf838a0224)))))) (_E _v13 0 (_V 6 0x42802070105021c01180126) (_V 12 0x1138e003a8012bf70e2444e3803860e3ed40e0c89c70039b1138e00e605478c03942271110e4027a6bc38f0352e80e380eeefc38a0124))))) 37 ⟨⟨⟨⟨⟨f3.1,⟨f3.2,f4.1⟩⟩,⟨f4.2,⟨f5,f6.1⟩⟩⟩,⟨⟨f6.2,⟨f7,f8⟩⟩,⟨⟨f9,f10⟩,⟨f11.1,f11.2⟩⟩⟩⟩,⟨⟨⟨f13,⟨f14,f15⟩⟩,⟨⟨f16,f17⟩,⟨f18,f19.1⟩⟩⟩,⟨⟨f19.2,⟨f20,f21⟩⟩,⟨⟨f22,f26⟩,⟨f31.1,f31.2⟩⟩⟩⟩⟩,⟨⟨⟨⟨f32.1,⟨f32.2,f33.1⟩⟩,⟨⟨f33.2,f35.1⟩,⟨f35.2,f42⟩⟩⟩,⟨⟨f43,⟨f97,bad⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩,⟨⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem quC {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:wdd j a ρ τ y t φ) (lev:2 <= j):
 0  <=  217832*((8*a+20*ρ-8*τ))+2257344*(H)-255312*(y)-2257169*(τ)+2906816*((wci 2 τ))+76791*(i)+244671*(m)-933588*((a%2))-348376*(if (1:ℤ) <= a then (1:ℤ) else 0)+0:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl
 have hp:=s.umi
 have te:=info.floor.secondEven lev
 have f0:0 <= (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ/\0 <= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f2:0 <= (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)/\0 <= -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)):=by omega
 have f3:0 <= (a%2)-a+2*(a/2)/\0 <= -((a%2)-a+2*(a/2)):=by omega
 have f4:0 <= (a%2)/\0 <= 1-(a%2):=by omega
 have f5:0 <= a-(a%2):=by clear*-ha;omega
 have f6:0 <= 2*t-a-H-y/\0 <= -(2*t-a-H-y):=by clear*-tt0;omega
 have f7:0 <= a:=by clear*-ha;omega
 have f9:0 <= i:=by clear*-hn;omega
 have f10:0 <= m:=by clear*-mn;omega
 have f13:0 <= H:=by clear*-mh;omega
 have f14:0 <= (8*a+20*ρ-8*τ):=by clear*-d;omega
 have f15:0 <= (wci 2 τ):=by unfold wci ucQ;split_ifs<;>omega
 have f16:0 <= (wci 2 τ)-τ+2:=by unfold wci ucQ;split_ifs<;>omega
 have f17:0 <= 3-τ\/0 <= τ-5\/0 <= (wci 2 τ)-τ:=by unfold wci ucQ;split_ifs<;>omega
 have f19:0 <= y/\0 <= 1-y:=by clear*-hy;split_ifs at hy<;>omega
 have f20:0 <= -τ/\0 <= -y\/0 <= τ-1/\0 <= y-1:=by clear*-hy;split_ifs at hy<;>omega
 have f21:0 <= -τ\/0 <= (8*a+20*ρ-8*τ)+4*H-4*a+(-4)\/0 <= (8*a+20*ρ-8*τ)-a-16*τ-3*H+3\/0 <= (8*a+20*ρ-8*τ)-3*a-32*τ+5:=by clear*-hp;omega
 have f22:0 <= τ-1\/0 <= (8*a+20*ρ-8*τ)-a+0:=by clear*-pol;omega
 have f26:0 <= -a/\0 <= -(if (1:ℤ) <= a then (1:ℤ) else 0)\/0 <= a-1/\0 <= (if (1:ℤ) <= a then (1:ℤ) else 0)-1/\0 <= 1-(if (1:ℤ) <= a then (1:ℤ) else 0):=by split_ifs<;>omega
 have f27:0 <= 1-(if (1:ℤ) <= a then (1:ℤ) else 0):=by split_ifs<;>omega
 have f36:0 <= t-2*(t/2)/\0 <= -(t-2*(t/2)):=by clear*-te;omega
 have f97:0 <= 1-τ\/0 <= τ-3\/0 <= 1-t\/0 <= t-3\/0 <= 3-a-y\/0 <= a+y-5\/0 <= ρ-1\/0 <= -ρ-1\/0 <= -y-1\/0 <= y-2:=by have q0:=info.zfI lev;clear*-q0;by_contra! bad;apply q0<;>omega
 have f98:0 <= (wci 2 τ):=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 have f110:0 <= τ-2*(τ/2)/\0 <= 2*(τ/2)-τ:=by clear*-dv;omega
 have f111:0 <= 2*t-a-H-y/\0 <= a+H+y-2*t:=by have xx:=s.intt;clear*-xx;omega
 have f112:0 <= τ:=by exact s.ht
 have f113:0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0 <= 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear*-xx;omega
 have f114:0 <= t-2*(t/2)/\0 <= 2*(t/2)-t:=by have xx:=info.floor.secondEven lev;clear*-xx;omega
 have f104:0 <= 3-τ\/0 <= τ-5\/0 <= (wci 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 have f108:0 <= 7-τ\/0 <= τ-9\/0 <= (wci 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 by_contra! bad64
 have bad:0 <= -1-(217832*((8*a+20*ρ-8*τ))+2257344*(H)-255312*(y)-2257169*(τ)+2906816*((wci 2 τ))+76791*(i)+244671*(m)-933588*((a%2))-348376*(if (1:ℤ) <= a then (1:ℤ) else 0)+0):=by clear*-bad64;omega
 exact _go 120 (_B 7 (_B 3 (_B 1 (_L (a%2)) (_B 2 (_L (a)) (_L (a/2)))) (_B 5 (_B 4 (_L (t)) (_L (H))) (_B 6 (_L (y)) (_L (i))))) (_B 11 (_B 9 (_B 8 (_L (m)) (_L (ρ))) (_B 10 (_L (τ)) (_L (((wci 2 τ)))))) (_B 13 (_B 12 (_L (((if (1:ℤ) <= a then (1:ℤ) else 0)))) (_L (t/2))) (_B 14 (_L (τ/2)) (_L ((a+y+ρ-2*τ)/2)))))) (_B 19 (_B 9 (_B 4 (_B 2 (_B 1 (_L (_p (_a (_s _v0 _v1) (_m 2 _v2)))) (_L (_p (_g (_a (_s _v0 _v1) (_m 2 _v2)))))) (_B 3 (_L (_p _v0)) (_L (_p (_s (_n 1) _v0))))) (_B 6 (_B 5 (_L (_p (_s _v1 _v0))) (_L (_p (_s (_s (_s (_m 2 _v3) _v1) _v4) _v5)))) (_B 7 (_L (_p (_g (_s (_s (_s (_m 2 _v3) _v1) _v4) _v5)))) (_B 8 (_L (_p _v1)) (_L (_p _v6)))))) (_B 14 (_B 11 (_B 10 (_L (_p _v7)) (_L (_p _v4))) (_B 12 (_L (_p (_s (_a (_m 8 _v1) (_m 20 _v8)) (_m 8 _v9)))) (_B 13 (_L (_p _v10)) (_L (_p (_a (_s _v10 _v9) (_n 2))))))) (_B 16 (_B 15 (_L (_al (_p (_s (_n 3) _v9)) (_al (_p (_s _v9 (_n 5))) (_p (_s _v10 _v9))))) (_L (_p _v5))) (_B 17 (_L (_p (_s (_n 1) _v5))) (_B 18 (_L (_al (_bo (_p (_g _v9)) (_p (_g _v5))) (_bo (_p (_s _v9 (_n 1))) (_p (_s _v5 (_n 1)))))) (_L (_al (_p (_g _v9)) (_al (_p (_a (_s (_a (_s (_a (_m 8 _v1) (_m 20 _v8)) (_m 8 _v9)) (_m 4 _v4)) (_m 4 _v1)) (_g (_n 4)))) (_al (_p (_a (_s (_s (_s (_s (_a (_m 8 _v1) (_m 20 _v8)) (_m 8 _v9)) _v1) (_m 16 _v9)) (_m 3 _v4)) (_n 3))) (_p (_a (_s (_s (_s (_a (_m 8 _v1) (_m 20 _v8)) (_m 8 _v9)) (_m 3 _v1)) (_m 32 _v9)) (_n 5)))))))))))) (_B 28 (_B 23 (_B 21 (_B 20 (_L (_al (_p (_s _v9 (_n 1))) (_p (_a (_s (_s (_a (_m 8 _v1) (_m 20 _v8)) (_m 8 _v9)) _v1) (_n 0))))) (_L (_al (_bo (_p (_g _v1)) (_p (_g _v11))) (_bo (_p (_s _v1 (_n 1))) (_bo (_p (_s _v11 (_n 1))) (_p (_s (_n 1) _v11))))))) (_B 22 (_L (_p (_s (_n 1) _v11))) (_L (_p (_s _v3 (_m 2 _v12)))))) (_B 25 (_B 24 (_L (_p (_g (_s _v3 (_m 2 _v12))))) (_L (_p (_s _v9 (_m 2 _v13))))) (_B 26 (_L (_p (_s (_m 2 _v13) _v9))) (_B 27 (_L (_p (_s (_s (_a (_a _v1 _v5) _v8) (_m 2 _v9)) (_m 2 _v14)))) (_L (_p (_s (_m 2 _v14) (_s (_a (_a _v1 _v5) _v8) (_m 2 _v9))))))))) (_B 33 (_B 30 (_B 29 (_L (_p (_s (_g (_n 1)) (_a (_s (_s (_a (_a (_a (_s (_s (_a (_m 217832 (_s (_a (_m 8 _v1) (_m 20 _v8)) (_m 8 _v9))) (_m 2257344 _v4)) (_m 255312 _v5)) (_m 2257169 _v9)) (_m 2906816 _v10)) (_m 76791 _v6)) (_m 244671 _v7)) (_m 933588 _v0)) (_m 348376 _v11)) (_n 0))))) (_L _0)) (_B 31 (_L _0) (_B 32 (_L _0) (_L _0)))) (_B 35 (_B 34 (_L _0) (_L _0)) (_B 36 (_L _0) (_B 37 (_L _0) (_L _0))))))) (_J 20 (_J 17 (_V 11 0x12bf70e2038fb503840550d80e7438fb5039403e5500e7889c4443912c5ac00e300d4ba038b2271c00e280eeefc389011c) (_J 18 (_Z 17 18) (_J 18 (_E _v13 0 (_V 3 0x21f01110119) (_E _v12 0 (_V 6 0x420010701050217011e010a) (_V 13 0x89c7000e8004afdc3882271c00e1838fb5038444e3800e5815436039d30b0940e50995c403902271110e3427a6bc38c0352e80e2c0eeefc389011c))) (_J 18 (_V 11 0x12bf70e2038fb503840550d80e742bafb03940352e80e484af5bc39103e5500e40b16b0038c2c6a780e280eeefc389011c) (_V 11 0x12bf70e2027e2e03870e3ed40e0c15436039d0352e80e491fafbc39103e5500e40b16b0038c2271c00e280eeefc389011c))))) (_J 17 (_E _v3 0 (_V 5 0x22001050114010f010a) (_J 19 (_Z 17 19) (_E _v12 0 (_V 3 0x22101200117) (_E (_s (_a (_a _v1 _v5) _v8) (_m 2 _v9)) 2 (_V 13 0x26e68e012881bfc6c004a10f3b8b0e2006ff1b00486b930c40e0c0dfe3600496451af80e5529528039305a398dd1245eff44038f02409bc01230c222cc3890d1c) (_E _v14 1 (_V 14 0x1cb42003a389c7000e8404afdc3882271c00e1838fb5038344e3800e581543603957e4b110e444c44c038f2c5ac00e3018c6e038b3968400e6c0eeefc389011c) (_V 12 0x213d1003a30f3b8b0e22e4c310383451af80e549f8b80393751f300e7c0555837449102409bc0123006ff1b0048a427a200e68c222cc3890d1c)))))) (_J 18 (_Z 17 18) (_J 18 (_E _v13 0 (_V 3 0x22001110119) (_E _v2 0 (_E _v12 0 (_V 6 0x422010502170114011f010a) (_E _v8 0 (_V 14 0xac355504a3044e380012881138b4404a1095fb80e20044e380048602990d28120c089c7000496022716881200aa1b003950132b8801240058b580048c3d08510e2c7777e0389081c) (_E _v13 1 (_V 14 0x856c883a4427a200e8da974003a2012bf70e206a5d003860e3ed40e0cd4ba003960550d80e5479f2403902c5ac00e341f6a0038a10ad910e640eeefc389011c) (_J 14 (_V 3 0x224010e0118) (_J 14 (_V 14 0x2271c003a244e3800e8404afdc3882271c00e18c2c25038344e3800e5889c7003800550d80e54995c4039009e9af0e38b16b0038d0352e80e2c0eeefc389011c) (_V 11 0xc641ac0e8c257ee038871f6a00e0caa1b0039e4f4d780e507caa003900162d600123842b64438b01138e0012287777e0389081c)))))) (_E _v3 2 (_E _v3 1 (_V 7 0x2230221010501020101011f010a) (_E _v8 0 (_V 7 0x14240822102004050112041f0818) (_J 14 (_E _v13 1 (_V 14 0x856c883a5427a200e9062c3603a31c7da80e8404afdc3880c586c0e1838fb503810550d80e5440f6f03902c5ac00e3458655038a10ad910e640eeefc389011c) (_V 3 0x225010e0118)) (_J 14 (_E _v13 2 (_V 3 0x225010e0119) (_V 14 0x4f4d783a501e6680e8871f6a03a1012bf70e23ccd02850e3ed40e041543603950352e80e480bc8703902c5ac00e3458655038a09e9af0e600eeefc389011c)) (_V 13 0xc641ac0e911549403a2e3ed400e84257ee038822a9280e15c7da803812a86c00e540dfaa039f0162d600123842b64438b0136372812287777e0389081c))))) (_E _v12 1 (_V 3 0x22301220117) (_V 13 0x352e800e8c04afdc3880d4ba00e1838fb503831a97400e581543603950352e80e4844c3c03902271110e3427a6bc38c07da800e280eeefc389011c))))) (_J 18 (_E _v13 0 (_V 3 0x22001110119) (_V 12 0x95eb783a0012bf70e2038fb503830550d80e540d4ba03940352e80e480f95403902c5ac00e30b1a9e038a12bd6f0e600eeefc389011c)) (_V 11 0x12bf70e2038fb503830550d80e7827e2e03940352e80e491fafbc39103e5500e40b16b0038c2271c00e280eeefc389011c)))))) 29 ⟨⟨⟨⟨⟨f3.1,f3.2⟩,⟨f4.1,f4.2⟩⟩,⟨⟨f5,f6.1⟩,⟨f6.2,⟨f7,f9⟩⟩⟩⟩,⟨⟨⟨f10,f13⟩,⟨f14,⟨f15,f16⟩⟩⟩,⟨⟨f17,f19.1⟩,⟨f19.2,⟨f20,f21⟩⟩⟩⟩⟩,⟨⟨⟨⟨f22,f26⟩,⟨f27,f36.1⟩⟩,⟨⟨f36.2,f110.1⟩,⟨f110.2,⟨f113.1,f113.2⟩⟩⟩⟩,⟨⟨⟨bad,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem qxQ {j:ℕ} (lev:2<=j):
 zj9 ⟨217832,2257344,0,-255312,-2257169,2906816,0⟩ wgO 2 5 j:=by
 intro k a H ρ τ y t φ i m site div pole info
 have cap:=site.kind
 have par:0<=a%2:=Int.emod_nonneg _ (by decide)
 have fi:=site.nn
 have fm:=site.mn
 interval_cases k
 ·have p:=zKo lev site div pole info
  norm_num [wgS,wgO,Rate.pen,Rate.node] at p ⊢
  linarith only[p,par,fi,fm]
 ·have p:=qvl site div info lev
  norm_num [wgO,Rate.pen,Rate.node,Mix.eval] at p ⊢
  linarith only[p]
 ·have p:=quC site div info lev
  by_cases ap:1<=a<;>norm_num [wgO,Rate.pen,Rate.node,Mix.eval,ap] at p ⊢<;>linarith only[p]
 ·have p:=zKo lev site div pole info
  norm_num [wgS,wgO,Rate.pen,Rate.node] at p ⊢
  linarith only[p,par,fi,fm]
 ·have p:=zKo lev site div pole info
  norm_num [wgS,wgO,Rate.pen,Rate.node] at p ⊢
  linarith only[p,par,fi,fm]
def wgL:Rate:=⟨6291243,2984490,3936928,913588,76791,344000,244671⟩
private theorem qvO {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:wdd j a ρ τ y t φ) (lev:j=1):
 0  <=  316136*((8*a+20*ρ-8*τ))+1470912*(H)+315511*(y)-1472734*(τ)+5000*((wci 2 τ))+1562000*(φ)+76791*(i)+244671*(m)-913588*((a%2))+2984490:=by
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
 have f0:0 <= (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ/\0 <= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f1:0 <= (a+y+ρ-2*τ)-a-y-ρ+2*τ/\0 <= -((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
 have f2:0 <= (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)/\0 <= -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)):=by omega
 have f3:0 <= (a%2)-a+2*(a/2)/\0 <= -((a%2)-a+2*(a/2)):=by omega
 have f4:0 <= (a%2)/\0 <= 1-(a%2):=by omega
 have f5:0 <= a-(a%2):=by clear*-ha;omega
 have f6:0 <= 2*t-a-H-y/\0 <= -(2*t-a-H-y):=by clear*-tt0;omega
 have f7:0 <= a:=by clear*-ha;omega
 have f8:0 <= τ:=by clear*-ht;omega
 have f9:0 <= i:=by clear*-hn;omega
 have f10:0 <= m:=by clear*-mn;omega
 have f11:0 <= τ-2*(τ/2)/\0 <= -(τ-2*(τ/2)):=by clear*-dv;omega
 have f12:0 <= (ρ)-2*(ρ/2)/\0 <= 1-(ρ)+2*(ρ/2):=by omega
 have f13:0 <= H+1:=by clear*-mh;omega
 have f14:0 <= (8*a+20*ρ-8*τ)+8:=by clear*-d;omega
 have f15:0 <= (wci 2 τ):=by unfold wci ucQ;split_ifs<;>omega
 have f16:0 <= (wci 2 τ)-τ+2:=by unfold wci ucQ;split_ifs<;>omega
 have f19:0 <= y/\0 <= 1-y:=by clear*-hy;split_ifs at hy<;>omega
 have f20:0 <= -τ/\0 <= -y\/0 <= τ-1/\0 <= y-1:=by clear*-hy;split_ifs at hy<;>omega
 have f21:0 <= -τ\/0 <= (8*a+20*ρ-8*τ)+4*H-4*a+12\/0 <= (8*a+20*ρ-8*τ)-a-16*τ-3*H+11\/0 <= (8*a+20*ρ-8*τ)-3*a-32*τ+15:=by clear*-hp;omega
 have f23:0 <= -τ\/0 <= (8*a+20*ρ-8*τ)-a\/0 <= (8*a+20*ρ-8*τ)-4*a+4*H+(12):=by clear*-pol;omega
 have f24:0 <= (8*a+20*ρ-8*τ)-a+11\/0 <= (8*a+20*ρ-8*τ)-4*a+4*H+(12):=by clear*-pol;omega
 have f26:0 <= (8*a+20*ρ-8*τ)+7\/0 <= H-a-1/\0 <= τ-1:=by clear*-d pos;omega
 have f27:0 <= (8*a+20*ρ-8*τ)-(-3)\/0 <= (-5)-(8*a+20*ρ-8*τ)\/0 <= τ-(1)\/0 <= (-1)-τ\/0 <= a-(8)\/0 <= (6)-a\/0 <= H-5:=by clear*-first;omega
 have f31:0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0 <= -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=by clear*-ze;omega
 have f32:0 <= (t)-2*(t/2)/\0 <= 1-(t)+2*(t/2):=by omega
 have f33:0 <= φ+t-2*(t/2):=by clear*-floor0;omega
 have f34:0 <= φ+1:=by clear*-floor0;omega
 have f39:0 <= (3*a+1)-(3*a+1)/\0 <= -((3*a+1)-(3*a+1)):=by omega
 have f40:0 <= (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)/\0 <= -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)):=by omega
 have f41:0 <= (t+4*τ-y)-(t+4*τ-y)/\0 <= -((t+4*τ-y)-(t+4*τ-y)):=by omega
 have f42:0 <= (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))/\0 <= -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))):=by omega
 have f45:0 <= -τ\/0 <= -t-1\/0 <= 1-a-ρ-6*τ\/0 <= -(4*a+3*y+4*ρ+1)-1\/0 <= -(t+4*τ-y)-1\/0 <= -(t+4*τ-y+(a+y+ρ-2*τ))-1\/0 <= (a+y+ρ-2*τ)\/0 <= 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1)\/0 <= 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1)\/0 <= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y)\/0 <= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ))\/0 <= φ+(a+y+ρ-2*τ):=by
  clear*-info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).second lev
   simp only[zz,wd1,wfi,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98:0 <= (wci 2 τ):=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 have f110:0 <= τ-2*(τ/2)/\0 <= 2*(τ/2)-τ:=by clear*-dv;omega
 have f111:0 <= 2*t-a-H-y/\0 <= a+H+y-2*t:=by have xx:=s.intt;clear*-xx;omega
 have f112:0 <= τ:=by exact s.ht
 have f113:0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0 <= 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear*-xx;omega
 have f104:0 <= 3-τ\/0 <= τ-5\/0 <= (wci 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 have f108:0 <= 7-τ\/0 <= τ-9\/0 <= (wci 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 by_contra! bad64
 have bad:0 <= -1-(316136*((8*a+20*ρ-8*τ))+1470912*(H)+315511*(y)-1472734*(τ)+5000*((wci 2 τ))+1562000*(φ)+76791*(i)+244671*(m)-913588*((a%2))+2984490):=by clear*-bad64;omega
 obtain hh0|hh0:=lt_or_ge t 0
 ·linarith only[f13,f19,f6,f7,hh0]
 ·obtain f20|f20:=f20
  ·obtain hh2|hh2:=lt_or_ge (t/2) 0
   ·linarith only[f32,hh0,hh2]
   ·obtain f26|f26:=f26
    ·obtain hh4|hh4:=lt_or_ge ρ 0
     ·obtain hh5|hh5:=lt_or_ge (ρ/2) 0
      ·obtain hh6|hh6:=lt_or_ge φ 0
       ·obtain hh7|hh7:=lt_or_ge a 2
        ·linarith only[f26,f8,hh4,hh7]
        ·obtain hh8|hh8:=lt_or_ge ((a+y+ρ-2*τ)/2) 1
         ·linarith only[f19,f20,f26,f31,hh7,hh8]
         ·obtain hh9|hh9:=lt_or_ge (2*a+5*ρ-2*τ) 1
          ·obtain hh10|hh10:=lt_or_ge ρ (-1)
           ·obtain f24|f24:=f24
            ·obtain hh12|hh12:=lt_or_ge t 2
             ·linarith only[f13,f19,f26,f6,f8,hh10,hh12]
             ·obtain hh13|hh13:=lt_or_ge (t/2) 1
              ·linarith only[f32,hh12,hh13]
              ·obtain hh14|hh14:=lt_or_ge (2*a+5*ρ-2*τ) (-1)
               ·linarith only[f26,hh14]
               ·obtain hh15|hh15:=lt_or_ge ((a+y+ρ-2*τ)/2) 2
                ·linarith only[f19,f20,f26,f31,hh10,hh15]
                ·obtain hh16|hh16:=lt_or_ge (ρ/2) (-1)
                 ·obtain f27|f27|f27|f27|f27|f27|f27:=f27
                  ·obtain hh18|hh18:=lt_or_ge (a/2) 4
                   ·linarith only[f12,f27,f3,f4,f8,hh16,hh18]
                   ·obtain hh19|hh19:=lt_or_ge t 4
                    ·linarith only[f13,f19,f3,f4,f6,hh18,hh19]
                    ·obtain hh20|hh20:=lt_or_ge (t/2) 2
                     ·linarith only[f32,hh19,hh20]
                     ·obtain hh21|hh21:=lt_or_ge (a/2) 5
                      ·linarith only[bad,f98,f10,f20,f27,f3,f33,f4,f6,f9,hh20,hh21,hh6]
                      ·obtain hh22|hh22:=lt_or_ge H 0
                       ·obtain hh23|hh23:=lt_or_ge (a/2) 6
                        ·obtain hh24|hh24:=lt_or_ge ρ (-4)
                         ·linarith only[f27,f3,f4,f8,hh23,hh24]
                         ·linarith only[bad,f98,f10,f20,f3,f33,f6,f9,hh20,hh21,hh22,hh24,hh6]
                        ·linarith only[f24,f3,f4,hh23,hh9]
                       ·linarith only[bad,f98,f10,f19,f20,f24,f3,f34,f4,f9,hh21,hh22]
                  ·linarith only[f27,hh14]
                  ·linarith only[f20,f27]
                  ·linarith only[f27,f8]
                  ·obtain hh18|hh18:=lt_or_ge (a/2) 4
                   ·linarith only[f27,f3,f4,hh18]
                   ·obtain hh19|hh19:=lt_or_ge (t/2) 2
                    ·linarith only[f13,f19,f27,f32,f6,hh19]
                    ·obtain hh20|hh20:=lt_or_ge ρ (-4)
                     ·linarith only[f24,f8,hh20,hh9]
                     ·linarith only[bad,f98,f10,f20,f24,f33,f4,f6,f9,hh19,hh20,hh6]
                  ·linarith only[f12,f26,f27,f8,hh16]
                  ·linarith only[bad,f98,f10,f19,f20,f26,f27,f34,f4,f9]
                 ·linarith only[bad,f98,f10,f12,f13,f20,f31,f34,f4,f8,f9,hh15,hh16]
            ·first | linarith only[bad,f98,f10,f19,f24,f26,f34,f4,f8,f9,hh10] | (unfold wci ucQ at bad64;split_ifs at bad64<;>omega)
           ·linarith only[bad,f98,f10,f13,f20,f31,f34,f4,f8,f9,hh10,hh8]
          ·linarith only[bad,f98,f10,f13,f19,f20,f34,f4,f9,hh9]
       ·obtain hh7|hh7:=lt_or_ge a 2
        ·linarith only[f26,f8,hh4,hh7]
        ·obtain hh8|hh8:=lt_or_ge t 1
         ·linarith only[f13,f19,f6,hh7,hh8]
         ·obtain hh9|hh9:=lt_or_ge (a/2) 1
          ·linarith only[f3,f4,hh7,hh9]
          ·obtain hh10|hh10:=lt_or_ge ((a+y+ρ-2*τ)/2) 1
           ·linarith only[bad,f98,f10,f19,f20,f26,f3,f31,f6,f9,hh10,hh6,hh8,hh9]
           ·obtain hh11|hh11:=lt_or_ge (a/2) 2
            ·linarith only[bad,f98,f10,f13,f20,f3,f31,f4,f8,f9,hh10,hh11,hh6]
            ·obtain hh12|hh12:=lt_or_ge t 2
             ·linarith only[f13,f19,f3,f4,f6,hh11,hh12]
             ·obtain f24|f24:=f24
              ·obtain hh14|hh14:=lt_or_ge (t/2) 1
               ·linarith only[f32,hh12,hh14]
               ·obtain hh15|hh15:=lt_or_ge a 5
                ·linarith only[bad,f98,f10,f20,f26,f3,f6,f9,hh11,hh12,hh15,hh6]
                ·obtain hh16|hh16:=lt_or_ge ((a+y+ρ-2*τ)/2) 2
                 ·linarith only[f19,f20,f26,f31,hh15,hh16]
                 ·obtain hh17|hh17:=lt_or_ge (2*a+5*ρ-2*τ) 0
                  ·obtain f27|f27|f27|f27|f27|f27|f27:=f27
                   ·linarith only[f27,hh17]
                   ·linarith only[f20,f24,f27,f31,f8,hh16]
                   ·linarith only[f20,f27]
                   ·linarith only[f27,f8]
                   ·linarith only[f24,f27,hh17]
                   ·linarith only[bad,f98,f10,f13,f20,f27,f31,f4,f8,f9,hh16,hh6]
                   ·linarith only[bad,f98,f10,f19,f20,f26,f27,f4,f9,hh6]
                  ·linarith only[bad,f98,f10,f13,f19,f20,f4,f9,hh17,hh6]
              ·linarith only[bad,f98,f10,f19,f20,f24,f26,f3,f6,f9,hh11,hh12,hh6]
      ·linarith only[f12,hh4,hh5]
     ·linarith only[bad,f98,f10,f20,f34,f4,f6,f7,f9,hh0,hh4]
    ·linarith only[f20,f26]
  ·obtain f26|f26:=f26
   ·obtain hh3|hh3:=lt_or_ge (τ/2) 1
    ·linarith only[f11,f20,hh3]
    ·obtain f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45:=f45
     ·linarith only[f20,f45]
     ·linarith only[f45,hh0]
     ·linarith only[f11,f26,f45,f7,hh3]
     ·linarith only[f11,f20,f26,f45,f7,hh3]
     ·linarith only[f11,f19,f45,hh0,hh3]
     ·linarith only[f11,f26,f45,f7,hh0,hh3]
     ·obtain hh5|hh5:=lt_or_ge t 2
      ·linarith only[bad,f98,f10,f11,f13,f19,f34,f4,f45,f6,f9,hh3,hh5]
      ·obtain hh6|hh6:=lt_or_ge (t/2) 1
       ·linarith only[f32,hh5,hh6]
       ·obtain f23|f23|f23:=f23
        ·linarith only[f20,f23]
        ·obtain hh8|hh8:=lt_or_ge a 4
         ·linarith only[bad,f98,f10,f11,f19,f33,f4,f45,f6,f9,hh3,hh5,hh6,hh8]
         ·obtain hh9|hh9:=lt_or_ge (a/2) 2
          ·linarith only[f3,f4,hh8,hh9]
          ·obtain f21|f21|f21|f21:=f21
           ·linarith only[f20,f21]
           ·obtain hh11|hh11:=lt_or_ge t 3
            ·linarith only[bad,f98,f10,f13,f19,f21,f3,f33,f45,f6,f9,hh11,hh6,hh9]
            ·obtain hh12|hh12:=lt_or_ge ((a+y+ρ-2*τ)/2) 1
             ·obtain hh13|hh13:=lt_or_ge t 4
              ·obtain hh14|hh14:=lt_or_ge ρ 0
               ·linarith only[f13,f20,f23,f31,f6,hh12,hh13,hh14]
               ·linarith only[bad,f98,f10,f13,f19,f34,f4,f45,f6,f9,hh11,hh14]
              ·linarith only[bad,f98,f10,f19,f21,f23,f34,f4,f45,f6,f9,hh13]
             ·linarith only[bad,f98,f10,f11,f13,f19,f21,f31,f34,f4,f9,hh12,hh3]
           ·first | linarith only[bad,f98,f10,f11,f13,f21,f33,f34,f4,f6,f9,hh3,hh6] | (unfold wci ucQ at bad64;split_ifs at bad64<;>omega)
           ·linarith only[bad,f98,f10,f11,f13,f19,f21,f3,f33,f4,f6,f9,hh3,hh6,hh9]
        ·obtain hh8|hh8:=lt_or_ge a 4
         ·linarith only[bad,f98,f10,f11,f19,f33,f4,f45,f6,f9,hh3,hh5,hh6,hh8]
         ·obtain hh9|hh9:=lt_or_ge (a/2) 2
          ·linarith only[f3,f4,hh8,hh9]
          ·obtain hh10|hh10:=lt_or_ge t 3
           ·linarith only[bad,f98,f10,f13,f19,f23,f3,f33,f45,f6,f9,hh10,hh6,hh9]
           ·obtain hh11|hh11:=lt_or_ge ((a+y+ρ-2*τ)/2) 1
            ·obtain hh12|hh12:=lt_or_ge τ 3
             ·linarith only[bad,f98,f10,f20,f23,f3,f31,f34,f9,hh11,hh12,hh8,hh9]
             ·obtain hh13|hh13:=lt_or_ge (τ/2) 2
              ·linarith only[f11,hh12,hh13]
              ·linarith only[bad,f98,f10,f11,f13,f19,f23,f34,f4,f45,f9,hh13]
            ·linarith only[bad,f98,f10,f11,f13,f19,f23,f31,f34,f4,f9,hh11,hh3]
     ·obtain hh5|hh5:=lt_or_ge ρ 1
      ·obtain f23|f23|f23:=f23
       ·linarith only[f20,f23]
       ·linarith only[bad,f98,f10,f11,f13,f19,f23,f4,f45,f6,f9,hh3,hh5]
       ·obtain hh7|hh7:=lt_or_ge φ 2
        ·linarith only[bad,f98,f10,f11,f19,f26,f4,f45,f6,f9,hh3,hh5,hh7]
        ·first | linarith only[bad,f98,f10,f11,f20,f23,f26,f4,f9,hh3,hh5,hh7] | (unfold wci ucQ at bad64;split_ifs at bad64<;>omega)
      ·linarith only[bad,f98,f10,f13,f19,f26,f45,f5,f6,f7,f9,hh5]
     ·linarith only[bad,f98,f10,f11,f13,f20,f26,f4,f45,f6,f9,hh0,hh3]
     ·obtain f24|f24:=f24
      ·obtain f23|f23|f23:=f23
       ·linarith only[f20,f23]
       ·linarith only[bad,f98,f10,f11,f13,f19,f23,f34,f4,f45,f9,hh3]
       ·linarith only[bad,f98,f10,f11,f13,f19,f23,f24,f4,f45,f9,hh3]
      ·linarith only[bad,f98,f10,f11,f13,f19,f24,f26,f4,f45,f9,hh3]
     ·linarith only[bad,f98,f10,f11,f13,f19,f26,f4,f45,f9,hh3]
     ·obtain f23|f23|f23:=f23
      ·linarith only[f20,f23]
      ·obtain hh6|hh6:=lt_or_ge (2*a+5*ρ-2*τ) 1
       ·linarith only[bad,f98,f10,f11,f13,f19,f23,f4,f45,f9,hh3,hh6]
       ·obtain f21|f21|f21|f21:=f21
        ·linarith only[f20,f21]
        ·obtain hh8|hh8:=lt_or_ge (a/2) 2
         ·obtain hh9|hh9:=lt_or_ge t 2
          ·linarith only[bad,f98,f10,f11,f13,f19,f4,f45,f6,f9,hh3,hh6,hh9]
          ·linarith only[bad,f98,f10,f11,f19,f23,f3,f4,f45,f6,f9,hh3,hh8,hh9]
         ·obtain hh9|hh9:=lt_or_ge ρ 0
          ·linarith only[bad,f98,f10,f11,f20,f21,f23,f34,f4,f9,hh3,hh9]
          ·linarith only[bad,f98,f10,f13,f19,f23,f3,f4,f45,f9,hh8,hh9]
        ·linarith only[bad,f98,f10,f11,f13,f19,f21,f34,f4,f45,f9,hh3]
        ·linarith only[bad,f98,f10,f11,f13,f19,f21,f34,f4,f45,f9,hh3]
      ·obtain hh6|hh6:=lt_or_ge H 0
       ·obtain hh7|hh7:=lt_or_ge a 1
        ·linarith only[bad,f98,f10,f11,f13,f19,f26,f45,f5,f9,hh3,hh7]
        ·obtain hh8|hh8:=lt_or_ge t 1
         ·linarith only[f13,f20,f6,hh7,hh8]
         ·obtain hh9|hh9:=lt_or_ge (a/2) 1
          ·linarith only[f19,f3,f4,f6,hh6,hh8,hh9]
          ·obtain hh10|hh10:=lt_or_ge a 3
           ·linarith only[bad,f98,f10,f11,f13,f19,f23,f3,f45,f9,hh10,hh3,hh9]
           ·obtain hh11|hh11:=lt_or_ge t 2
            ·linarith only[f13,f20,f6,hh10,hh11]
            ·obtain hh12|hh12:=lt_or_ge (a/2) 2
             ·linarith only[f19,f3,f4,f6,hh11,hh12,hh6]
             ·obtain hh13|hh13:=lt_or_ge t 3
              ·linarith only[bad,f98,f10,f11,f13,f19,f23,f3,f45,f6,f9,hh12,hh13,hh3]
              ·linarith only[bad,f98,f10,f19,f23,f34,f4,f45,f6,f9,hh13,hh6]
       ·obtain hh7|hh7:=lt_or_ge (2*a+5*ρ-2*τ) (-1)
        ·linarith only[f26,hh7]
        ·obtain hh8|hh8:=lt_or_ge (a/2) 1
         ·linarith only[bad,f98,f10,f11,f19,f26,f3,f4,f45,f9,hh3,hh6,hh8]
         ·linarith only[bad,f98,f10,f11,f19,f23,f3,f4,f45,f9,hh3,hh6,hh8]
   ·obtain hh3|hh3:=lt_or_ge (τ/2) 1
    ·linarith only[f11,f20,hh3]
    ·obtain f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45:=f45
     ·linarith only[f20,f45]
     ·linarith only[f45,hh0]
     ·linarith only[f11,f14,f45,f7,hh3]
     ·linarith only[f11,f14,f20,f45,f7,hh3]
     ·linarith only[f11,f19,f26,f45,f6,f7,hh3]
     ·linarith only[f11,f14,f20,f26,f45,f6,f7,hh3]
     ·linarith only[bad,f98,f10,f11,f14,f19,f26,f34,f4,f45,f9,hh3]
     ·linarith only[bad,f98,f10,f11,f14,f19,f26,f45,f5,f6,f7,f9,hh3]
     ·linarith only[bad,f98,f10,f11,f14,f20,f26,f4,f45,f6,f7,f9,hh3]
     ·linarith only[bad,f98,f10,f11,f14,f19,f26,f4,f45,f7,f9,hh3]
     ·linarith only[bad,f98,f10,f11,f14,f19,f26,f4,f45,f7,f9,hh3]
     ·linarith only[bad,f98,f10,f11,f14,f19,f26,f4,f45,f7,f9,hh3]
private theorem qqo {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:wdd j a ρ τ y t φ) (lev:j=1):
 0  <=  316136*((8*a+20*ρ-8*τ))+1470912*(H)+315511*(y)-1472734*(τ)+5000*((wci 2 τ))+1562000*(φ)+76791*(i)+244671*(m)-913588*((a%2))-344000*(if (1:ℤ) <= a then (1:ℤ) else 0)+0:=by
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
 have f0:0 <= (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ/\0 <= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f1:0 <= (a+y+ρ-2*τ)-a-y-ρ+2*τ/\0 <= -((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
 have f2:0 <= (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)/\0 <= -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)):=by omega
 have f3:0 <= (a%2)-a+2*(a/2)/\0 <= -((a%2)-a+2*(a/2)):=by omega
 have f4:0 <= (a%2)/\0 <= 1-(a%2):=by omega
 have f5:0 <= a-(a%2):=by clear*-ha;omega
 have f6:0 <= 2*t-a-H-y/\0 <= -(2*t-a-H-y):=by clear*-tt0;omega
 have f7:0 <= a:=by clear*-ha;omega
 have f8:0 <= τ:=by clear*-ht;omega
 have f9:0 <= i:=by clear*-hn;omega
 have f10:0 <= m:=by clear*-mn;omega
 have f11:0 <= τ-2*(τ/2)/\0 <= -(τ-2*(τ/2)):=by clear*-dv;omega
 have f13:0 <= H:=by clear*-mh;omega
 have f14:0 <= (8*a+20*ρ-8*τ):=by clear*-d;omega
 have f15:0 <= (wci 2 τ):=by unfold wci ucQ;split_ifs<;>omega
 have f16:0 <= (wci 2 τ)-τ+2:=by unfold wci ucQ;split_ifs<;>omega
 have f19:0 <= y/\0 <= 1-y:=by clear*-hy;split_ifs at hy<;>omega
 have f20:0 <= -τ/\0 <= -y\/0 <= τ-1/\0 <= y-1:=by clear*-hy;split_ifs at hy<;>omega
 have f21:0 <= -τ\/0 <= (8*a+20*ρ-8*τ)+4*H-4*a+(-4)\/0 <= (8*a+20*ρ-8*τ)-a-16*τ-3*H+3\/0 <= (8*a+20*ρ-8*τ)-3*a-32*τ+5:=by clear*-hp;omega
 have f22:0 <= τ-1\/0 <= (8*a+20*ρ-8*τ)-a+0:=by clear*-pol;omega
 have f26:0 <= -a/\0 <= -(if (1:ℤ) <= a then (1:ℤ) else 0)\/0 <= a-1/\0 <= (if (1:ℤ) <= a then (1:ℤ) else 0)-1/\0 <= 1-(if (1:ℤ) <= a then (1:ℤ) else 0):=by split_ifs<;>omega
 have f27:0 <= 1-(if (1:ℤ) <= a then (1:ℤ) else 0):=by split_ifs<;>omega
 have f28:0 <= (8*a+20*ρ-8*τ)-1\/0 <= -τ\/0 <= H-a-1:=by clear*-pos d;omega
 have f35:0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0 <= -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=by clear*-ze;omega
 have f36:0 <= (t)-2*(t/2)/\0 <= 1-(t)+2*(t/2):=by omega
 have f37:0 <= φ+t-2*(t/2):=by clear*-floor0;omega
 have f38:0 <= φ+1:=by clear*-floor0;omega
 have f39:0 <= ((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2)/\0 <= 1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2):=by omega
 have f40:0 <= ((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)/\0 <= -(((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)):=by omega
 have f42:0 <= (((a+y+ρ-2*τ+t)/2)+t)-2*(((a+y+ρ-2*τ+t)/2+t)/2)/\0 <= 1-(((a+y+ρ-2*τ+t)/2)+t)+2*(((a+y+ρ-2*τ+t)/2+t)/2):=by omega
 have f43:0 <= (3*a+1)-(3*a+1)/\0 <= -((3*a+1)-(3*a+1)):=by omega
 have f44:0 <= (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)/\0 <= -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)):=by omega
 have f45:0 <= (t+4*τ-y)-(t+4*τ-y)/\0 <= -((t+4*τ-y)-(t+4*τ-y)):=by omega
 have f46:0 <= (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))/\0 <= -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))):=by omega
 have f48:0 <= -τ\/0 <= -t-1\/0 <= 1-a-ρ-6*τ\/0 <= -(4*a+3*y+4*ρ+1)-1\/0 <= -(t+4*τ-y)-1\/0 <= -(t+4*τ-y+(a+y+ρ-2*τ))-1\/0 <= (a+y+ρ-2*τ)+t\/0 <= 2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t:=by
  clear*-info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.2
   simp only[zz,wd1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f49:0 <= -τ\/0 <= -t-1\/0 <= 1-a-ρ-6*τ\/0 <= -(4*a+3*y+4*ρ+1)-1\/0 <= -(t+4*τ-y)-1\/0 <= -(t+4*τ-y+(a+y+ρ-2*τ))-1\/0 <= (a+y+ρ-2*τ)\/0 <= 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1)\/0 <= 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1)\/0 <= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y)\/0 <= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ))\/0 <= φ+(a+y+ρ-2*τ):=by
  clear*-info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).second lev
   simp only[zz,wd1,wfi,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98:0 <= (wci 2 τ):=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 have f110:0 <= τ-2*(τ/2)/\0 <= 2*(τ/2)-τ:=by clear*-dv;omega
 have f111:0 <= 2*t-a-H-y/\0 <= a+H+y-2*t:=by have xx:=s.intt;clear*-xx;omega
 have f112:0 <= τ:=by exact s.ht
 have f113:0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0 <= 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear*-xx;omega
 have f104:0 <= 3-τ\/0 <= τ-5\/0 <= (wci 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 have f108:0 <= 7-τ\/0 <= τ-9\/0 <= (wci 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 by_contra! bad64
 have bad:0 <= -1-(316136*((8*a+20*ρ-8*τ))+1470912*(H)+315511*(y)-1472734*(τ)+5000*((wci 2 τ))+1562000*(φ)+76791*(i)+244671*(m)-913588*((a%2))-344000*(if (1:ℤ) <= a then (1:ℤ) else 0)+0):=by clear*-bad64;omega
 obtain f26|f26:=f26
 ·obtain hh1|hh1:=lt_or_ge φ 0
  ·obtain hh2|hh2:=lt_or_ge (t/2) 0
   ·linarith only[f13,f19,f36,f6,f7,hh2]
   ·obtain f20|f20:=f20
    ·linarith only[bad,f98,f10,f14,f20,f26,f37,f5,f6,f9,hh1,hh2]
    ·obtain hh4|hh4:=lt_or_ge (τ/2) 1
     ·linarith only[f11,f20,hh4]
     ·obtain f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49:=f49
      ·linarith only[f20,f49]
      ·linarith only[f13,f20,f49,f6,f7]
      ·linarith only[f11,f14,f49,f7,hh4]
      ·linarith only[f11,f14,f20,f49,f7,hh4]
      ·linarith only[f11,f19,f37,f49,hh1,hh2,hh4]
      ·linarith only[f11,f14,f37,f49,f7,hh1,hh2,hh4]
      ·linarith only[bad,f98,f10,f11,f19,f26,f37,f4,f49,f6,f9,hh1,hh2,hh4]
      ·linarith only[bad,f98,f10,f11,f14,f19,f26,f49,f5,f6,f7,f9,hh1,hh4]
      ·linarith only[bad,f98,f10,f11,f14,f20,f26,f4,f49,f6,f7,f9,hh1,hh4]
      ·linarith only[bad,f98,f10,f11,f19,f26,f37,f4,f49,f6,f9,hh1,hh2,hh4]
      ·linarith only[f11,f19,f49,hh1,hh4]
      ·linarith only[bad,f98,f10,f11,f19,f26,f37,f4,f49,f6,f9,hh1,hh2,hh4]
  ·obtain f20|f20:=f20
   ·linarith only[bad,f98,f10,f13,f14,f19,f20,f26,f5,f9,hh1]
   ·obtain f28|f28|f28:=f28
    ·obtain f21|f21|f21|f21:=f21
     ·linarith only[f20,f21]
     ·obtain hh5|hh5:=lt_or_ge t 1
      ·linarith only[f13,f20,f6,f7,hh5]
      ·obtain hh6|hh6:=lt_or_ge τ 2
       ·linarith only[bad,f98,f10,f19,f26,f28,f5,f6,f9,hh1,hh5,hh6]
       ·obtain f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49:=f49
        ·linarith only[f20,f49]
        ·linarith only[f49,hh5]
        ·linarith only[f28,f49,f7,hh6]
        ·linarith only[f20,f28,f49,f7,hh6]
        ·linarith only[f19,f49,hh5,hh6]
        ·linarith only[f28,f49,f7,hh5,hh6]
        ·linarith only[bad,f98,f10,f19,f26,f4,f49,f6,f9,hh1,hh5,hh6]
        ·obtain hh8|hh8:=lt_or_ge ((a+y+ρ-2*τ+t)/2) 0
         ·obtain f48|f48|f48|f48|f48|f48|f48|f48:=f48
          ·linarith only[f20,f48]
          ·linarith only[f48,hh5]
          ·linarith only[f28,f48,f7,hh6]
          ·linarith only[f20,f28,f48,f7,hh6]
          ·linarith only[f19,f48,hh5,hh6]
          ·linarith only[f28,f48,f7,hh5,hh6]
          ·linarith only[bad,f98,f10,f19,f26,f28,f48,f5,f6,f9,hh1,hh6]
          ·obtain hh10|hh10:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
           ·linarith only[bad,f98,f10,f19,f26,f28,f35,f49,f5,f6,f9,hh10,hh5]
           ·linarith only[bad,f98,f10,f19,f26,f35,f5,f6,f9,hh1,hh10,hh5,hh6]
         ·linarith only[bad,f98,f10,f19,f26,f28,f39,f5,f6,f9,hh1,hh6,hh8]
        ·linarith only[bad,f98,f10,f19,f26,f28,f4,f49,f6,f9,hh5,hh6]
        ·linarith only[bad,f98,f10,f19,f26,f28,f4,f49,f6,f9,hh5,hh6]
        ·linarith only[bad,f98,f10,f19,f26,f28,f4,f49,f6,f9,hh5,hh6]
        ·linarith only[bad,f98,f10,f19,f26,f28,f4,f49,f6,f9,hh5,hh6]
     ·linarith only[bad,f98,f10,f13,f20,f21,f26,f4,f7,f9,hh1]
     ·linarith only[bad,f98,f10,f13,f20,f21,f26,f4,f7,f9,hh1]
    ·linarith only[f20,f28]
    ·obtain hh4|hh4:=lt_or_ge ρ 1
     ·linarith only[f14,f20,f26,hh4]
     ·obtain f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49:=f49
      ·linarith only[f20,f49]
      ·linarith only[f13,f20,f49,f6,f7]
      ·linarith only[bad,f98,f10,f20,f26,f28,f49,f5,f7,f9,hh1,hh4]
      ·linarith only[f20,f49,f7,hh4]
      ·linarith only[bad,f98,f10,f19,f26,f28,f49,f5,f6,f7,f9,hh1,hh4]
      ·linarith only[bad,f98,f10,f20,f26,f28,f49,f5,f6,f7,f9,hh1,hh4]
      ·linarith only[bad,f98,f10,f19,f26,f28,f49,f5,f7,f9,hh1,hh4]
      ·obtain hh6|hh6:=lt_or_ge (t+4*τ-y) 9
       ·linarith only[bad,f98,f10,f19,f26,f28,f49,f5,f6,f7,f9,hh4,hh6]
       ·obtain hh7|hh7:=lt_or_ge φ 1
        ·linarith only[bad,f98,f10,f19,f26,f28,f49,f5,f6,f7,f9,hh4,hh7]
        ·obtain hh8|hh8:=lt_or_ge τ 3
         ·linarith only[bad,f98,f10,f13,f20,f26,f5,f7,f9,hh4,hh7,hh8]
         ·linarith only[bad,f98,f10,f14,f19,f26,f28,f49,f5,f6,f7,f9,hh8]
      ·linarith only[bad,f98,f10,f14,f20,f26,f28,f49,f5,f6,f7,f9,hh4]
      ·linarith only[bad,f98,f10,f19,f26,f28,f49,f5,f7,f9,hh1,hh4]
      ·linarith only[bad,f98,f10,f19,f26,f28,f49,f5,f7,f9,hh1,hh4]
      ·linarith only[bad,f98,f10,f14,f19,f26,f28,f49,f5,f7,f9,hh4]
 ·obtain hh1|hh1:=lt_or_ge t 1
  ·linarith only[f13,f19,f26,f6,hh1]
  ·obtain f20|f20:=f20
   ·obtain hh3|hh3:=lt_or_ge ((a+y+ρ-2*τ)/2) 1
    ·linarith only[f14,f19,f20,f26,f35,hh3]
    ·obtain hh4|hh4:=lt_or_ge a 3
     ·linarith only[bad,f98,f10,f20,f27,f35,f38,f4,f6,f8,f9,hh1,hh3,hh4]
     ·obtain hh5|hh5:=lt_or_ge t 2
      ·linarith only[f13,f19,f6,hh4,hh5]
      ·obtain hh6|hh6:=lt_or_ge (t/2) 1
       ·linarith only[f36,hh5,hh6]
       ·obtain f22|f22:=f22
        ·linarith only[f20,f22]
        ·obtain hh8|hh8:=lt_or_ge (a/2) 2
         ·linarith only[bad,f98,f10,f14,f20,f27,f3,f37,f4,f6,f9,hh5,hh6,hh8]
         ·obtain hh9|hh9:=lt_or_ge (a+y+ρ-2*τ) 4
          ·linarith only[bad,f98,f10,f13,f19,f20,f22,f27,f3,f37,f6,f9,hh6,hh8,hh9]
          ·obtain hh10|hh10:=lt_or_ge (2*a+5*ρ-2*τ) 2
           ·linarith only[f20,f22,f8,hh10,hh9]
           ·obtain hh11|hh11:=lt_or_ge (((a+y+ρ-2*τ+t)/2+t)/2) 3
            ·linarith only[bad,f98,f10,f13,f20,f27,f37,f39,f4,f42,f6,f8,f9,hh11,hh6,hh9]
            ·obtain hh12|hh12:=lt_or_ge (a/2) 3
             ·linarith only[bad,f98,f10,f20,f22,f27,f3,f37,f39,f4,f42,f6,f9,hh11,hh12,hh6]
             ·obtain hh13|hh13:=lt_or_ge t 4
              ·have divided:τ % 4 = 0\/τ % 4 = 2:=by clear*-dv;omega
               rcases divided with hParity|hParity
               ·by_cases hExc:1<=a
                ·have negLinear:1615500*a+6322720*ρ-4001822*τ+1470912*H+315511*y+5000*(wci 2 τ)+1562000*φ+76791*i+244671*m+1827176*((a)/2)-344000*(if 1<=a then (1:ℤ) else 0) < 0:=by clear*-bad64;omega
                 have dual2: -m<=(0:ℤ):=by clear*-mn hParity dv ht hExc;omega
                 have dual3: -i<=(0:ℤ):=by clear*-hn hParity dv ht hExc;omega
                 have dual5: -2*t+a+H+y<=(0:ℤ):=by clear*-tt0 hParity dv ht hExc;omega
                 have dual6: -H<=(0:ℤ):=by clear*-mh hParity dv ht hExc;omega
                 have dual40: -(wci 2 τ)<=(0:ℤ):=by clear*-f15 hParity dv ht hExc;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                 have dual42: -y<=(0:ℤ):=by clear*-f19 hParity dv ht hExc;omega
                 have dual44:(if 1<=a then (1:ℤ) else 0)-1<=(0:ℤ):=by clear*-f27 hParity dv ht hExc;omega
                 have dual50: -φ-1<=(0:ℤ):=by clear*-f38 hParity dv ht hExc;omega
                 have dual81:τ<=(0:ℤ):=by clear*-f20 hParity dv ht hExc;omega
                 have dual90: -2*a-5*ρ+2*τ+2<=(0:ℤ):=by clear*-hh10 hParity dv ht hExc;omega
                 have dual92: -((a)/2)+3<=(0:ℤ):=by clear*-hh12 hParity dv ht hExc;omega
                 have dual93:t-4<=(-1:ℤ):=by clear*-hh13 hParity dv ht hExc;omega
                 linarith only[dual2,dual3,dual5,dual6,dual40,dual42,dual44,dual50,dual81,dual90,dual92,dual93,negLinear]
                ·have dual84: -a+3<=(0:ℤ):=by clear*-hh4 hParity dv ht hExc;omega
                 have dual108:a<=(0:ℤ):=by clear*-hParity dv ht hExc;omega
                 linarith only[dual84,dual108]
               ·by_cases hExc:1<=a
                ·have dual40: -(wci 2 τ)<=(0:ℤ):=by clear*-f15 hParity dv ht hExc;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                 have dual81:τ<=(0:ℤ):=by clear*-f20 hParity dv ht hExc;omega
                 have dual104:(wci 2 τ)-τ<=(-2:ℤ):=by clear*-hParity dv ht hExc;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                 linarith only[dual40,dual81,dual104]
                ·have dual84: -a+3<=(0:ℤ):=by clear*-hh4 hParity dv ht hExc;omega
                 have dual108:a<=(0:ℤ):=by clear*-hParity dv ht hExc;omega
                 linarith only[dual84,dual108]
              ·obtain hh14|hh14:=lt_or_ge (a/2) 4
               ·linarith only[bad,f98,f10,f20,f22,f27,f3,f38,f4,f6,f9,hh13,hh14]
               ·obtain hh15|hh15:=lt_or_ge t 5
                ·linarith only[bad,f98,f10,f13,f19,f20,f22,f27,f3,f38,f6,f9,hh14,hh15]
                ·linarith only[bad,f98,f10,f13,f20,f22,f27,f38,f4,f6,f9,hh15]
   ·obtain f28|f28|f28:=f28
    ·obtain f21|f21|f21|f21:=f21
     ·linarith only[f20,f21]
     ·obtain hh5|hh5:=lt_or_ge (τ/2) 1
      ·linarith only[f11,f20,hh5]
      ·obtain f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49:=f49
       ·linarith only[f20,f49]
       ·linarith only[f49,hh1]
       ·linarith only[f11,f26,f28,f49,hh5]
       ·linarith only[f11,f20,f26,f28,f49,hh5]
       ·linarith only[f11,f19,f49,hh1,hh5]
       ·linarith only[f11,f13,f20,f21,f26,f49,f6,hh5]
       ·obtain hh7|hh7:=lt_or_ge (a/2) 1
        ·linarith only[bad,f98,f10,f11,f13,f19,f27,f3,f38,f4,f49,f9,hh5,hh7]
        ·obtain hh8|hh8:=lt_or_ge (((a+y+ρ-2*τ+t)/2+t)/2) 1
         ·linarith only[f13,f20,f3,f39,f4,f42,f49,f6,hh7,hh8]
         ·obtain hh9|hh9:=lt_or_ge a 3
          ·linarith only[bad,f98,f10,f11,f13,f19,f27,f3,f38,f49,f9,hh5,hh7,hh9]
          ·obtain hh10|hh10:=lt_or_ge (t/2) 1
           ·linarith only[f13,f20,f36,f6,hh10,hh9]
           ·first | linarith only[bad,f98,f10,f19,f21,f27,f37,f38,f4,f49,f6,f9,hh10,hh9] | (unfold wci ucQ at bad64;split_ifs at bad64<;>omega)
       ·obtain hh7|hh7:=lt_or_ge (((a+y+ρ-2*τ+t)/2+t)/2) 1
        ·obtain f48|f48|f48|f48|f48|f48|f48|f48:=f48
         ·linarith only[f20,f48]
         ·linarith only[f48,hh1]
         ·linarith only[f13,f20,f21,f26,f39,f42,f48,f6,hh7]
         ·linarith only[f13,f20,f21,f26,f39,f42,f48,f6,hh7]
         ·linarith only[f11,f19,f48,hh1,hh5]
         ·linarith only[f13,f20,f21,f26,f39,f42,f48,f6,hh7]
         ·obtain hh9|hh9:=lt_or_ge t 2
          ·linarith only[bad,f98,f10,f11,f13,f19,f27,f4,f48,f49,f6,f9,hh5,hh9]
          ·linarith only[bad,f98,f10,f19,f26,f27,f28,f39,f4,f42,f49,f6,f9,hh7,hh9]
         ·obtain hh9|hh9:=lt_or_ge τ 3
          ·obtain hh10|hh10:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
           ·linarith only[f20,f26,f28,f35,hh10,hh9]
           ·linarith only[bad,f98,f10,f11,f13,f19,f27,f35,f38,f4,f42,f48,f6,f9,hh10,hh5,hh7]
          ·linarith only[bad,f98,f10,f19,f21,f26,f27,f4,f42,f48,f49,f6,f9,hh7,hh9]
        ·obtain hh8|hh8:=lt_or_ge ρ 1
         ·linarith only[bad,f98,f10,f11,f19,f21,f27,f28,f4,f49,f6,f9,hh5,hh8]
         ·linarith only[bad,f98,f10,f19,f26,f27,f38,f39,f4,f42,f49,f6,f9,hh7,hh8]
       ·linarith only[bad,f98,f10,f11,f20,f21,f26,f27,f28,f4,f49,f6,f9,hh5]
       ·linarith only[bad,f98,f10,f11,f13,f19,f21,f26,f27,f4,f49,f9,hh5]
       ·linarith only[bad,f98,f10,f11,f13,f19,f21,f26,f27,f4,f49,f9,hh5]
       ·linarith only[bad,f98,f10,f11,f13,f19,f21,f26,f27,f4,f49,f9,hh5]
     ·linarith only[bad,f98,f10,f13,f20,f21,f26,f27,f38,f4,f9]
     ·linarith only[bad,f98,f10,f13,f20,f21,f26,f27,f38,f4,f9]
    ·linarith only[f20,f28]
    ·obtain hh4|hh4:=lt_or_ge (τ/2) 1
     ·linarith only[f11,f20,hh4]
     ·obtain f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49:=f49
      ·linarith only[f20,f49]
      ·linarith only[f49,hh1]
      ·linarith only[f11,f14,f26,f49,hh4]
      ·linarith only[f11,f14,f20,f26,f49,hh4]
      ·linarith only[f11,f19,f26,f28,f49,f6,hh4]
      ·linarith only[f11,f14,f20,f26,f28,f49,f6,hh4]
      ·linarith only[bad,f98,f10,f11,f14,f19,f27,f28,f38,f4,f49,f9,hh4]
      ·obtain hh6|hh6:=lt_or_ge ρ 1
       ·linarith only[bad,f98,f10,f11,f14,f19,f27,f28,f4,f49,f6,f9,hh4,hh6]
       ·linarith only[bad,f98,f10,f14,f19,f26,f27,f28,f4,f49,f6,f9,hh6]
      ·linarith only[bad,f98,f10,f11,f14,f20,f26,f27,f28,f4,f49,f6,f9,hh4]
      ·linarith only[bad,f98,f10,f11,f14,f19,f26,f27,f28,f4,f49,f9,hh4]
      ·linarith only[bad,f98,f10,f11,f14,f19,f26,f27,f28,f4,f49,f9,hh4]
      ·linarith only[bad,f98,f10,f11,f14,f19,f26,f27,f28,f4,f49,f9,hh4]
theorem qup {j:ℕ} (lev:j=1):
 zj9 ⟨316136,1470912,0,315511,-1472734,5000,1562000⟩ wgL 2 5 j:=by
 intro k a H ρ τ y t φ i m site div pole info
 have cap:=site.kind
 have par:0<=a%2:=Int.emod_nonneg _ (by decide)
 have fi:=site.nn
 have fm:=site.mn
 interval_cases k
 ·have p:=qgB lev site div pole info
  norm_num [whz,wgL,Rate.pen,Rate.node] at p ⊢
  linarith only[p,par,fi,fm]
 ·have p:=qvO site div info lev
  norm_num [wgL,Rate.pen,Rate.node,Mix.eval] at p ⊢
  linarith only[p]
 ·have p:=qqo site div info lev
  by_cases ap:1<=a<;>norm_num [wgL,Rate.pen,Rate.node,Mix.eval,ap] at p ⊢<;>linarith only[p]
 ·have p:=qgB lev site div pole info
  norm_num [whz,wgL,Rate.pen,Rate.node] at p ⊢
  linarith only[p,par,fi,fm]
 ·have p:=qgB lev site div pole info
  norm_num [whz,wgL,Rate.pen,Rate.node] at p ⊢
  linarith only[p,par,fi,fm]
theorem zr5 {W A R H Y₀ S U C B n0 n1 v den E i m:ℤ}
 (b:Bounds W A R H Y₀ S U C B) (uc:4*U<=W+n0+n1)
 (paid:(⟨6226243,2964490,3936928,933588,76791,348376,244671⟩:Rate).total
  ((⟨217832,2257344,0,-255312,-2257169,2906816,0⟩:Mix).eval
   (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m):
  wcE ⟨6226243,2964490,3936928,933588,76791,348376,244671⟩
   3999610 500 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold wcE
 simp only[Rate.total,Mix.eval] at paid
 norm_num
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,ha,paid,uc]
theorem zr8 {W A R H Y₀ S U C B n0 n1 v den E i m:ℤ}
 (b:Bounds W A R H Y₀ S U C B) (uc:4*U<=W+n0+n1)
 (paid:(⟨6291243,2984490,3936928,913588,76791,344000,244671⟩:Rate).total
  ((⟨316136,1470912,0,315511,-1472734,5000,1562000⟩:Mix).eval
   (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m):
  wcE ⟨6291243,2984490,3936928,913588,76791,344000,244671⟩
   4001610 1000 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold wcE
 simp only[Rate.total,Mix.eval] at paid
 norm_num
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,ha,paid,uc]
end ProximityPrize.SubmissionBinaryLower.ufn.J60
namespace ProximityPrize.SubmissionBinaryLower.ufn.uADfEarlydirectrefund076
open ubl (wY N)
open udo (CapWitness)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ucb ubx ucV ucT.Weighted
open ucZ
open udR
open ucF (cut)
open udH (diagonalTop)
open scoped BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
open uzs
private theorem wgt:
  affineMoments 1048575 3172 6102 3173 = ![5035551,10648511848,0,0x27ab329e72e7e4,0x170adda331d6dadc5,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem wgm:
  affineMoments 1048575 3172 6102 6103 = ![14330976,53756046018,0,0xc841b17c1437fa,0xd2e895f6e431146a3,0,0,0]:=by
 apply udB 1048575 3172 6102 3173 1465 0 3172 0 3173 0 (0) (by decide) _ _ wgt
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem wgq:
  affineMoments 1048575 3172 6102 9275 = ![19361768,89775679330,5321740528,94136502250529588,0x1c005038c128689c1e,0x25363974ab1acfcff,40914873501736,8441612799880]:=by
 apply udB 1048575 3172 6102 6103 1586 1 3171 2 3171 2 (-2) (by decide) _ _ wgm
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufc:
  affineMoments 1048575 3172 6102 9275 = ![19361768,89775679330,5321740528,94136502250529588,0x1c005038c128689c1e,0x25363974ab1acfcff,40914873501736,8441612799880]:=
 wgq
private theorem wgp:
  affineMoments 1048575 3171 6098 3172 = ![5032378,10638447092,0,0x27a19968194512,0x17036ebcdaec83bbd,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem wgl:
  affineMoments 1048575 3171 6098 6098 = ![14312187,53645722634,0,0xc7d87b19350fcd,0xd2500a15bf4ea493d,0,0,0]:=by
 apply udB 1048575 3171 6098 3172 1463 0 3171 0 3172 0 (0) (by decide) _ _ wgp
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem wgs:
  affineMoments 1048575 3171 6098 6099 = ![14315358,53665059392,0,0xc7eaebfb2150a4,0xd26b7e641828aca9b,0,0,0]:=by
 rw[show (6099:ℕ)=6098+1 by decide,momentsNext,wgl]
 decide +kernel
private theorem wgn:
  affineMoments 1048575 3171 6098 9269 = ![19342978,89640192717,5316706565,93994434414772431,0x1bf189cb1bebe337de,0x2527a44493c080cfd,40852240927745,8430964294375]:=by
 apply udB 1048575 3171 6098 6099 1585 1 3171 2 3169 2 (-2) (by decide) _ _ wgs
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem wkK:
  affineMoments 1048575 3171 6098 9270 = ![19342979,89640201986,5316709736,93994444134010935,0x1bf18a1d0b1493c866,0x2527a6051019e2235,40852270319744,8430974349616]:=by
 rw[show (9270:ℕ)=9269+1 by decide,momentsNext,wgn]
 decide +kernel
theorem ufa:
  affineMoments 1048575 3171 6098 9270 = ![19342979,89640201986,5316709736,93994444134010935,0x1bf18a1d0b1493c866,0x2527a6051019e2235,40852270319744,8430974349616]:=
 wkK
open ucT.Weighted udo
noncomputable abbrev base:ℕ:=1863
noncomputable abbrev wcg:ℕ:=3172
noncomputable abbrev regularDepth:ℕ:=1311
noncomputable abbrev wcd:ℕ:=937
noncomputable abbrev wcb:ℕ:=130
abbrev wcK:ℕ:=6102
abbrev wdh:ℕ:=18790
abbrev wcC:ℕ:=20341813383
abbrev wcU:ℕ:=160679999
abbrev wcj (q:ℕ):=940130262*q
abbrev wcS (q:ℕ):=940263486*q
abbrev wcB (q:ℕ):=0x526ec3943d57c000*q
def usQ (q:ℕ):CapWitness:=
 ⟨true,615,10848846917,120,193,428052,6316706183,(if q=1 then 17163455948 else 31169646178),0,0⟩
theorem uzE (q:ℕ) (hq:q=1\/q=2):
  uhe.allowance base wdh wcC wcU q (wcS q)
   (wcB q) (usQ q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uyx (q H:ℕ) (height:H<=42*q):
  wcj q+wcg*H<= wcS q:=by
 simp only[wcj,wcg,wcS]
 omega
def sourceWeight (nReg nThree nFinite:ℕ):ℕ:=
 2*(base*A6430+(regularDepth*nReg+wcd*nThree)+wcb*nFinite)-1
theorem ufw {W WF nReg nThree nFinite:ℕ}
  (wf:WF<=5667430) (three:nFinite<=45000) (hv:nThree<=94168)
  (raw:W+2*regularDepth*nReg<= sourceWeight nReg nThree nFinite+wcg*(WF-1048574)):
  W<= wcC:=by
 have raw':=raw.trans (Nat.add_le_add_left
  (Nat.mul_le_mul_left wcg (Nat.sub_le_sub_right wf 1048574))
  (sourceWeight nReg nThree nFinite))
 have pos:1<=2*(base*A6430+(regularDepth*nReg+wcd*nThree)+wcb*nFinite):=
  (by decide:1<=2*(base*A6430)).trans
   (Nat.mul_le_mul_left _ ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))
 unfold sourceWeight at raw'
 zify [pos] at raw' three hv ⊢
 norm_num[base,A6430,regularDepth,wcd,wcb,wcg,wcC] at raw' ⊢
 omega
theorem ufv (W WF nReg nThree nFinite fits fitFinite:ℕ)
  (G lineSum charge:ℤ)
  (raw:W+2*regularDepth*nReg<= sourceWeight nReg nThree nFinite+wcg*(WF-1048574))
  (wf:1048574<= WF)
  (credit:(wcg:ℤ)*G+2*(wcb:ℤ)*((nFinite:ℤ)-fitFinite)<=wcU+1) (rootGap:G=(WF:ℤ)-1048574-charge)
  (order:(2*base:ℤ)*fits+2*wcd*nThree+2*wcb*fitFinite+wcg*charge<= lineSum):
  (W:ℤ)-lineSum+2*base*(fits-(A6430:ℤ))<= wcU:=by
 have sp:1<=2*(base*A6430+(regularDepth*nReg+wcd*nThree)+wcb*nFinite):=by
  simp only[base,A6430,regularDepth,wcd,wcb]
  omega
 unfold sourceWeight at raw
 zify [sp,wf] at raw
 simp only[base,A6430,wcd,wcb,wcg,wcU] at raw order credit ⊢
 omega
open uld (finiteOnes zvn)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucq ucZ
open ucz uck uf8 ucK
open udC ueF
open ucb ucF uby
open uda
open udj (regular three)
open ueK (exceptional)
open ubx (linePow)
open udD (G_val)
open ucg (count)
open ucu (exceptionalCount)
open udH (udb)
open ueS ucV
open scoped Classical
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation (priority:=high) "X" =>Polynomial.X
noncomputable def primary {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I) (marks:Bool:=true):=
 base+(if i∈regular f then regularDepth else 0)+(if i∈three f then wcd else 0) +
  (if i∈uhD f then wcb else 0)
noncomputable def missed {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I) (marks:Bool:=true):=
 (if i∈regular f then regularDepth else 0)+(if i∈uhD f then wcb else 0)
noncomputable def W {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (marks:Bool:=true):ℕ:=
 sourceWeight (regular f).card (three f).card (uhD f).card
private theorem uxb {J:Type} [Fintype J] [DecidableEq J]
  (R F B A M:Finset J) (all:B ⊆ A) (full: ∀ i,i ∉ A->(i∈F↔i∈M)) (many:A6430<= A.card):
  sourceWeight R.card B.card F.card <
   ∑ i,if i∈A then 2*(base+(if i∈R then regularDepth else 0) +
     (if i∈B then wcd else 0)+(if i∈F then wcb else 0))
    else 2*((if i∈R then regularDepth else 0)+(if i∈M then wcb else 0)):=by
 have h (i:J):
   (if i∈A then 2*(base+(if i∈R then regularDepth else 0) +
     (if i∈B then wcd else 0)+(if i∈F then wcb else 0))
    else 2*((if i∈R then regularDepth else 0)+(if i∈M then wcb else 0))) =
   ((if i∈A then 2*base else 0)+(if i∈R then 2*regularDepth else 0) +
    (if i∈B then 2*wcd else 0)+(if i∈F then 2*wcb else 0)):=by
  by_cases hi:i∈A
  ·simp only[ite_eq_left hi];split_ifs<;>rfl
  ·have nb:i ∉ B:=fun h=>hi (all h)
   have nf:=full i hi
   simp only[ite_eq_right hi,ite_eq_right nb,nf,zero_add,add_zero]
   split_ifs<;>rfl
 simp only[h,Finset.sum_add_distrib,<- Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
  Finset.sum_const,smul_eq_mul,sourceWeight,base,A6430,regularDepth,wcd,wcb]
 dsimp only[A6430] at many
 omega
theorem upI {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az):
  three f ⊆ Az:=by
 intro i hi
 rw[<- d.fitSet]
 exact d.forcedFits i (d.orders ▸ (Finset.mem_filter.mp hi).2)
theorem fit_load {u₀ u₁:I->K} {q:ℕ} {marks:Bool} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az) (many:A6430<= Az.card):
  W f marks < ∑ i,if i∈Az then 2*primary f i marks else 2*missed f i marks:=
 uxb (regular f) (uhD f) (three f) Az (uhD f) (upI d)
  (fun _ _=>Iff.rfl) many
theorem order_at (k r t b l:ℕ) (hk:k<=3)
  (eq:resultantOrder (1863+r+t+b) k wcg<= l+2*r):
  (2*1863:ℤ)+2*t+2*b+wcg*(2*(k:ℤ)-1)<= l:=by
 interval_cases k<;>simp[resultantOrder,wcg] at eq ⊢<;>omega
theorem wem {u₀ u₁:I->K} {q:ℕ} {marks:Bool} {f:Model u₀ u₁ q}
  {Az:Finset I} (forced:three f ⊆ Az) (cap: ∀ i,f.k i<=3)
  (L:I->ℕ) (low: ∀ i,resultantOrder (primary f i marks) (f.k i) wcg <=
   L i+(if i∈regular f then 2*regularDepth else 0)):
  (2*base:ℤ)*Az.card+2*wcd*(three f).card +
   2*wcb*(Az ∩ uhD f).card+wcg*(∑ i∈Az,(2*(f.k i:ℤ)-1)) <=
   ∑ i∈Az,(L i:ℤ):=by
 have site (i:I):
   (2*base:ℤ)+(if i∈three f then (2*wcd:ℤ) else 0) +
    (if i∈uhD f then (2*wcb:ℤ) else 0)+wcg*(2*(f.k i:ℤ)-1)<= L i:=by
  have h:=order_at (f.k i) (if i∈regular f then regularDepth else 0)
   (if i∈three f then wcd else 0) (if i∈uhD f then wcb else 0)
   (L i) (cap i) (by simpa only [primary,base,wcg,mul_ite,mul_zero] using low i)
  push_cast at h
  norm_num[base,wcg,regularDepth,wcd,wcb,mul_ite,mul_zero] at h ⊢
  exact h
 have h:=Finset.sum_le_sum (s:=Az) (fun i _=>site i)
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib] at h
 rw[<- Finset.sum_filter,<- Finset.sum_filter] at h
 rw[Finset.filter_mem_eq_inter,Finset.filter_mem_eq_inter,
  Finset.inter_eq_right.mpr forced,Finset.sum_const,Finset.sum_const,Finset.sum_const,
  <- Finset.mul_sum] at h
 simpa only [nsmul_eq_mul,mul_comm] using h
noncomputable abbrev wcN (n₁ n₂ n₄:ℕ):=Fin n₁ ⊕ Fin n₂ ⊕ Fin n₄
def ui7 {n₁ n₂ n₄:ℕ}:wcN n₁ n₂ n₄->ℕ:=Sum.elim (fun _=>3) (fun _=>1)
def wdi {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (d:K[X][X])
  (s J T H:ℕ) (marks:Bool:=true):Prop:=
 (∑ i,Fintype.card (Seeds (primary f i marks) s q T)) +
  (regular f).card*Fintype.card (ubo.TightTests 3174 s 1311 J q (T+s*H)) +
  Fintype.card (ud2 (wcN (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>130)) +
  Fintype.card (GradedSlots wY (W f marks-f.WF) (s-1) q (T-mixed q f.F) (J-4) d.natDegree (seedDegree d)) <
 Fintype.card (GradedSlots wY (W f marks) s q T J d.natDegree (seedDegree d)) +
  (∑ i,Fintype.card (Seeds (primary f i marks-f.k i) (s-1) q (T-H))) +
  Fintype.card (ud7 (wcN (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>130) ui7)
def wcy {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (d:K[X][X]) (marks:Bool:=true):Prop:=
 wdi f d wcg wcK (wcj q) (mixed q f.F) marks
private theorem enum {J:Type} [DecidableEq J] (S:Finset J):
  ∃ reg:Fin S.card->J,(∀ r,reg r∈S)/\∀ i∈S,∃ r,reg r=i:=by
 let e:Fin S.card ≃ ↥S:=(Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
 refine ⟨fun r=>(e r).val,fun r=>(e r).property,?_⟩
 intro i hi
 exact ⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)⟩
private theorem ueH {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (f:Model u₀ u₁ q)
  (i:I) (hit:i∈regular f):f.k i=2/\
   evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0/\primary f i marks=3174/\missed f i marks=1311:=by
 have h:=(Finset.mem_filter.mp hit).2
 have hn:i ∉ three f:=fun m=>(by decide:(2:ℕ)≠3)
  (h.1.symm.trans (Finset.mem_filter.mp m).2)
 have hs:i ∉ uhD f:=by
  intro hi
  rcases Finset.mem_union.mp (u2y hi) with ht | h₁
  ·exact h.2 (ukj.mp ht).2.1
  ·exact (by decide:(2:ℕ)≠1) (h.1.symm.trans (uir.mp h₁).1)
 exact ⟨h.1,h.2,by simp[primary,base,regularDepth,hit,hn,hs],
  by simp[missed,regularDepth,hit,hs]⟩
private theorem uyf {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (f:Model u₀ u₁ q)
  (i:I) (hit:i∈uhD f):missed f i marks=130:=by
 have ex:exceptional f i:=by
  rcases Finset.mem_union.mp (u2y hit) with ht | h₁
  ·exact (ukj.mp ht).2.1
  ·exact (uir.mp h₁).2.1
 have hr:i ∉ regular f:=fun m=>(Finset.mem_filter.mp m).2.2 ex
 simp[missed,hr,hit,wcb]
private theorem uzc {R:Type} [Fintype R] (m:R->ℕ) (s J q T:ℕ)
  (h: ∀ i,m i=3174):
  (∑ i,Fintype.card (ubo.TightTests (m i) s 1311 J q T)) =
   Fintype.card R*Fintype.card (ubo.TightTests 3174 s 1311 J q T):=by
 simp only[h,Finset.sum_const,smul_eq_mul,Finset.card_univ]
private theorem uyg {u₀ u₁:I->K} {q H:ℕ} (f:Model u₀ u₁ q)
  (height:mixed q f.F<= H) (i:I) (hi:i∈wel f):
  ∃ L:Fibre K,L≠0/\Bounds L 0 3 H/\
   (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0 =
    (X:Fibre K)^1*L:=by
 have k:=(uir.mp hi).1
 obtain ⟨L,n,b,e⟩:=zze f height i hi
 rw[k] at e
 exact ⟨L,n,b,e⟩
theorem uy5 {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (f:Model u₀ u₁ q)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (s J T H:ℕ) (hs:1<= s) (hH:H<= T) (room:4<= J+s)
  (height:mixed q f.F<= H) (wf:wY-1<= f.WF) (surplus:wdi f d s J T H marks):
  ∃ (Q:BiPoly (Polynomial K)) (E:Finset K),Q≠0/\Q.natDegree<= J+4*s/\
   E.card<=(regular f).card*H/\(∀ j a,((Q.coeff j).coeff a).natDegree<= T+s*H)/\
   ubm Q wY+2*regularDepth*(regular f).card<= W f marks+s*(f.WF-(wY-1))/\
   (∀ i,resultantOrder (primary f i marks) (f.k i) s<= lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) +
    (if i∈regular f then 2*regularDepth else 0))/\
   ∀ z ∉ E,∀ (P:K[X]) (fits:Finset I),P.natDegree<= wY->evalContact (ubu f.F z) P=0->
    (∀ i,i∈fits↔P.eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z)->
    W f marks<(∑ i,if i∈fits then 2*primary f i marks else 2*missed f i marks)->
    BCHKSSubstitutionVanish.triEval Q z P=0:=by
 obtain ⟨r,rmem,ronto⟩:=enum (regular f)
 obtain ⟨e₁,mem₁,onto₁⟩:=enum (ukc f)
 obtain ⟨e₄,mem₄,onto₄⟩:=enum (uh6 f)
 obtain ⟨e₂,mem₂,onto₂⟩:=enum (uiB f)
 let e:wcN (ukc f).card (uiB f).card (uh6 f).card->I:=Sum.elim e₁ (Sum.elim e₂ e₄)
 have tails (i:wcN (ukc f).card (uiB f).card (uh6 f).card):
   ∃ r:ℕ,r<=5/\∃ L:Fibre K,L≠0/\Bounds L 0 (ui7 i) H/\
    (localized (BinaryIRSProfile.domain (e i)) (linePow u₀ u₁ q (e i)) f.fc).coeff 0 =
     (X:Fibre K)^r*L:=by
  cases i with
  | inl a=>exact ⟨1,by decide,uyg f height (e₁ a) (Finset.mem_inter.mp (Finset.mem_sdiff.mp (mem₁ a)).1).2⟩
  | inr t=>cases t with
   | inr c=>
    have hi:=(Finset.mem_inter.mp (mem₄ c)).2
    obtain ⟨L,n,b,h⟩:=zzc f height (e₄ c) hi
    rw[(uir.mp (Finset.mem_filter.mp hi).1).1] at h
    exact ⟨1,by decide,L,n,b,h⟩
   | inl b=>exact uxN f height (e₂ b) (Finset.mem_inter.mp (mem₂ b)).2
 choose er erle L Ln Lb Lf using tails
 have budget:
   (∑ i,Fintype.card (Seeds (primary f i marks) s q T)) +
    (∑ j,Fintype.card (ubo.TightTests (primary f (r j) marks) s 1311 J q (T+s*H))) +
    Fintype.card (ud2 (wcN (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>130)) +
    Fintype.card (GradedSlots wY (W f marks-wdeg wY f.F) (s-1) q (T-mixed q f.F) (J-4) d.natDegree (seedDegree d)) <
   Fintype.card (GradedSlots wY (W f marks) s q T J d.natDegree (seedDegree d)) +
    (∑ i,Fintype.card (Seeds (primary f i marks-f.k i) (s-1) q (T-H))) +
    Fintype.card (ud7 (wcN (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>130) ui7):=by
  rw[uzc _ s J q _ (fun i=>(ueH (marks:=marks) f _ (rmem i)).2.2.1),Fintype.card_fin,f.fw]
  exact surplus
 have cover (i:I) (hi:i∈regular f): ∃ j,r j=i/\(1311:ℕ)=regularDepth:=by
  obtain ⟨j,hj⟩:=ronto i hi
  exact ⟨j,hj,rfl⟩
 have mark (i:I) (non:missed f i marks≠0):
   (∃ j,r j=i/\1311=missed f i marks)\/(∃ j,e j=i/\130=missed f i marks):=by
  by_cases hr:i∈regular f
  ·obtain ⟨j,hj⟩:=ronto i hr
   exact Or.inl ⟨j,hj,(ueH (marks:=marks) f i hr).2.2.2.symm⟩
  by_cases hf:i∈uhD f
  ·have hmiss:=(uyf (marks:=marks) f i hf).symm
   rw[ur5] at hf
   rcases Finset.mem_union.mp hf with h₂ | h₁
   ·obtain ⟨j,hj⟩:=onto₂ i h₂
    exact Or.inr ⟨Sum.inr (Sum.inl j),hj,hmiss⟩
   ·by_cases t:i∈uh6 f
    ·obtain ⟨j,hj⟩:=onto₄ i t
     exact Or.inr ⟨Sum.inr (Sum.inr j),hj,hmiss⟩
    obtain ⟨j,hj⟩:=onto₁ i (Finset.mem_sdiff.mpr ⟨h₁,t⟩)
    exact Or.inr ⟨Sum.inl j,hj,hmiss⟩
  ·simp[missed,hr,hf] at non
 have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 obtain ⟨Q,E,qn,qd,loss,seed,wt,ord,van⟩:=zTn (W:=W f marks)
  (J:=J) (JB:=J+s) (by decide:1<wY) hs hH (Or.inr le_rfl)
  BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) regularDepth f.k
  (fun i=>primary f i marks) (fun i=>missed f i marks)
  (fun _=>1311) (fun _=>130) er cover mark f.fc f.F f.eq height f.irreducible f.slope f.invariant
  f.fw.le wf f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
  d red.1 red.2.1 cd (fun i=>(ueH (marks:=marks) f _ (rmem i)).1)
  (fun i=>(ueH (marks:=marks) f _ (rmem i)).2.1)
  L ui7 (fun i=>by cases i<;>simp[ui7]<;>omega) Ln erle Lb Lf (1:K[X]) one_ne_zero (fun _=>by simp) 0 (W f marks) (by simp)
  (by intro u h₁ h₂;simp) (by
   intro i
   cases i with
   | inl a=>exact (uir.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp (mem₁ a)).1).2).2.1
   | inr t=>cases t with
    | inr c=>exact (uir.mp (Finset.mem_filter.mp (Finset.mem_inter.mp (mem₄ c)).2).1).2.1
    | inl b=>exact (ukj.mp (Finset.mem_inter.mp (mem₂ b)).2).2.1)
  (by
   have empty:Fintype.card (uwS 0 J s (T+s*H) (1:K[X]).natDegree)=0:=
    Fintype.card_eq_zero_iff.mpr ⟨fun y=>Fin.elim0 y.1⟩
   simpa only[empty,add_zero] using budget)
 rw[Fintype.card_fin] at loss
 refine ⟨Q,E,qn,qd,loss,seed,wt,ord,?_⟩
 intro z hz P fits hp hf hit load
 exact van z hz P fits hp hf hit isCoprime_one_left load
noncomputable def uo2 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (tau h J T:ℕ) (marks:Bool:=true):ℤ:=
 let s:=wcg
 let H:=mixed q f.F
 let lhs:=
  (∑ i,Fintype.card (Seeds (primary f i marks) s q T)) +
  (regular f).card*Fintype.card (ubo.TightTests 3174 s 1311 J q (T+s*H)) +
  Fintype.card (ud2 (wcN (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>130)) +
  gradedCount wY (W f marks-f.WF) (s-1) q (T-H) (J-4) tau h
 let rhs:=gradedCount wY (W f marks) s q T J tau h +
  (∑ i,Fintype.card (Seeds (primary f i marks-f.k i) (s-1) q (T-H))) +
  Fintype.card (ud7 (wcN (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>130) ui7)
 (rhs:ℤ)-lhs
theorem uzW {u₀ u₁:I->K} {q:ℕ} {marks:Bool}
  (f:Model u₀ u₁ q) (d:K[X][X]):
  wcy f d marks↔
   0 < uo2 f d.natDegree (seedDegree d) wcK (wcj q) marks:=by
 unfold wcy wdi uo2
 simp only[sub_pos,Int.ofNat_lt,uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
def wca (q T H m k:ℕ):ℤ:=
 (rankKerD m 3172:ℤ)*(T+1)-q*localMoment m 3172 -
  ((rankKerD (m-k) 3171:ℤ)*((T:ℤ)-H+1)-q*localMoment (m-k) 3171)
def groupedPrimary (q T H n₀ n₁ n₃ nReg nFin nSh:ℕ):ℤ:=
 let c:=wca q T H 1863 2
 let a:=wca q T H 1863 1
 2097152*c+(n₀:ℤ)*(wca q T H 1863 0-c)+n₁*(a-c) +
  n₃*(wca q T H 2800 3-c)+nReg*(wca q T H 3174 2-c) +
  nFin*(wca q T H 1993 2-c)+nSh*(wca q T H 1993 1-a)
theorem uzF {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (f:Model u₀ u₁ q) (T H:ℕ)
  (cap: ∀ i,f.k i<=3):
  (∑ i,wca q T H (primary f i marks) (f.k i)) =
   groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
    (regular f).card (uiB f).card (uno f).card:=by
 let c:=wca q T H 1863 2
 let a:=wca q T H 1863 1
 have term (i:I):
   wca q T H (primary f i marks) (f.k i) =
   c+(if f.k i=0 then wca q T H 1863 0-c else 0) +
    (if f.k i=1 then a-c else 0)+(if f.k i=3 then wca q T H 2800 3-c else 0) +
    (if i∈regular f then wca q T H 3174 2-c else 0) +
    (if i∈uiB f then wca q T H 1993 2-c else 0) +
    (if i∈uno f then wca q T H 1993 1-a else 0):=by
  have hi:=cap i
  by_cases deep:i∈uiB f
  ·obtain ⟨kd,ex,_⟩:=ukj.mp (Finset.mem_inter.mp deep).2
   have nr:i∉regular f:=fun h=>(Finset.mem_filter.mp h).2.2 ex
   have ns:i ∉ uno f:=fun h=>(by decide:(2:ℕ)≠1)
    (kd.symm.trans (uir.mp (Finset.mem_inter.mp h).2).1)
   simp[primary,ur5,three,kd,nr,deep,ns,c,base,wcb]
  by_cases sh:i∈uno f
  ·obtain ⟨kd,ex,_⟩:=uir.mp (Finset.mem_inter.mp sh).2
   simp[primary,ur5,three,regular,kd,deep,sh,c,a,base,wcb]<;>ring
  interval_cases k:f.k i <;>
   simp[primary,ur5,regular,three,deep,sh,k,c,a,base,regularDepth,wcd] <;>
   split_ifs<;>simp_all [Finset.mem_filter]
 simp only[term,Finset.sum_add_distrib,<- Finset.sum_filter,Finset.filter_mem_eq_inter,
  Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
  BinaryLargeGap.index_card,count,groupedPrimary]
 rfl
private theorem wd3 (q T H m k:ℕ) (height:H<= T)
  (p:q*(3172+2*m)<= T+1) (c:q*(3171+2*(m-k))<= T-H+1):
  (Fintype.card (Seeds m 3172 q T):ℤ)-Fintype.card (Seeds (m-k) 3171 q (T-H)) =
   wca q T H m k:=by
 have a:=udb m 3172 q T p
 have b:=udb (m-k) 3171 q (T-H) c
 unfold wca
 zify [height] at a b
 omega
theorem uzG {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (H:ℕ) (height:H<=42*q) (cap: ∀ i,f.k i<=3):
  let T:=wcj q
  ((∑ i,Fintype.card (Seeds (primary f i marks) 3172 q T):ℕ):ℤ) -
   ((∑ i,Fintype.card (Seeds (primary f i marks-f.k i) 3171 q (T-H)):ℕ):ℤ) =
   groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
    (regular f).card (uiB f).card (uno f).card:=by
 intro T
 have wide:30000*q<= T:=Nat.mul_le_mul_right q (by decide)
 have room (m k:ℕ) (hm:m<=12000):
   H<= T/\q*(3172+2*m)<= T+1/\q*(3171+2*(m-k))<= T-H+1:=by
  have sub:=Nat.sub_le m k
  rcases hq with rfl | rfl<;>omega
 have eq (i:I):(Fintype.card (Seeds (primary f i marks) 3172 q T):ℤ) -
   Fintype.card (Seeds (primary f i marks-f.k i) 3171 q (T-H)) =
   wca q T H (primary f i marks) (f.k i):=by
  have upper:primary f i marks<=12000:=by unfold primary;split_ifs<;>decide
  obtain ⟨h,p,c⟩:=room (primary f i marks) (f.k i) upper
  exact wd3 q T H _ _ h p c
 rw[<- uzF (marks:=marks) f T H cap]
 simp only[Nat.cast_sum,<- Finset.sum_sub_distrib,eq]
private theorem ufr:(∑ i∈Finset.range 130,((3172:ℤ)+2*i+1))=429260:=by
 decide +kernel
private theorem uf7:
  (∑ i∈Finset.range 130,((3172:ℤ)+2*i+1)*(3*(i:ℤ)+9274+5*i+1))=4205813820:=by
 decide +kernel
private theorem uzZ (n T H:ℕ) (ht:H<= T):
  (Fintype.card (ud2 (Fin n) 3172 9274 T H (fun _=>130)):ℤ) -
   Fintype.card (ud7 (Fin n) 3172 9274 T H (fun _=>130) (fun _=>3)) <=
   n*(1287780*((T:ℤ)+1)+4205813820*H):=by
 have single:
   (∑ i:Fin 130,(((ugH 3172 9274 T H i.val).card:ℤ)-(ugN 3172 9274 T H 3 i.val).card)) <=
    1287780*((T:ℤ)+1)+4205813820*H:=by
  have hsum:(∑ i∈Finset.range 130,((3172:ℤ)+2*i+1)*(3*((T:ℤ)+i*H+1)+(9274+5*(i:ℤ)+1)*H)) =
    1287780*((T:ℤ)+1)+4205813820*H:=by
   have hsplit:(∑ i∈Finset.range 130,((3172:ℤ)+2*i+1)*(3*((T:ℤ)+i*H+1)+(9274+5*(i:ℤ)+1)*H)) =
     (3*((T:ℤ)+1))*(∑ i∈Finset.range 130,((3172:ℤ)+2*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 130,((3172:ℤ)+2*i+1)*(3*(i:ℤ)+9274+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,<- Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,ufr,uf7];ring
  rw[<- hsum,<- Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[card_box,card_box]
  have h1:H<= T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:3<=9274+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0<=((3172:ℤ)+3*(i:ℕ)+1)*(3*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ud2 (Fin n) 3172 9274 T H (fun _=>130)):ℤ) =
   (n:ℤ)*(∑ i:Fin 130,((ugH 3172 9274 T H i.val).card:ℤ)):=by
  simp only[ud2,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ud7 (Fin n) 3172 9274 T H (fun _=>130) (fun _=>3)):ℤ) =
   (n:ℤ)*(∑ i:Fin 130,((ugN 3172 9274 T H 3 i.val).card:ℤ)):=by
  simp only[ud7,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,<- mul_sub,<- Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
private theorem uza:
  (∑ i∈Finset.range 130,((3172:ℤ)+2*i+1)*(1*(i:ℤ)+9274+5*i+1))=4149706990:=by
 decide +kernel
private theorem usb (n T H:ℕ) (ht:H<= T):
  (Fintype.card (ud2 (Fin n) 3172 9274 T H (fun _=>130)):ℤ) -
   Fintype.card (ud7 (Fin n) 3172 9274 T H (fun _=>130) (fun _=>1)) <=
   n*(429260*((T:ℤ)+1)+4149706990*H):=by
 have single:
   (∑ i:Fin 130,(((ugH 3172 9274 T H i.val).card:ℤ)-(ugN 3172 9274 T H 1 i.val).card)) <=
    429260*((T:ℤ)+1)+4149706990*H:=by
  have hsum:(∑ i∈Finset.range 130,((3172:ℤ)+2*i+1)*(1*((T:ℤ)+i*H+1)+(9274+5*(i:ℤ)+1)*H)) =
    429260*((T:ℤ)+1)+4149706990*H:=by
   have hsplit:(∑ i∈Finset.range 130,((3172:ℤ)+2*i+1)*(1*((T:ℤ)+i*H+1)+(9274+5*(i:ℤ)+1)*H)) =
     (1*((T:ℤ)+1))*(∑ i∈Finset.range 130,((3172:ℤ)+2*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 130,((3172:ℤ)+2*i+1)*(1*(i:ℤ)+9274+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,<- Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,ufr,uza];ring
  rw[<- hsum,<- Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[card_box,card_box]
  have h1:H<= T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:1<=9274+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0<=((3172:ℤ)+3*(i:ℕ)+1)*(1*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ud2 (Fin n) 3172 9274 T H (fun _=>130)):ℤ) =
   (n:ℤ)*(∑ i:Fin 130,((ugH 3172 9274 T H i.val).card:ℤ)):=by
  simp only[ud2,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ud7 (Fin n) 3172 9274 T H (fun _=>130) (fun _=>1)):ℤ) =
   (n:ℤ)*(∑ i:Fin 130,((ugN 3172 9274 T H 1 i.val).card:ℤ)):=by
  simp only[ud7,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,<- mul_sub,<- Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
private theorem tail_debt (n₁ n₂ n₄ T H:ℕ) (ht:H<= T):
  (Fintype.card (ud2 (wcN n₁ n₂ n₄) 3172 9274 T H (fun _=>130)):ℤ) -
   Fintype.card (ud7 (wcN n₁ n₂ n₄) 3172 9274 T H (fun _=>130) ui7) <=
   n₁*(1287780*((T:ℤ)+1)+4205813820*H) +
   n₂*(429260*((T:ℤ)+1)+4149706990*H) +
   n₄*(429260*((T:ℤ)+1)+4149706990*H):=by
 have a:=uzZ n₁ T H ht
 have b:=usb n₂ T H ht
 have c:=usb n₄ T H ht
 conv_lhs=>rhs;rw[Fintype.card_sigma]
 conv_lhs=>lhs;rw[Fintype.card_sigma]
 rw[Fintype.card_sigma,Fintype.card_sigma] at a b c
 simp only[wcN,Fintype.sum_sum_type,ui7,Sum.elim_inl,Sum.elim_inr,Nat.cast_add] at a b c ⊢
 rw[add_sub_add_comm,add_sub_add_comm]
 rw[<-add_assoc];exact add_le_add (add_le_add a b) c
def affineWeight (n₀ n₁ n₃ E f:ℤ):ℤ:=
 11001363863-2622*(n₀+n₁+E)+(-748)*n₃+260*f
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=940130262*q
 (W+1)*((T+1)*19361768-q*89775679330-h*5321740528) -
  (T+1)*94136502250529588+q*0x1c005038c128689c1e+h*0x25363974ab1acfcff -
  tau*((T+1)*5321740528-q*40914873501736-h*8441612799880)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=940130262*q
 (W-WF+2)*((T-H+1)*19342979-q*89640201986-h*5316709736) -
  (T-H+1)*93994444134010935+q*0x1bf18a1d0b1493c866+h*0x2527a6051019e2235 -
  tau*((T-H+1)*5316709736-q*40852270319744-h*8430974349616)
def wcu (q H:ℕ) (n₀ n₁ n₃ nReg f r₄:ℤ):ℤ:=
 let T:ℕ:=940130262*q
 let c:=wca q T H 1863 2
 let a:=wca q T H 1863 1
 2097152*c+n₀*(wca q T H 1863 0-c)+n₁*(a-c) +
  n₃*(wca q T H 2800 3-c)+nReg*(wca q T H 3174 2-c) +
  f*(wca q T H 1993 1-a) +
  nReg*(5554707*((T:ℤ)+3172*H+1)-92232534784*q)+f*(1287780*((T:ℤ)+1)+4205813820*H)-r₄*(858520*((T:ℤ)+1))
def rawMargin (q H h:ℕ) (t n₀ n₁ n₃ E f r₄ tau:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E f
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  2*wcu q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) f r₄
def wct (q:ℕ) (t n₀ n₁ n₃ E f r₄ tau:ℤ):Prop:=
 (1048575*(6102+3172)+3172*tau<= affineWeight n₀ n₁ n₃ E f)/\
 (1048575*(6102+3172-5)+3171*tau<= affineWeight n₀ n₁ n₃ E f-(t+5242874))/\
 0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E f r₄ tau/\
 0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E f r₄ tau/\
 0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E f r₄ tau
theorem uzJ (q H h:ℕ) (hq:q=1\/q=2)
  (_lo:5*q<= H) (hi:H<=42*q) (seed:h+5*q<= H)
  (t n₀ n₁ n₃ E f r₄ tau:ℤ) (positive:wct q t n₀ n₁ n₃ E f r₄ tau):
  0 < rawMargin q H h t n₀ n₁ n₃ E f r₄ tau:=by
 obtain ⟨_,_,p₀,p₁,p₂⟩:=positive
 have eq:37*(q:ℤ)*rawMargin q H h t n₀ n₁ n₃ E f r₄ tau =
   (42*(q:ℤ)-H)*rawMargin q (5*q) 0 t n₀ n₁ n₃ E f r₄ tau +
   ((H:ℤ)-5*q-h)*rawMargin q (42*q) 0 t n₀ n₁ n₃ E f r₄ tau +
   h*rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E f r₄ tau:=by
  unfold rawMargin sourcePart cofactorPart wcu wca
  push_cast
  ring
 have qp:0<q:=by omega
 have a:0<=42*(q:ℤ)-H:=by omega
 have b:0<=(H:ℤ)-5*q-h:=by omega
 have c:0<=(h:ℤ):=by omega
 by_contra! bad
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0<=37*(q:ℤ)) bad
 rcases (show 0<42*(q:ℤ)-H\/0<(H:ℤ)-5*q-h\/0<(h:ℤ) by omega) with e | e | e
 ·have ap:=mul_pos e p₀;have bp:=mul_nonneg b p₁.le;have cp:=mul_nonneg c p₂.le;omega
 ·have ap:=mul_nonneg a p₀.le;have bp:=mul_pos e p₁;have cp:=mul_nonneg c p₂.le;omega
 ·have ap:=mul_nonneg a p₀.le;have bp:=mul_nonneg b p₁.le;have cp:=mul_pos e p₂;omega
def wc4 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (tau:ℕ) (marks:Bool:=true):Prop:=
 wct q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3)
  (exceptionalCount f) (uhD f).card (uh6 f).card tau
private theorem uf1 (r n₀ n₁ n₃ E f:ℕ) (part:n₀+n₁+n₃+r+E=2097152):
  (sourceWeight r n₃ f:ℤ)=affineWeight n₀ n₁ n₃ E f:=by
 have nz:1<=2*(base*A6430+(regularDepth*r+wcd*n₃)+wcb*f):=
  (by decide:1<=2*(base*A6430)).trans
   (Nat.mul_le_mul_left _ ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))
 unfold sourceWeight affineWeight
 push_cast [Nat.cast_sub nz]
 norm_num[base,A6430,regularDepth,wcd,wcb]
 omega
private theorem uzg (q W WF tau:ℕ) (n₀ n₁ n₃ E f r₄:ℤ)
  (w:(W:ℤ)=affineWeight n₀ n₁ n₃ E f)
  (pass:wct q ((WF:ℤ)-5242874) n₀ n₁ n₃ E f r₄ tau):
  1048575*(6102+3172)+3172*tau<= W/\1048575*(6098+3171)+3171*tau<= W-WF/\WF<= W:=by
 obtain ⟨sr,cr,_,_,_⟩:=pass
 rw[<- w] at sr cr
 exact ⟨by omega,by omega,by omega⟩
private theorem wen (q H h:ℕ) (hq:q=1\/q=2) (height:H<=42*q) (bound:h+5*q<= H):
  q*(6102+3172)+h*3172<= wcj q+1/\q*(6102+3172-5)+h*3171<= wcj q-H+1/\H<= wcj q:=by
 rcases hq with rfl | rfl<;>simp only[wcj]<;>omega
private theorem upv (q h W tau:ℕ):
  rectangleDimension 1048575 W 3172 q (wcj q) 6102 tau h 1=sourcePart q h W tau:=by
 rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
 rw[ufc]
 norm_num[sourcePart,wcj]
private theorem upn (q H h W WF tau:ℕ) (hWF:WF<= W) (hH:H<= wcj q):
  rectangleDimension 1048575 (W-WF) 3171 q (wcj q-H) 6098 tau h 2 =
   cofactorPart q H h W WF tau:=by
 rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
 rw[ufa]
 norm_num[cofactorPart,wcj,Nat.cast_sub hWF,Nat.cast_sub hH]
private theorem uzH {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q}
  (cap: ∀ i,f.k i<=3):
  count f.k 0+count f.k 1+count f.k 3+(regular f).card+exceptionalCount f=2097152:=by
 have regs:(regular f).card<= count f.k 2:=by
  unfold regular count
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hu,hok⟩:=Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hu,hok.1⟩
 have part:=ucg.sum_by_k (Finset.univ:Finset I) f.k cap (fun _=>1)
 simp only[Finset.sum_const,smul_eq_mul,Finset.card_univ,BinaryLargeGap.index_card,mul_one] at part
 change 2097152=count f.k 0+count f.k 1+count f.k 2+count f.k 3 at part
 unfold exceptionalCount
 omega
private theorem uzd (W WF:ℤ) (q H h:ℕ)
  (t n₀ n₁ n₃ nReg E f r₄ tau:ℤ) (part:n₀+n₁+n₃+nReg+E=2097152)
  (ww:W=affineWeight n₀ n₁ n₃ E f) (tw:WF=t+5242874):
  sourcePart q h W tau-cofactorPart q H h W WF tau-2*wcu q H n₀ n₁ n₃ nReg f r₄ =
   rawMargin q H h t n₀ n₁ n₃ E f r₄ tau:=by
 unfold rawMargin
 have rr:nReg=2097152-n₀-n₁-n₃-E:=by omega
 rw[ww,tw,rr]
private theorem umo:
  rankKerD 1861 3171=6569985072/\localMoment 1861 3171=0xf7c6ec9eddb:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem umn:
  rankKerD 1862 3171=6577623927/\localMoment 1862 3171=0xf81ec489c82:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem wcG:
  rankKerD 1863 3171=6585267816/\localMoment 1863 3171=0xf876b179e42:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem wcr:
  rankKerD 1863 3172=6587004132/\localMoment 1863 3172=0xf8933d6d2a2:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem usM:
  rankKerD 3172 3171=21281926562/\localMoment 3172 3171=71705793011853:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem wcP:
  rankKerD 3174 3172=21317165899/\localMoment 3174 3172=71860166245727:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem usO:
  rankKerD 2800 3172=16101268400/\localMoment 2800 3172=50633232481300:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem usN:
  rankKerD 2797 3171=16058964312/\localMoment 2797 3171=50463851452353:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem umq:
  rankKerD 1993 3172=7624199577/\localMoment 1993 3172=20343725052384:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem usL:
  rankKerD 1991 3171=7605604072/\localMoment 1991 3171=20281666273506:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem umr:
  rankKerD 1992 3171=7613905732/\localMoment 1992 3171=20308213056918:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
attribute [local irreducible] rankKerD localMoment in
private theorem uzh (q H:ℕ) (hq:q=1\/q=2) (height:H<=42*q):
  let T:=wcj q
  wca q T H 1993 2-wca q T H 1863 2 +
   (429260*((T:ℤ)+1)+4149706990*H) <=
  wca q T H 1993 1-wca q T H 1863 1 +
   (1287780*((T:ℤ)+1)+4205813820*H):=by
 rcases hq with rfl | rfl <;>
  norm_num[wcj,wca,umq.1,umq.2,usL.1,usL.2,
   umo.1,umo.2,umn.1,umn.2,wcr.1,wcr.2,
   umr.1,umr.2]<;>omega
theorem uzX {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2) (f:Model u₀ u₁ q)
  (wfLo:5242874<= f.WF) (height:mixed q f.F<=42*q)
  (cap: ∀ i,f.k i<=3)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (pass:wc4 f d.natDegree marks):wcy f d marks:=by
 let H:=mixed q f.F
 let h:=seedDegree d
 let T:=wcj q
 let tau:=d.natDegree
 let t:ℤ:=(f.WF:ℤ)-5242874
 let n₀:=count f.k 0
 let n₁:=count f.k 1
 let n₃:=count f.k 3
 let nR:=(regular f).card
 let n₄:=(uh6 f).card
 let nF:=(uhD f).card
 let nE:=exceptionalCount f
 let wt:=W f marks
 have part:n₀+n₁+n₃+nR+nE=2097152:=uzH cap
 have intPart:(n₀:ℤ)+n₁+n₃+nR+nE=2097152:=by exact_mod_cast part
 have weight:(wt:ℤ)=affineWeight n₀ n₁ n₃ nE nF:=
  uf1 nR n₀ n₁ n₃ nE nF part
 obtain ⟨sr,cr,hW⟩:=uzg q wt f.WF tau n₀ n₁ n₃ nE nF n₄ weight pass
 have seed:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have Hhi:H<=42*q:=height
 obtain ⟨sT,cT,hT⟩:=wen q H h hq Hhi seed
 have src:=(ufl 1048575 wt 3172 q T 6102 tau h (by decide) (by simpa only [Nat.mul_comm tau] using sr) sT).1
 have cof:=(ufl 1048575 (wt-f.WF) 3171 q (T-H) 6098 tau h (by decide) (by simpa only [Nat.mul_comm tau] using cr) cT).2
 rw[upv] at src
 rw[upn _ _ _ _ _ _ hW hT] at cof
 have p:=uzG (marks:=marks) hq f H Hhi cap
 have ex:=tail_debt (ukc f).card (uiB f).card (uh6 f).card T H hT
 have rr:(Fintype.card (ubo.TightTests 3174 3172 1311 6102 q (T+3172*H)):ℤ)
   = 5554707*((T:ℤ)+3172*H+1)-92232534784*q:=by
  have rcpt:=ubo.uvV 3174 3172 1311 6102 q (T+3172*H) (by decide) (by decide) (by
   dsimp [T,wcj]
   rcases hq with rfl|rfl<;>omega)
  rw[show ubo.usd 3174 3172 1311 6102=553395208704 by decide] at rcpt
  zify at rcpt
  omega
 have zt:0<= t:=by dsimp[t];omega
 have positive:=uzJ q H h hq (by omega) Hhi seed t n₀ n₁ n₃ nE nF n₄ tau pass
 rw[<- uzd (wt:ℤ) f.WF q H h t n₀ n₁ n₃ nR nE nF n₄ tau intPart weight (by dsimp[t];ring)] at positive
 apply (uzW f d).mpr
 unfold uo2
 simp only[wcg,wcK,show wY=1048575 from rfl,
  show 3172-1=3171 by decide,show 6102-4=6098 by decide,
  show 6102+3172=9274 by decide,Nat.cast_add,Nat.cast_mul]
 unfold wcu at positive
 unfold groupedPrimary at p
 dsimp only[T,H,h,tau,n₀,n₁,n₃,nR,nF,n₄,nE,wt,wcj] at src cof p ex rr positive ⊢
 have deepBound:=mul_le_mul_of_nonneg_left (uzh q H hq Hhi)
  (Int.natCast_nonneg (uiB f).card)
 dsimp only[H,wcj] at deepBound
 rw[zJu,Nat.cast_add] at positive
 rw[rr]
 rw[zLU,Nat.cast_add] at p positive
 have hn:=mul_nonneg (Int.natCast_nonneg (uh6 f).card) (Int.natCast_nonneg (mixed q f.F))
 linarith only[src,cof,p,ex,positive,deepBound,hn]
attribute [local irreducible] rankKerD localMoment in
theorem whg (q:ℕ) (hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hNo:1000000*t+2284487*n₀+1142110*n₁<=1125920*n₃+108072*tau+284084999999)
  (hGlo:2*n₃+266160<=t+4*n₀+2*n₁)
  (hG:t+4*n₀+2*n₁<=2*n₃+286160)
  (hn0:0<=n₀)
  (hn1:0<=n₁)
  (hf:0<=f)
  (hr:0<=r₄)
  (hEhi:E<=0+8000)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄<=3936928*n₃+283376*E+1003588*tau+0xf44a40967f)
  (hInvoice:3936928*n₃+279000*E+1003588*tau+0xf43dc09680<=4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hTrade:3936928*n₃+271000*E+979588*tau+0xf537c09680<=4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hFourthCount:r₄<=n₁):
  wct q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold wct
 refine ⟨?_,?_,?_⟩
 ·unfold affineWeight
  linarith only[hNo,hGlo,hn0,hn1,hEhi,hNoDirect,hInvoice,hFourthCount]
 ·unfold affineWeight
  linarith only[hNo,hGlo,hn0,hn1,hEhi,hNoDirect,hInvoice,hFourthCount]
 rcases hq with rfl|rfl<;>refine ⟨?_,?_,?_⟩ <;>
  norm_num[rawMargin,affineWeight,sourcePart,cofactorPart,wcu,wca,
   umo.1,umo.2,umn.1,umn.2,wcG.1,wcG.2,wcr.1,wcr.2,
   usM.1,usM.2,wcP.1,wcP.2,usO.1,usO.2,usN.1,usN.2,
   umq.1,umq.2,usL.1,usL.2,umr.1,umr.2]
 ·linarith only[hG,hn0,hn1,hf,hr,hEhi,hNoDirect,hTrade]
 ·linarith only[hG,hn0,hn1,hf,hr,hEhi,hNoDirect,hTrade]
 ·linarith only[hG,hn0,hn1,hf,hr,hEhi,hNoDirect,hTrade]
 ·linarith only[hG,hn0,hn1,hf,hr,hEhi,hNoDirect,hTrade]
 ·linarith only[hG,hn0,hn1,hf,hr,hEhi,hNoDirect,hTrade]
 ·linarith only[hG,hn0,hn1,hf,hr,hEhi,hNoDirect,hTrade]
attribute [local irreducible] rankKerD localMoment in
theorem zfa (q:ℕ) (hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hNo:1000000*t+2284487*n₀+1142110*n₁<=1125920*n₃+108072*tau+284084999999)
  (hGlo:2*n₃+266160<=t+4*n₀+2*n₁)
  (hG:t+4*n₀+2*n₁<=2*n₃+286160)
  (hn0:0<=n₀)
  (hn1:0<=n₁)
  (hn3:0<=n₃)
  (hf:0<=f)
  (hr:0<=r₄)
  (htau0:0<=tau)
  (hEhi:E<=0+8000)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄<=3936928*n₃+283376*E+1003588*tau+0xf44a40967f)
  (hInvoice:3936928*n₃+283376*E+1003588*tau+0xf43dc09680<=4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hFourthCount:r₄<=n₁):
  wct q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold wct
 refine ⟨?_,?_,?_⟩
 ·unfold affineWeight
  linarith only[hNo,hGlo,hn0,hn1,hEhi,hNoDirect,hInvoice,hFourthCount]
 ·unfold affineWeight
  linarith only[hNo,hGlo,hn0,hn1,hEhi,hNoDirect,hInvoice,hFourthCount]
 rcases hq with rfl|rfl<;>refine ⟨?_,?_,?_⟩ <;>
  norm_num[rawMargin,affineWeight,sourcePart,cofactorPart,wcu,wca,
   umo.1,umo.2,umn.1,umn.2,wcG.1,wcG.2,wcr.1,wcr.2,
   usM.1,usM.2,wcP.1,wcP.2,usO.1,usO.2,usN.1,usN.2,
   umq.1,umq.2,usL.1,usL.2,umr.1,umr.2]
 ·linarith only[hG,hn0,hn3,hf,hr,htau0,hEhi,hInvoice]
 ·linarith only[hG,hn0,hn3,hf,hr,htau0,hEhi,hInvoice]
 ·linarith only[hG,hn0,hn3,hf,hr,htau0,hEhi,hInvoice]
 ·linarith only[hG,hn0,hn3,hf,hr,htau0,hEhi,hInvoice]
 ·linarith only[hG,hn0,hn3,hf,hr,htau0,hEhi,hInvoice]
 ·linarith only[hG,hn0,hn3,hf,hr,htau0,hEhi,hInvoice]
attribute [local irreducible] rankKerD localMoment in
theorem zfv (q:ℕ) (hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hNo:1000000*t+2284487*n₀+1142110*n₁<=1125920*n₃+108072*tau+284084999999)
  (hGlo:2*n₃+266160<=t+4*n₀+2*n₁)
  (hG:t+4*n₀+2*n₁<=2*n₃+286160)
  (hn0:0<=n₀)
  (hn1:0<=n₁)
  (hn3:0<=n₃)
  (hf:0<=f)
  (hr:0<=r₄)
  (hEhi:E<=0+8000)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄<=3936928*n₃+283376*E+1003588*tau+0xf44a40967f)
  (hInvoice:3936928*n₃+274000*E+1003588*tau+0xf43dc09680<=4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hTrade:3936928*n₃+344000*E+913588*tau+0xf43dc09680<=4000250*t+6291493*n₀+2984740*n₁+76791*f+244671*r₄)
  (hFourthCount:r₄<=n₁):
  wct q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold wct
 refine ⟨?_,?_,?_⟩
 ·unfold affineWeight
  linarith only[hNo,hGlo,hn0,hn1,hEhi,hNoDirect,hInvoice,hFourthCount]
 ·unfold affineWeight
  linarith only[hNo,hGlo,hn0,hn1,hEhi,hNoDirect,hInvoice,hFourthCount]
 rcases hq with rfl|rfl<;>refine ⟨?_,?_,?_⟩ <;>
  norm_num[rawMargin,affineWeight,sourcePart,cofactorPart,wcu,wca,
   umo.1,umo.2,umn.1,umn.2,wcG.1,wcG.2,wcr.1,wcr.2,
   usM.1,usM.2,wcP.1,wcP.2,usO.1,usO.2,usN.1,usN.2,
   umq.1,umq.2,usL.1,usL.2,umr.1,umr.2]
 ·linarith only[hG,hn0,hn3,hf,hr,hEhi,hInvoice,hTrade]
 ·linarith only[hG,hn0,hn3,hf,hr,hEhi,hInvoice,hTrade]
 ·linarith only[hG,hn0,hn3,hf,hr,hEhi,hInvoice,hTrade]
 ·linarith only[hG,hn0,hn3,hf,hr,hEhi,hInvoice,hTrade]
 ·linarith only[hG,hn0,hn3,hf,hr,hEhi,hInvoice,hTrade]
 ·linarith only[hG,hn0,hn3,hf,hr,hEhi,hInvoice,hTrade]
attribute [local irreducible] rankKerD localMoment in
theorem wyG (q:ℕ) (hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hNo:1000000*t+2284487*n₀+1142110*n₁<=1125920*n₃+108072*tau+284084999999)
  (hMark:f<=n₁+E)
  (hGlo:2*n₃+266160<=t+4*n₀+2*n₁)
  (hG:t+4*n₀+2*n₁<=2*n₃+286160)
  (hn0:0<=n₀)
  (hn1:0<=n₁)
  (hn3:0<=n₃)
  (hf:0<=f)
  (hr:0<=r₄)
  (hEhi:E<=0+8000)
  (hInvoice:3936928*n₃+283376*E+1003588*tau+0xf41e809680<=4000125*t+6226368*n₀+3014615*n₁+56791*f+224671*r₄)
  (hTrade:3936928*n₃+348376*E+933588*tau+0xf41e809680<=4000125*t+6226368*n₀+2964615*n₁+76791*f+244671*r₄)
  (hFourthCount:r₄<=n₁):
  wct q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold wct
 refine ⟨?_,?_,?_⟩
 ·unfold affineWeight
  linarith only[hNo,hMark,hGlo,hn0,hn1,hEhi,hInvoice,hFourthCount]
 ·unfold affineWeight
  linarith only[hNo,hMark,hGlo,hn0,hn1,hEhi,hInvoice,hFourthCount]
 rcases hq with rfl|rfl<;>refine ⟨?_,?_,?_⟩ <;>
  norm_num[rawMargin,affineWeight,sourcePart,cofactorPart,wcu,wca,
   umo.1,umo.2,umn.1,umn.2,wcG.1,wcG.2,wcr.1,wcr.2,
   usM.1,usM.2,wcP.1,wcP.2,usO.1,usO.2,usN.1,usN.2,
   umq.1,umq.2,usL.1,usL.2,umr.1,umr.2]
 ·linarith only[hG,hn0,hn3,hf,hr,hEhi,hInvoice,hTrade]
 ·linarith only[hG,hn0,hn3,hf,hr,hEhi,hInvoice,hTrade]
 ·linarith only[hG,hn0,hn3,hf,hr,hEhi,hInvoice,hTrade]
 ·linarith only[hG,hn0,hn3,hf,hr,hEhi,hInvoice,hTrade]
 ·linarith only[hG,hn0,hn3,hf,hr,hEhi,hInvoice,hTrade]
 ·linarith only[hG,hn0,hn3,hf,hr,hEhi,hInvoice,hTrade]
private theorem uzL {u₀ u₁:I->K} {q:ℕ} (_f:Model u₀ u₁ q):
  2097152*(42*q)+wcB q <=
   0x526f1e874dd20000*q-500000000*q-escapeReserve q-wcl q:=by
 unfold escapeReserve wcl
 simp only[wcB]
 omega
private theorem uxt {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):
  (regular f).card<=2097152:=
 (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
theorem uzB {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874<= f.WF) (wfHi:f.WF<=5667430)
  (height:mixed q f.F<=42*q)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i<=3) (ev:exceptionalCount f+3*(three f).card<=282504)
  (smallOnes:count f.k 1<=262535)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (credit: ∀ z∈S,(wcg:ℤ)*G_val f.WF f.k (Az z)+
    2*(wcb:ℤ)*(((uhD f).card:ℤ)-(Az z ∩ uhD f).card)<=wcU+1)
  (surplus:wcy f den marks):
  FamilyPayment u₀ u₁ q S P Az
   (0x526f1e874dd20000*q-500000000*q-escapeReserve q-wcl q):=by
 have many: ∀ z∈S,A6430<=(Az z).card:=by
  intro z hz
  obtain ⟨d⟩:=native z hz
  exact (by decide:A6430<= ubx.A).trans (d.fitSet ▸ d.D.hAz_card)
 let H:=mixed q f.F
 have hT:H<= wcj q:=height.trans (Nat.mul_le_mul_right q (by decide))
 have wf:wY-1<= f.WF:=(by decide:wY-1<=5242874).trans wfLo
 obtain ⟨Q',E',qn',qd',loss',zcap',weight',order',root'⟩:=uy5 f den red
  wcg wcK (wcj q) H (by decide) hT (by decide) le_rfl wf surplus
 have comb:(uhD f).card<=45000:=by
  rw[u2x]
  exact min_le_left _ _
 have qw':ubm Q' wY<= wcC:=ufw wfHi comb (by omega) weight'
 have zc' (j a:ℕ):((Q'.coeff j).coeff a).natDegree<= wcS q:=
  (zcap' j a).trans (uyx q H height)
 have van' (z:K) (hz:z∈S) (he:z ∉ E'):BCHKSSubstitutionVanish.triEval Q' z (P z)=0:=by
  obtain ⟨d⟩:=native z hz
  have pd:(P z).natDegree<= wY:=d.message ▸ d.D.hPdeg
  have onF:evalContact (ubu f.F z) (P z)=0:=by
   rw[<- d.message,<- d.contact]
   unfold ubY.ubN.F
   exact d.D.hFvan
  have fit (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z:=by
   rw[ubx.udz,<- d.fitSet,d.fullFits,d.message,d.received]
  exact root' z he (P z) (Az z) pd onF fit (fit_load (marks:=marks) d (many z hz))
 have deficit' (z:K) (hz:z∈S):
   (ubm Q' wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q' (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(base:ℤ)*((Az z).card-(ubx.A:ℤ))<= wcU:=by
  obtain ⟨d⟩:=native z hz
  have ch:G_val f.WF f.k (Az z)=(f.WF:ℤ)-1048574 - ∑ i∈Az z,(2*(f.k i:ℤ)-1):=
   uld.uz9 d cap
  have forced:three f ⊆ Az z:=upI d
  have hdef:=ufv _ f.WF _ _ _ _ _ _ _ _ weight' wf (credit z hz) ch
   (wem (marks:=marks) forced cap
    (fun i=>lineOrd Q' (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) order')
  have hA:(A6430:ℤ)<=(ubx.A:ℤ):=by decide
  have hbase:(0:ℤ)<=2*(base:ℤ):=by decide
  nlinarith only[hdef,hA,hbase]
 have ticket:SliceTicket u₀ u₁ q (S \ E') P Az (wcB q):=
  SliceTicket.lineOrder Q' base wdh (wcS q) wcC wcU (usQ q)
   (uzE q hq) qn' qd' zc' qw'
   (fun z hz=>van' z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=>deficit' z (Finset.mem_sdiff.mp hz).1)
 refine ⟨E',1,fun _=>S \ E',fun _=>wcB q,fun _=>Finset.sdiff_subset,?_,fun _=>ticket,?_⟩
 ·intro z hz
  by_cases zz:z∈E'
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw[Fin.sum_univ_one]
  exact (Nat.add_le_add_right (loss'.trans (Nat.mul_le_mul (uxt f) height)) _).trans (uzL f)
end ProximityPrize.SubmissionBinaryLower.ufn.uADfEarlydirectrefund076
namespace ProximityPrize.SubmissionBinaryLower.ufn.uADfEarlydirectrefund376
open ubl (wY N)
open udo (CapWitness)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ucb ubx ucV ucT.Weighted
open ucZ
open udR
open ucF (cut)
open udH (diagonalTop)
open scoped BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
open uzs
private theorem wgt:
  affineMoments 1048575 3104 6274 3105 = ![4822065,9978459840,0,0x252c2fefdb2de0,0x152131ef92d1ff878,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem wgm:
  affineMoments 1048575 3104 6274 6275 = ![14663330,56129072850,0,0xd118c923f4f1ce,0xe175e66c09817a6a4,0,0,0]:=by
 apply udB 1048575 3104 6274 3105 1585 0 3104 0 3105 0 (0) (by decide) _ _ wgt
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem wgq:
  affineMoments 1048575 3104 6274 9379 = ![19480738,91340311858,4986821216,95777137277265598,0x1cde09eeeccd9ebb8c,0x237eedd5b84f83308,39028111349024,7740795039840]:=by
 apply udB 1048575 3104 6274 6275 1552 1 3103 2 3103 2 (-2) (by decide) _ _ wgm
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufc:
  affineMoments 1048575 3104 6274 9379 = ![19480738,91340311858,4986821216,95777137277265598,0x1cde09eeeccd9ebb8c,0x237eedd5b84f83308,39028111349024,7740795039840]:=
 wgq
private theorem wgp:
  affineMoments 1048575 3103 6270 3104 = ![4818960,9968821920,0,0x2522feeeb7c610,0x151a3accb5fd53e78,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem wgl:
  affineMoments 1048575 3103 6270 6270 = ![14644641,56016876718,0,0xd0adc98a6a6993,0xe0d6ebe20e05a8c52,0,0,0]:=by
 apply udB 1048575 3103 6270 3104 1583 0 3103 0 3104 0 (0) (by decide) _ _ wgp
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem wgs:
  affineMoments 1048575 3103 6270 6271 = ![14647744,56036332528,0,0xd0c0577d181a80,0xe0f352ebe9a6dd8f8,0,0,0]:=by
 rw[show (6271:ℕ)=6270+1 by decide,momentsNext,wgl]
 decide +kernel
private theorem wgn:
  affineMoments 1048575 3103 6270 9373 = ![19462048,91204019313,4982000705,95634224360627007,0x1ccefaad3a7ce72616,0x2370ec996cdbc071c,38967961006557,7730816586207]:=by
 apply udB 1048575 3103 6270 6271 1551 1 3103 2 3101 2 (-2) (by decide) _ _ wgs
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem wkK:
  affineMoments 1048575 3103 6270 9374 = ![19462049,91204028686,4982003808,95634234188917379,0x1ccefb0102fa7ed2ca,0x2370ee5537b9d5058,38967990090976,7730826214816]:=by
 rw[show (9374:ℕ)=9373+1 by decide,momentsNext,wgn]
 decide +kernel
theorem ufa:
  affineMoments 1048575 3103 6270 9374 = ![19462049,91204028686,4982003808,95634234188917379,0x1ccefb0102fa7ed2ca,0x2370ee5537b9d5058,38967990090976,7730826214816]:=
 wkK
open ucT.Weighted udo
noncomputable abbrev base:ℕ:=1959
noncomputable abbrev wcg:ℕ:=3104
noncomputable abbrev regularDepth:ℕ:=1145
noncomputable abbrev wcd:ℕ:=584
noncomputable abbrev wcb:ℕ:=83
abbrev wcK:ℕ:=6274
abbrev wdh:ℕ:=18690
abbrev wcC:ℕ:=20240568007
abbrev wcU:ℕ:=162669999
abbrev wcj (q:ℕ):=928670148*q
abbrev wcS (q:ℕ):=928800516*q
abbrev wcB (q:ℕ):=0x526ec3943d57c000*q
def usQ (q:ℕ):CapWitness:=
 ⟨true,623,11264222823,115,190,428055,6394657733,(if q=1 then 17656783404 else 32117325123),0,0⟩
theorem uzE (q:ℕ) (hq:q=1\/q=2):
  uhe.allowance base wdh wcC wcU q (wcS q)
   (wcB q) (usQ q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uyx (q H:ℕ) (height:H<=42*q):
  wcj q+wcg*H<= wcS q:=by
 simp only[wcj,wcg,wcS]
 omega
def sourceWeight (nReg nThree nFinite:ℕ):ℕ:=
 2*(base*A6430+(regularDepth*nReg+wcd*nThree)+wcb*nFinite)-1
theorem ufw {W WF nReg nThree nFinite:ℕ}
  (wf:WF<=5667430) (three:nFinite<=45000) (hv:nThree<=94168)
  (raw:W+2*regularDepth*nReg<= sourceWeight nReg nThree nFinite+wcg*(WF-1048574)):
  W<= wcC:=by
 have raw':=raw.trans (Nat.add_le_add_left
  (Nat.mul_le_mul_left wcg (Nat.sub_le_sub_right wf 1048574))
  (sourceWeight nReg nThree nFinite))
 have pos:1<=2*(base*A6430+(regularDepth*nReg+wcd*nThree)+wcb*nFinite):=
  (by decide:1<=2*(base*A6430)).trans
   (Nat.mul_le_mul_left _ ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))
 unfold sourceWeight at raw'
 zify [pos] at raw' three hv ⊢
 norm_num[base,A6430,regularDepth,wcd,wcb,wcg,wcC] at raw' ⊢
 omega
theorem ufv (W WF nReg nThree nFinite fits fitFinite:ℕ)
  (G lineSum charge:ℤ)
  (raw:W+2*regularDepth*nReg<= sourceWeight nReg nThree nFinite+wcg*(WF-1048574))
  (wf:1048574<= WF)
  (credit:(wcg:ℤ)*G+2*(wcb:ℤ)*((nFinite:ℤ)-fitFinite)<=wcU+1) (rootGap:G=(WF:ℤ)-1048574-charge)
  (order:(2*base:ℤ)*fits+2*wcd*nThree+2*wcb*fitFinite+wcg*charge<= lineSum):
  (W:ℤ)-lineSum+2*base*(fits-(A6430:ℤ))<= wcU:=by
 have sp:1<=2*(base*A6430+(regularDepth*nReg+wcd*nThree)+wcb*nFinite):=by
  simp only[base,A6430,regularDepth,wcd,wcb]
  omega
 unfold sourceWeight at raw
 zify [sp,wf] at raw
 simp only[base,A6430,wcd,wcb,wcg,wcU] at raw order credit ⊢
 omega
open uld (finiteOnes zvn)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucq ucZ
open ucz uck uf8 ucK
open udC ueF
open ucb ucF uby
open uda
open udj (regular three)
open ueK (exceptional)
open ubx (linePow)
open udD (G_val)
open ucg (count)
open ucu (exceptionalCount)
open udH (udb)
open ueS ucV
open scoped Classical
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation (priority:=high) "X" =>Polynomial.X
noncomputable def primary {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I) (marks:Bool:=true):=
 base+(if i∈regular f then regularDepth else 0)+(if i∈three f then wcd else 0) +
  (if i∈uhD f then wcb else 0)
noncomputable def missed {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I) (marks:Bool:=true):=
 (if i∈regular f then regularDepth else 0)+(if i∈uhD f then wcb else 0)
noncomputable def W {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (marks:Bool:=true):ℕ:=
 sourceWeight (regular f).card (three f).card (uhD f).card
private theorem uxb {J:Type} [Fintype J] [DecidableEq J]
  (R F B A M:Finset J) (all:B ⊆ A) (full: ∀ i,i ∉ A->(i∈F↔i∈M)) (many:A6430<= A.card):
  sourceWeight R.card B.card F.card <
   ∑ i,if i∈A then 2*(base+(if i∈R then regularDepth else 0) +
     (if i∈B then wcd else 0)+(if i∈F then wcb else 0))
    else 2*((if i∈R then regularDepth else 0)+(if i∈M then wcb else 0)):=by
 have h (i:J):
   (if i∈A then 2*(base+(if i∈R then regularDepth else 0) +
     (if i∈B then wcd else 0)+(if i∈F then wcb else 0))
    else 2*((if i∈R then regularDepth else 0)+(if i∈M then wcb else 0))) =
   ((if i∈A then 2*base else 0)+(if i∈R then 2*regularDepth else 0) +
    (if i∈B then 2*wcd else 0)+(if i∈F then 2*wcb else 0)):=by
  by_cases hi:i∈A
  ·simp only[ite_eq_left hi];split_ifs<;>rfl
  ·have nb:i ∉ B:=fun h=>hi (all h)
   have nf:=full i hi
   simp only[ite_eq_right hi,ite_eq_right nb,nf,zero_add,add_zero]
   split_ifs<;>rfl
 simp only[h,Finset.sum_add_distrib,<- Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
  Finset.sum_const,smul_eq_mul,sourceWeight,base,A6430,regularDepth,wcd,wcb]
 dsimp only[A6430] at many
 omega
theorem upI {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az):
  three f ⊆ Az:=by
 intro i hi
 rw[<- d.fitSet]
 exact d.forcedFits i (d.orders ▸ (Finset.mem_filter.mp hi).2)
theorem fit_load {u₀ u₁:I->K} {q:ℕ} {marks:Bool} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az) (many:A6430<= Az.card):
  W f marks < ∑ i,if i∈Az then 2*primary f i marks else 2*missed f i marks:=
 uxb (regular f) (uhD f) (three f) Az (uhD f) (upI d)
  (fun _ _=>Iff.rfl) many
theorem order_at (k r t b l:ℕ) (hk:k<=3)
  (eq:resultantOrder (1959+r+t+b) k wcg<= l+2*r):
  (2*1959:ℤ)+2*t+2*b+wcg*(2*(k:ℤ)-1)<= l:=by
 interval_cases k<;>simp[resultantOrder,wcg] at eq ⊢<;>omega
theorem wem {u₀ u₁:I->K} {q:ℕ} {marks:Bool} {f:Model u₀ u₁ q}
  {Az:Finset I} (forced:three f ⊆ Az) (cap: ∀ i,f.k i<=3)
  (L:I->ℕ) (low: ∀ i,resultantOrder (primary f i marks) (f.k i) wcg <=
   L i+(if i∈regular f then 2*regularDepth else 0)):
  (2*base:ℤ)*Az.card+2*wcd*(three f).card +
   2*wcb*(Az ∩ uhD f).card+wcg*(∑ i∈Az,(2*(f.k i:ℤ)-1)) <=
   ∑ i∈Az,(L i:ℤ):=by
 have site (i:I):
   (2*base:ℤ)+(if i∈three f then (2*wcd:ℤ) else 0) +
    (if i∈uhD f then (2*wcb:ℤ) else 0)+wcg*(2*(f.k i:ℤ)-1)<= L i:=by
  have h:=order_at (f.k i) (if i∈regular f then regularDepth else 0)
   (if i∈three f then wcd else 0) (if i∈uhD f then wcb else 0)
   (L i) (cap i) (by simpa only [primary,base,wcg,mul_ite,mul_zero] using low i)
  push_cast at h
  norm_num[base,wcg,regularDepth,wcd,wcb,mul_ite,mul_zero] at h ⊢
  exact h
 have h:=Finset.sum_le_sum (s:=Az) (fun i _=>site i)
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib] at h
 rw[<- Finset.sum_filter,<- Finset.sum_filter] at h
 rw[Finset.filter_mem_eq_inter,Finset.filter_mem_eq_inter,
  Finset.inter_eq_right.mpr forced,Finset.sum_const,Finset.sum_const,Finset.sum_const,
  <- Finset.mul_sum] at h
 simpa only [nsmul_eq_mul,mul_comm] using h
noncomputable abbrev wcN (n₁ n₂ n₄:ℕ):=Fin n₁ ⊕ Fin n₂ ⊕ Fin n₄
def ui7 {n₁ n₂ n₄:ℕ}:wcN n₁ n₂ n₄->ℕ:=Sum.elim (fun _=>3) (fun _=>1)
def wdi {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (d:K[X][X])
  (s J T H:ℕ) (marks:Bool:=true):Prop:=
 (∑ i,Fintype.card (Seeds (primary f i marks) s q T)) +
  (regular f).card*Fintype.card (ubo.TightTests 3104 s 1145 J q (T+s*H)) +
  Fintype.card (ud2 (wcN (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>83)) +
  Fintype.card (GradedSlots wY (W f marks-f.WF) (s-1) q (T-mixed q f.F) (J-4) d.natDegree (seedDegree d)) <
 Fintype.card (GradedSlots wY (W f marks) s q T J d.natDegree (seedDegree d)) +
  (∑ i,Fintype.card (Seeds (primary f i marks-f.k i) (s-1) q (T-H))) +
  Fintype.card (ud7 (wcN (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>83) ui7)
def wcy {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (d:K[X][X]) (marks:Bool:=true):Prop:=
 wdi f d wcg wcK (wcj q) (mixed q f.F) marks
private theorem enum {J:Type} [DecidableEq J] (S:Finset J):
  ∃ reg:Fin S.card->J,(∀ r,reg r∈S)/\∀ i∈S,∃ r,reg r=i:=by
 let e:Fin S.card ≃ ↥S:=(Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
 refine ⟨fun r=>(e r).val,fun r=>(e r).property,?_⟩
 intro i hi
 exact ⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)⟩
private theorem ueH {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (f:Model u₀ u₁ q)
  (i:I) (hit:i∈regular f):f.k i=2/\
   evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0/\primary f i marks=3104/\missed f i marks=1145:=by
 have h:=(Finset.mem_filter.mp hit).2
 have hn:i ∉ three f:=fun m=>(by decide:(2:ℕ)≠3)
  (h.1.symm.trans (Finset.mem_filter.mp m).2)
 have hs:i ∉ uhD f:=by
  intro hi
  rcases Finset.mem_union.mp (u2y hi) with ht | h₁
  ·exact h.2 (ukj.mp ht).2.1
  ·exact (by decide:(2:ℕ)≠1) (h.1.symm.trans (uir.mp h₁).1)
 exact ⟨h.1,h.2,by simp[primary,base,regularDepth,hit,hn,hs],
  by simp[missed,regularDepth,hit,hs]⟩
private theorem uyf {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (f:Model u₀ u₁ q)
  (i:I) (hit:i∈uhD f):missed f i marks=83:=by
 have ex:exceptional f i:=by
  rcases Finset.mem_union.mp (u2y hit) with ht | h₁
  ·exact (ukj.mp ht).2.1
  ·exact (uir.mp h₁).2.1
 have hr:i ∉ regular f:=fun m=>(Finset.mem_filter.mp m).2.2 ex
 simp[missed,hr,hit,wcb]
private theorem uzc {R:Type} [Fintype R] (m:R->ℕ) (s J q T:ℕ)
  (h: ∀ i,m i=3104):
  (∑ i,Fintype.card (ubo.TightTests (m i) s 1145 J q T)) =
   Fintype.card R*Fintype.card (ubo.TightTests 3104 s 1145 J q T):=by
 simp only[h,Finset.sum_const,smul_eq_mul,Finset.card_univ]
private theorem uyg {u₀ u₁:I->K} {q H:ℕ} (f:Model u₀ u₁ q)
  (height:mixed q f.F<= H) (i:I) (hi:i∈wel f):
  ∃ L:Fibre K,L≠0/\Bounds L 0 3 H/\
   (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0 =
    (X:Fibre K)^1*L:=by
 have k:=(uir.mp hi).1
 obtain ⟨L,n,b,e⟩:=zze f height i hi
 rw[k] at e
 exact ⟨L,n,b,e⟩
theorem uy5 {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (f:Model u₀ u₁ q)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (s J T H:ℕ) (hs:1<= s) (hH:H<= T) (room:4<= J+s)
  (height:mixed q f.F<= H) (wf:wY-1<= f.WF) (surplus:wdi f d s J T H marks):
  ∃ (Q:BiPoly (Polynomial K)) (E:Finset K),Q≠0/\Q.natDegree<= J+4*s/\
   E.card<=(regular f).card*H/\(∀ j a,((Q.coeff j).coeff a).natDegree<= T+s*H)/\
   ubm Q wY+2*regularDepth*(regular f).card<= W f marks+s*(f.WF-(wY-1))/\
   (∀ i,resultantOrder (primary f i marks) (f.k i) s<= lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) +
    (if i∈regular f then 2*regularDepth else 0))/\
   ∀ z ∉ E,∀ (P:K[X]) (fits:Finset I),P.natDegree<= wY->evalContact (ubu f.F z) P=0->
    (∀ i,i∈fits↔P.eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z)->
    W f marks<(∑ i,if i∈fits then 2*primary f i marks else 2*missed f i marks)->
    BCHKSSubstitutionVanish.triEval Q z P=0:=by
 obtain ⟨r,rmem,ronto⟩:=enum (regular f)
 obtain ⟨e₁,mem₁,onto₁⟩:=enum (ukc f)
 obtain ⟨e₄,mem₄,onto₄⟩:=enum (uh6 f)
 obtain ⟨e₂,mem₂,onto₂⟩:=enum (uiB f)
 let e:wcN (ukc f).card (uiB f).card (uh6 f).card->I:=Sum.elim e₁ (Sum.elim e₂ e₄)
 have tails (i:wcN (ukc f).card (uiB f).card (uh6 f).card):
   ∃ r:ℕ,r<=5/\∃ L:Fibre K,L≠0/\Bounds L 0 (ui7 i) H/\
    (localized (BinaryIRSProfile.domain (e i)) (linePow u₀ u₁ q (e i)) f.fc).coeff 0 =
     (X:Fibre K)^r*L:=by
  cases i with
  | inl a=>exact ⟨1,by decide,uyg f height (e₁ a) (Finset.mem_inter.mp (Finset.mem_sdiff.mp (mem₁ a)).1).2⟩
  | inr t=>cases t with
   | inr c=>
    have hi:=(Finset.mem_inter.mp (mem₄ c)).2
    obtain ⟨L,n,b,h⟩:=zzc f height (e₄ c) hi
    rw[(uir.mp (Finset.mem_filter.mp hi).1).1] at h
    exact ⟨1,by decide,L,n,b,h⟩
   | inl b=>exact uxN f height (e₂ b) (Finset.mem_inter.mp (mem₂ b)).2
 choose er erle L Ln Lb Lf using tails
 have budget:
   (∑ i,Fintype.card (Seeds (primary f i marks) s q T)) +
    (∑ j,Fintype.card (ubo.TightTests (primary f (r j) marks) s 1145 J q (T+s*H))) +
    Fintype.card (ud2 (wcN (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>83)) +
    Fintype.card (GradedSlots wY (W f marks-wdeg wY f.F) (s-1) q (T-mixed q f.F) (J-4) d.natDegree (seedDegree d)) <
   Fintype.card (GradedSlots wY (W f marks) s q T J d.natDegree (seedDegree d)) +
    (∑ i,Fintype.card (Seeds (primary f i marks-f.k i) (s-1) q (T-H))) +
    Fintype.card (ud7 (wcN (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>83) ui7):=by
  rw[uzc _ s J q _ (fun i=>(ueH (marks:=marks) f _ (rmem i)).2.2.1),Fintype.card_fin,f.fw]
  exact surplus
 have cover (i:I) (hi:i∈regular f): ∃ j,r j=i/\(1145:ℕ)=regularDepth:=by
  obtain ⟨j,hj⟩:=ronto i hi
  exact ⟨j,hj,rfl⟩
 have mark (i:I) (non:missed f i marks≠0):
   (∃ j,r j=i/\1145=missed f i marks)\/(∃ j,e j=i/\83=missed f i marks):=by
  by_cases hr:i∈regular f
  ·obtain ⟨j,hj⟩:=ronto i hr
   exact Or.inl ⟨j,hj,(ueH (marks:=marks) f i hr).2.2.2.symm⟩
  by_cases hf:i∈uhD f
  ·have hmiss:=(uyf (marks:=marks) f i hf).symm
   rw[ur5] at hf
   rcases Finset.mem_union.mp hf with h₂ | h₁
   ·obtain ⟨j,hj⟩:=onto₂ i h₂
    exact Or.inr ⟨Sum.inr (Sum.inl j),hj,hmiss⟩
   ·by_cases t:i∈uh6 f
    ·obtain ⟨j,hj⟩:=onto₄ i t
     exact Or.inr ⟨Sum.inr (Sum.inr j),hj,hmiss⟩
    obtain ⟨j,hj⟩:=onto₁ i (Finset.mem_sdiff.mpr ⟨h₁,t⟩)
    exact Or.inr ⟨Sum.inl j,hj,hmiss⟩
  ·simp[missed,hr,hf] at non
 have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 obtain ⟨Q,E,qn,qd,loss,seed,wt,ord,van⟩:=zTn (W:=W f marks)
  (J:=J) (JB:=J+s) (by decide:1<wY) hs hH (Or.inr le_rfl)
  BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) regularDepth f.k
  (fun i=>primary f i marks) (fun i=>missed f i marks)
  (fun _=>1145) (fun _=>83) er cover mark f.fc f.F f.eq height f.irreducible f.slope f.invariant
  f.fw.le wf f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
  d red.1 red.2.1 cd (fun i=>(ueH (marks:=marks) f _ (rmem i)).1)
  (fun i=>(ueH (marks:=marks) f _ (rmem i)).2.1)
  L ui7 (fun i=>by cases i<;>simp[ui7]<;>omega) Ln erle Lb Lf (1:K[X]) one_ne_zero (fun _=>by simp) 0 (W f marks) (by simp)
  (by intro u h₁ h₂;simp) (by
   intro i
   cases i with
   | inl a=>exact (uir.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp (mem₁ a)).1).2).2.1
   | inr t=>cases t with
    | inr c=>exact (uir.mp (Finset.mem_filter.mp (Finset.mem_inter.mp (mem₄ c)).2).1).2.1
    | inl b=>exact (ukj.mp (Finset.mem_inter.mp (mem₂ b)).2).2.1)
  (by
   have empty:Fintype.card (uwS 0 J s (T+s*H) (1:K[X]).natDegree)=0:=
    Fintype.card_eq_zero_iff.mpr ⟨fun y=>Fin.elim0 y.1⟩
   simpa only[empty,add_zero] using budget)
 rw[Fintype.card_fin] at loss
 refine ⟨Q,E,qn,qd,loss,seed,wt,ord,?_⟩
 intro z hz P fits hp hf hit load
 exact van z hz P fits hp hf hit isCoprime_one_left load
noncomputable def uo2 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (tau h J T:ℕ) (marks:Bool:=true):ℤ:=
 let s:=wcg
 let H:=mixed q f.F
 let lhs:=
  (∑ i,Fintype.card (Seeds (primary f i marks) s q T)) +
  (regular f).card*Fintype.card (ubo.TightTests 3104 s 1145 J q (T+s*H)) +
  Fintype.card (ud2 (wcN (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>83)) +
  gradedCount wY (W f marks-f.WF) (s-1) q (T-H) (J-4) tau h
 let rhs:=gradedCount wY (W f marks) s q T J tau h +
  (∑ i,Fintype.card (Seeds (primary f i marks-f.k i) (s-1) q (T-H))) +
  Fintype.card (ud7 (wcN (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>83) ui7)
 (rhs:ℤ)-lhs
theorem uzW {u₀ u₁:I->K} {q:ℕ} {marks:Bool}
  (f:Model u₀ u₁ q) (d:K[X][X]):
  wcy f d marks↔
   0 < uo2 f d.natDegree (seedDegree d) wcK (wcj q) marks:=by
 unfold wcy wdi uo2
 simp only[sub_pos,Int.ofNat_lt,uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
def wca (q T H m k:ℕ):ℤ:=
 (rankKerD m 3104:ℤ)*(T+1)-q*localMoment m 3104 -
  ((rankKerD (m-k) 3103:ℤ)*((T:ℤ)-H+1)-q*localMoment (m-k) 3103)
def groupedPrimary (q T H n₀ n₁ n₃ nReg nFin nSh:ℕ):ℤ:=
 let c:=wca q T H 1959 2
 let a:=wca q T H 1959 1
 2097152*c+(n₀:ℤ)*(wca q T H 1959 0-c)+n₁*(a-c) +
  n₃*(wca q T H 2543 3-c)+nReg*(wca q T H 3104 2-c) +
  nFin*(wca q T H 2042 2-c)+nSh*(wca q T H 2042 1-a)
theorem uzF {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (f:Model u₀ u₁ q) (T H:ℕ)
  (cap: ∀ i,f.k i<=3):
  (∑ i,wca q T H (primary f i marks) (f.k i)) =
   groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
    (regular f).card (uiB f).card (uno f).card:=by
 let c:=wca q T H 1959 2
 let a:=wca q T H 1959 1
 have term (i:I):
   wca q T H (primary f i marks) (f.k i) =
   c+(if f.k i=0 then wca q T H 1959 0-c else 0) +
    (if f.k i=1 then a-c else 0)+(if f.k i=3 then wca q T H 2543 3-c else 0) +
    (if i∈regular f then wca q T H 3104 2-c else 0) +
    (if i∈uiB f then wca q T H 2042 2-c else 0) +
    (if i∈uno f then wca q T H 2042 1-a else 0):=by
  have hi:=cap i
  by_cases deep:i∈uiB f
  ·obtain ⟨kd,ex,_⟩:=ukj.mp (Finset.mem_inter.mp deep).2
   have nr:i∉regular f:=fun h=>(Finset.mem_filter.mp h).2.2 ex
   have ns:i ∉ uno f:=fun h=>(by decide:(2:ℕ)≠1)
    (kd.symm.trans (uir.mp (Finset.mem_inter.mp h).2).1)
   simp[primary,ur5,three,kd,nr,deep,ns,c,base,wcb]
  by_cases sh:i∈uno f
  ·obtain ⟨kd,ex,_⟩:=uir.mp (Finset.mem_inter.mp sh).2
   simp[primary,ur5,three,regular,kd,deep,sh,c,a,base,wcb]<;>ring
  interval_cases k:f.k i <;>
   simp[primary,ur5,regular,three,deep,sh,k,c,a,base,regularDepth,wcd] <;>
   split_ifs<;>simp_all [Finset.mem_filter]
 simp only[term,Finset.sum_add_distrib,<- Finset.sum_filter,Finset.filter_mem_eq_inter,
  Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
  BinaryLargeGap.index_card,count,groupedPrimary]
 rfl
private theorem wd3 (q T H m k:ℕ) (height:H<= T)
  (p:q*(3104+2*m)<= T+1) (c:q*(3103+2*(m-k))<= T-H+1):
  (Fintype.card (Seeds m 3104 q T):ℤ)-Fintype.card (Seeds (m-k) 3103 q (T-H)) =
   wca q T H m k:=by
 have a:=udb m 3104 q T p
 have b:=udb (m-k) 3103 q (T-H) c
 unfold wca
 zify [height] at a b
 omega
theorem uzG {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (H:ℕ) (height:H<=42*q) (cap: ∀ i,f.k i<=3):
  let T:=wcj q
  ((∑ i,Fintype.card (Seeds (primary f i marks) 3104 q T):ℕ):ℤ) -
   ((∑ i,Fintype.card (Seeds (primary f i marks-f.k i) 3103 q (T-H)):ℕ):ℤ) =
   groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
    (regular f).card (uiB f).card (uno f).card:=by
 intro T
 have wide:30000*q<= T:=Nat.mul_le_mul_right q (by decide)
 have room (m k:ℕ) (hm:m<=12000):
   H<= T/\q*(3104+2*m)<= T+1/\q*(3103+2*(m-k))<= T-H+1:=by
  have sub:=Nat.sub_le m k
  rcases hq with rfl | rfl<;>omega
 have eq (i:I):(Fintype.card (Seeds (primary f i marks) 3104 q T):ℤ) -
   Fintype.card (Seeds (primary f i marks-f.k i) 3103 q (T-H)) =
   wca q T H (primary f i marks) (f.k i):=by
  have upper:primary f i marks<=12000:=by unfold primary;split_ifs<;>decide
  obtain ⟨h,p,c⟩:=room (primary f i marks) (f.k i) upper
  exact wd3 q T H _ _ h p c
 rw[<- uzF (marks:=marks) f T H cap]
 simp only[Nat.cast_sum,<- Finset.sum_sub_distrib,eq]
private theorem ufr:(∑ i∈Finset.range 83,((3104:ℤ)+2*i+1))=264521:=by
 decide +kernel
private theorem uf7:
  (∑ i∈Finset.range 83,((3104:ℤ)+2*i+1)*(3*(i:ℤ)+9378+5*i+1))=2568467619:=by
 decide +kernel
private theorem uzZ (n T H:ℕ) (ht:H<= T):
  (Fintype.card (ud2 (Fin n) 3104 9378 T H (fun _=>83)):ℤ) -
   Fintype.card (ud7 (Fin n) 3104 9378 T H (fun _=>83) (fun _=>3)) <=
   n*(793563*((T:ℤ)+1)+2568467619*H):=by
 have single:
   (∑ i:Fin 83,(((ugH 3104 9378 T H i.val).card:ℤ)-(ugN 3104 9378 T H 3 i.val).card)) <=
    793563*((T:ℤ)+1)+2568467619*H:=by
  have hsum:(∑ i∈Finset.range 83,((3104:ℤ)+2*i+1)*(3*((T:ℤ)+i*H+1)+(9378+5*(i:ℤ)+1)*H)) =
    793563*((T:ℤ)+1)+2568467619*H:=by
   have hsplit:(∑ i∈Finset.range 83,((3104:ℤ)+2*i+1)*(3*((T:ℤ)+i*H+1)+(9378+5*(i:ℤ)+1)*H)) =
     (3*((T:ℤ)+1))*(∑ i∈Finset.range 83,((3104:ℤ)+2*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 83,((3104:ℤ)+2*i+1)*(3*(i:ℤ)+9378+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,<- Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,ufr,uf7];ring
  rw[<- hsum,<- Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[card_box,card_box]
  have h1:H<= T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:3<=9378+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0<=((3104:ℤ)+3*(i:ℕ)+1)*(3*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ud2 (Fin n) 3104 9378 T H (fun _=>83)):ℤ) =
   (n:ℤ)*(∑ i:Fin 83,((ugH 3104 9378 T H i.val).card:ℤ)):=by
  simp only[ud2,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ud7 (Fin n) 3104 9378 T H (fun _=>83) (fun _=>3)):ℤ) =
   (n:ℤ)*(∑ i:Fin 83,((ugN 3104 9378 T H 3 i.val).card:ℤ)):=by
  simp only[ud7,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,<- mul_sub,<- Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
private theorem uza:
  (∑ i∈Finset.range 83,((3104:ℤ)+2*i+1)*(1*(i:ℤ)+9378+5*i+1))=2546586329:=by
 decide +kernel
private theorem usb (n T H:ℕ) (ht:H<= T):
  (Fintype.card (ud2 (Fin n) 3104 9378 T H (fun _=>83)):ℤ) -
   Fintype.card (ud7 (Fin n) 3104 9378 T H (fun _=>83) (fun _=>1)) <=
   n*(264521*((T:ℤ)+1)+2546586329*H):=by
 have single:
   (∑ i:Fin 83,(((ugH 3104 9378 T H i.val).card:ℤ)-(ugN 3104 9378 T H 1 i.val).card)) <=
    264521*((T:ℤ)+1)+2546586329*H:=by
  have hsum:(∑ i∈Finset.range 83,((3104:ℤ)+2*i+1)*(1*((T:ℤ)+i*H+1)+(9378+5*(i:ℤ)+1)*H)) =
    264521*((T:ℤ)+1)+2546586329*H:=by
   have hsplit:(∑ i∈Finset.range 83,((3104:ℤ)+2*i+1)*(1*((T:ℤ)+i*H+1)+(9378+5*(i:ℤ)+1)*H)) =
     (1*((T:ℤ)+1))*(∑ i∈Finset.range 83,((3104:ℤ)+2*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 83,((3104:ℤ)+2*i+1)*(1*(i:ℤ)+9378+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,<- Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,ufr,uza];ring
  rw[<- hsum,<- Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[card_box,card_box]
  have h1:H<= T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:1<=9378+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0<=((3104:ℤ)+3*(i:ℕ)+1)*(1*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ud2 (Fin n) 3104 9378 T H (fun _=>83)):ℤ) =
   (n:ℤ)*(∑ i:Fin 83,((ugH 3104 9378 T H i.val).card:ℤ)):=by
  simp only[ud2,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ud7 (Fin n) 3104 9378 T H (fun _=>83) (fun _=>1)):ℤ) =
   (n:ℤ)*(∑ i:Fin 83,((ugN 3104 9378 T H 1 i.val).card:ℤ)):=by
  simp only[ud7,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,<- mul_sub,<- Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
private theorem tail_debt (n₁ n₂ n₄ T H:ℕ) (ht:H<= T):
  (Fintype.card (ud2 (wcN n₁ n₂ n₄) 3104 9378 T H (fun _=>83)):ℤ) -
   Fintype.card (ud7 (wcN n₁ n₂ n₄) 3104 9378 T H (fun _=>83) ui7) <=
   n₁*(793563*((T:ℤ)+1)+2568467619*H) +
   n₂*(264521*((T:ℤ)+1)+2546586329*H) +
   n₄*(264521*((T:ℤ)+1)+2546586329*H):=by
 have a:=uzZ n₁ T H ht
 have b:=usb n₂ T H ht
 have c:=usb n₄ T H ht
 conv_lhs=>rhs;rw[Fintype.card_sigma]
 conv_lhs=>lhs;rw[Fintype.card_sigma]
 rw[Fintype.card_sigma,Fintype.card_sigma] at a b c
 simp only[wcN,Fintype.sum_sum_type,ui7,Sum.elim_inl,Sum.elim_inr,Nat.cast_add] at a b c ⊢
 rw[add_sub_add_comm,add_sub_add_comm]
 rw[<-add_assoc];exact add_le_add (add_le_add a b) c
def affineWeight (n₀ n₁ n₃ E f:ℤ):ℤ:=
 10588658839-2290*(n₀+n₁+E)+(-1122)*n₃+166*f
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=928670148*q
 (W+1)*((T+1)*19480738-q*91340311858-h*4986821216) -
  (T+1)*95777137277265598+q*0x1cde09eeeccd9ebb8c+h*0x237eedd5b84f83308 -
  tau*((T+1)*4986821216-q*39028111349024-h*7740795039840)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=928670148*q
 (W-WF+2)*((T-H+1)*19462049-q*91204028686-h*4982003808) -
  (T-H+1)*95634234188917379+q*0x1ccefb0102fa7ed2ca+h*0x2370ee5537b9d5058 -
  tau*((T-H+1)*4982003808-q*38967990090976-h*7730826214816)
def wcu (q H:ℕ) (n₀ n₁ n₃ nReg f r₄:ℤ):ℤ:=
 let T:ℕ:=928670148*q
 let c:=wca q T H 1959 2
 let a:=wca q T H 1959 1
 2097152*c+n₀*(wca q T H 1959 0-c)+n₁*(a-c) +
  n₃*(wca q T H 2543 3-c)+nReg*(wca q T H 3104 2-c) +
  f*(wca q T H 2042 1-a) +
  nReg*(4940675*((T:ℤ)+3104*H+1)-81433992695*q)+f*(793563*((T:ℤ)+1)+2568467619*H)-r₄*(529042*((T:ℤ)+1))
def rawMargin (q H h:ℕ) (t n₀ n₁ n₃ E f r₄ tau:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E f
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  2*wcu q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) f r₄
def wct (q:ℕ) (t n₀ n₁ n₃ E f r₄ tau:ℤ):Prop:=
 (1048575*(6274+3104)+3104*tau<= affineWeight n₀ n₁ n₃ E f)/\
 (1048575*(6274+3104-5)+3103*tau<= affineWeight n₀ n₁ n₃ E f-(t+5242874))/\
 0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E f r₄ tau/\
 0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E f r₄ tau/\
 0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E f r₄ tau
theorem uzJ (q H h:ℕ) (hq:q=1\/q=2)
  (_lo:5*q<= H) (hi:H<=42*q) (seed:h+5*q<= H)
  (t n₀ n₁ n₃ E f r₄ tau:ℤ) (positive:wct q t n₀ n₁ n₃ E f r₄ tau):
  0 < rawMargin q H h t n₀ n₁ n₃ E f r₄ tau:=by
 obtain ⟨_,_,p₀,p₁,p₂⟩:=positive
 have eq:37*(q:ℤ)*rawMargin q H h t n₀ n₁ n₃ E f r₄ tau =
   (42*(q:ℤ)-H)*rawMargin q (5*q) 0 t n₀ n₁ n₃ E f r₄ tau +
   ((H:ℤ)-5*q-h)*rawMargin q (42*q) 0 t n₀ n₁ n₃ E f r₄ tau +
   h*rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E f r₄ tau:=by
  unfold rawMargin sourcePart cofactorPart wcu wca
  push_cast
  ring
 have qp:0<q:=by omega
 have a:0<=42*(q:ℤ)-H:=by omega
 have b:0<=(H:ℤ)-5*q-h:=by omega
 have c:0<=(h:ℤ):=by omega
 by_contra! bad
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0<=37*(q:ℤ)) bad
 rcases (show 0<42*(q:ℤ)-H\/0<(H:ℤ)-5*q-h\/0<(h:ℤ) by omega) with e | e | e
 ·have ap:=mul_pos e p₀;have bp:=mul_nonneg b p₁.le;have cp:=mul_nonneg c p₂.le;omega
 ·have ap:=mul_nonneg a p₀.le;have bp:=mul_pos e p₁;have cp:=mul_nonneg c p₂.le;omega
 ·have ap:=mul_nonneg a p₀.le;have bp:=mul_nonneg b p₁.le;have cp:=mul_pos e p₂;omega
def wc4 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (tau:ℕ) (marks:Bool:=true):Prop:=
 wct q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3)
  (exceptionalCount f) (uhD f).card (uh6 f).card tau
private theorem uf1 (r n₀ n₁ n₃ E f:ℕ) (part:n₀+n₁+n₃+r+E=2097152):
  (sourceWeight r n₃ f:ℤ)=affineWeight n₀ n₁ n₃ E f:=by
 have nz:1<=2*(base*A6430+(regularDepth*r+wcd*n₃)+wcb*f):=
  (by decide:1<=2*(base*A6430)).trans
   (Nat.mul_le_mul_left _ ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))
 unfold sourceWeight affineWeight
 push_cast [Nat.cast_sub nz]
 norm_num[base,A6430,regularDepth,wcd,wcb]
 omega
private theorem uzg (q W WF tau:ℕ) (n₀ n₁ n₃ E f r₄:ℤ)
  (w:(W:ℤ)=affineWeight n₀ n₁ n₃ E f)
  (pass:wct q ((WF:ℤ)-5242874) n₀ n₁ n₃ E f r₄ tau):
  1048575*(6274+3104)+3104*tau<= W/\1048575*(6270+3103)+3103*tau<= W-WF/\WF<= W:=by
 obtain ⟨sr,cr,_,_,_⟩:=pass
 rw[<- w] at sr cr
 exact ⟨by omega,by omega,by omega⟩
private theorem wen (q H h:ℕ) (hq:q=1\/q=2) (height:H<=42*q) (bound:h+5*q<= H):
  q*(6274+3104)+h*3104<= wcj q+1/\q*(6274+3104-5)+h*3103<= wcj q-H+1/\H<= wcj q:=by
 rcases hq with rfl | rfl<;>simp only[wcj]<;>omega
private theorem upv (q h W tau:ℕ):
  rectangleDimension 1048575 W 3104 q (wcj q) 6274 tau h 1=sourcePart q h W tau:=by
 rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
 rw[ufc]
 norm_num[sourcePart,wcj]
private theorem upn (q H h W WF tau:ℕ) (hWF:WF<= W) (hH:H<= wcj q):
  rectangleDimension 1048575 (W-WF) 3103 q (wcj q-H) 6270 tau h 2 =
   cofactorPart q H h W WF tau:=by
 rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
 rw[ufa]
 norm_num[cofactorPart,wcj,Nat.cast_sub hWF,Nat.cast_sub hH]
private theorem uzH {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q}
  (cap: ∀ i,f.k i<=3):
  count f.k 0+count f.k 1+count f.k 3+(regular f).card+exceptionalCount f=2097152:=by
 have regs:(regular f).card<= count f.k 2:=by
  unfold regular count
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hu,hok⟩:=Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hu,hok.1⟩
 have part:=ucg.sum_by_k (Finset.univ:Finset I) f.k cap (fun _=>1)
 simp only[Finset.sum_const,smul_eq_mul,Finset.card_univ,BinaryLargeGap.index_card,mul_one] at part
 change 2097152=count f.k 0+count f.k 1+count f.k 2+count f.k 3 at part
 unfold exceptionalCount
 omega
private theorem uzd (W WF:ℤ) (q H h:ℕ)
  (t n₀ n₁ n₃ nReg E f r₄ tau:ℤ) (part:n₀+n₁+n₃+nReg+E=2097152)
  (ww:W=affineWeight n₀ n₁ n₃ E f) (tw:WF=t+5242874):
  sourcePart q h W tau-cofactorPart q H h W WF tau-2*wcu q H n₀ n₁ n₃ nReg f r₄ =
   rawMargin q H h t n₀ n₁ n₃ E f r₄ tau:=by
 unfold rawMargin
 have rr:nReg=2097152-n₀-n₁-n₃-E:=by omega
 rw[ww,tw,rr]
private theorem umo:
  rankKerD 1957 3103=7196131668/\localMoment 1957 3103=18814395452457:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem umn:
  rankKerD 1958 3103=7204125203/\localMoment 1958 3103=18839468246500:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem wcG:
  rankKerD 1959 3103=7212123800/\localMoment 1959 3103=18864563761330:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem wcr:
  rankKerD 1959 3104=7214043620/\localMoment 1959 3104=18873028887650:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem usM:
  rankKerD 3102 3103=19913567663/\localMoment 3102 3103=65632317995002:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem wcP:
  rankKerD 3104 3104=19947281760/\localMoment 3104 3104=65776784052600:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem usO:
  rankKerD 2543 3104=12784596824/\localMoment 2543 3104=37834792663772:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem usN:
  rankKerD 2540 3103=12748002190/\localMoment 2540 3103=37697777104295:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem umq:
  rankKerD 2042 3104=7895838156/\localMoment 2042 3104=21037208529561:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem usL:
  rankKerD 2040 3103=7876912940/\localMoment 2040 3103=20973871907170:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem umr:
  rankKerD 2041 3103=7885330024/\localMoment 2041 3103=21000871920626:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
attribute [local irreducible] rankKerD localMoment in
private theorem uzh (q H:ℕ) (hq:q=1\/q=2) (height:H<=42*q):
  let T:=wcj q
  wca q T H 2042 2-wca q T H 1959 2 +
   (264521*((T:ℤ)+1)+2546586329*H) <=
  wca q T H 2042 1-wca q T H 1959 1 +
   (793563*((T:ℤ)+1)+2568467619*H):=by
 rcases hq with rfl | rfl <;>
  norm_num[wcj,wca,umq.1,umq.2,usL.1,usL.2,
   umo.1,umo.2,umn.1,umn.2,wcr.1,wcr.2,
   umr.1,umr.2]<;>omega
theorem uzX {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2) (f:Model u₀ u₁ q)
  (wfLo:5242874<= f.WF) (height:mixed q f.F<=42*q)
  (cap: ∀ i,f.k i<=3)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (pass:wc4 f d.natDegree marks):wcy f d marks:=by
 let H:=mixed q f.F
 let h:=seedDegree d
 let T:=wcj q
 let tau:=d.natDegree
 let t:ℤ:=(f.WF:ℤ)-5242874
 let n₀:=count f.k 0
 let n₁:=count f.k 1
 let n₃:=count f.k 3
 let nR:=(regular f).card
 let n₄:=(uh6 f).card
 let nF:=(uhD f).card
 let nE:=exceptionalCount f
 let wt:=W f marks
 have part:n₀+n₁+n₃+nR+nE=2097152:=uzH cap
 have intPart:(n₀:ℤ)+n₁+n₃+nR+nE=2097152:=by exact_mod_cast part
 have weight:(wt:ℤ)=affineWeight n₀ n₁ n₃ nE nF:=
  uf1 nR n₀ n₁ n₃ nE nF part
 obtain ⟨sr,cr,hW⟩:=uzg q wt f.WF tau n₀ n₁ n₃ nE nF n₄ weight pass
 have seed:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have Hhi:H<=42*q:=height
 obtain ⟨sT,cT,hT⟩:=wen q H h hq Hhi seed
 have src:=(ufl 1048575 wt 3104 q T 6274 tau h (by decide) (by simpa only [Nat.mul_comm tau] using sr) sT).1
 have cof:=(ufl 1048575 (wt-f.WF) 3103 q (T-H) 6270 tau h (by decide) (by simpa only [Nat.mul_comm tau] using cr) cT).2
 rw[upv] at src
 rw[upn _ _ _ _ _ _ hW hT] at cof
 have p:=uzG (marks:=marks) hq f H Hhi cap
 have ex:=tail_debt (ukc f).card (uiB f).card (uh6 f).card T H hT
 have rr:(Fintype.card (ubo.TightTests 3104 3104 1145 6274 q (T+3104*H)):ℤ)
   = 4940675*((T:ℤ)+3104*H+1)-81433992695*q:=by
  have rcpt:=ubo.uvV 3104 3104 1145 6274 q (T+3104*H) (by decide) (by decide) (by
   dsimp [T,wcj]
   rcases hq with rfl|rfl<;>omega)
  rw[show ubo.usd 3104 3104 1145 6274=488603956170 by decide] at rcpt
  zify at rcpt
  omega
 have zt:0<= t:=by dsimp[t];omega
 have positive:=uzJ q H h hq (by omega) Hhi seed t n₀ n₁ n₃ nE nF n₄ tau pass
 rw[<- uzd (wt:ℤ) f.WF q H h t n₀ n₁ n₃ nR nE nF n₄ tau intPart weight (by dsimp[t];ring)] at positive
 apply (uzW f d).mpr
 unfold uo2
 simp only[wcg,wcK,show wY=1048575 from rfl,
  show 3104-1=3103 by decide,show 6274-4=6270 by decide,
  show 6274+3104=9378 by decide,Nat.cast_add,Nat.cast_mul]
 unfold wcu at positive
 unfold groupedPrimary at p
 dsimp only[T,H,h,tau,n₀,n₁,n₃,nR,nF,n₄,nE,wt,wcj] at src cof p ex rr positive ⊢
 have deepBound:=mul_le_mul_of_nonneg_left (uzh q H hq Hhi)
  (Int.natCast_nonneg (uiB f).card)
 dsimp only[H,wcj] at deepBound
 rw[zJu,Nat.cast_add] at positive
 rw[rr]
 rw[zLU,Nat.cast_add] at p positive
 have hn:=mul_nonneg (Int.natCast_nonneg (uh6 f).card) (Int.natCast_nonneg (mixed q f.F))
 linarith only[src,cof,p,ex,positive,deepBound,hn]
attribute [local irreducible] rankKerD localMoment in
theorem whg (q:ℕ) (hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hNo:1000000*t+2284487*n₀+1142110*n₁<=1125920*n₃+108072*tau+284084999999)
  (hSites:2*E<=t+tau)
  (hGeo:16*n₃+E+2097176<=8*t+12*n₀+7*n₁)
  (hn0:0<=n₀)
  (hn1:0<=n₁)
  (hf:0<=f)
  (hr:0<=r₄)
  (hElo:0+45000<=E)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄<=3936928*n₃+283376*E+1003588*tau+0xf44a40967f)
  (hInvoice:3936928*n₃+279000*E+1003588*tau+0xf43dc09680<=4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hTrade:3936928*n₃+271000*E+979588*tau+0xf537c09680<=4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hFourthCount:r₄<=n₁):
  wct q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold wct
 refine ⟨?_,?_,?_⟩
 ·unfold affineWeight
  linarith only[hNo,hGeo,hn0,hn1,hElo,hNoDirect,hInvoice,hFourthCount]
 ·unfold affineWeight
  linarith only[hNo,hGeo,hn0,hn1,hElo,hNoDirect,hInvoice,hFourthCount]
 rcases hq with rfl|rfl<;>refine ⟨?_,?_,?_⟩ <;>
  norm_num[rawMargin,affineWeight,sourcePart,cofactorPart,wcu,wca,
   umo.1,umo.2,umn.1,umn.2,wcG.1,wcG.2,wcr.1,wcr.2,
   usM.1,usM.2,wcP.1,wcP.2,usO.1,usO.2,usN.1,usN.2,
   umq.1,umq.2,usL.1,usL.2,umr.1,umr.2]
 ·linarith only[hNo,hSites,hn0,hn1,hf,hr,hNoDirect,hTrade]
 ·linarith only[hNo,hSites,hn0,hn1,hf,hr,hNoDirect,hTrade]
 ·linarith only[hNo,hSites,hn0,hn1,hf,hr,hNoDirect,hTrade]
 ·linarith only[hNo,hSites,hn0,hn1,hf,hr,hNoDirect,hTrade]
 ·linarith only[hNo,hSites,hn0,hn1,hf,hr,hNoDirect,hTrade]
 ·linarith only[hNo,hSites,hn0,hn1,hf,hr,hNoDirect,hTrade]
attribute [local irreducible] rankKerD localMoment in
theorem zfa (q:ℕ) (hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hr_le:r₄<=f)
  (hNo:1000000*t+2284487*n₀+1142110*n₁<=1125920*n₃+108072*tau+284084999999)
  (hGeo:16*n₃+E+2097176<=8*t+12*n₀+7*n₁)
  (hG:t+4*n₀+2*n₁<=2*n₃+286160)
  (hn0:0<=n₀)
  (hn1:0<=n₁)
  (hn3:0<=n₃)
  (hf:0<=f)
  (hElo:0+45000<=E)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄<=3936928*n₃+283376*E+1003588*tau+0xf44a40967f)
  (hInvoice:3936928*n₃+283376*E+1003588*tau+0xf43dc09680<=4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hFourthCount:r₄<=n₁):
  wct q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold wct
 refine ⟨?_,?_,?_⟩
 ·unfold affineWeight
  linarith only[hNo,hGeo,hn0,hn1,hElo,hNoDirect,hInvoice,hFourthCount]
 ·unfold affineWeight
  linarith only[hNo,hGeo,hn0,hn1,hElo,hNoDirect,hInvoice,hFourthCount]
 rcases hq with rfl|rfl<;>refine ⟨?_,?_,?_⟩ <;>
  norm_num[rawMargin,affineWeight,sourcePart,cofactorPart,wcu,wca,
   umo.1,umo.2,umn.1,umn.2,wcG.1,wcG.2,wcr.1,wcr.2,
   usM.1,usM.2,wcP.1,wcP.2,usO.1,usO.2,usN.1,usN.2,
   umq.1,umq.2,usL.1,usL.2,umr.1,umr.2]
 ·linarith only[hr_le,hGeo,hG,hn0,hn3,hf,hElo,hInvoice]
 ·linarith only[hr_le,hGeo,hG,hn0,hn3,hf,hElo,hInvoice]
 ·linarith only[hr_le,hGeo,hG,hn0,hn3,hf,hElo,hInvoice]
 ·linarith only[hr_le,hGeo,hG,hn0,hn3,hf,hElo,hInvoice]
 ·linarith only[hr_le,hGeo,hG,hn0,hn3,hf,hElo,hInvoice]
 ·linarith only[hr_le,hGeo,hG,hn0,hn3,hf,hElo,hInvoice]
attribute [local irreducible] rankKerD localMoment in
theorem zfv (q:ℕ) (hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hr_le:r₄<=f)
  (hNo:1000000*t+2284487*n₀+1142110*n₁<=1125920*n₃+108072*tau+284084999999)
  (hGeo:16*n₃+E+2097176<=8*t+12*n₀+7*n₁)
  (hn0:0<=n₀)
  (hn1:0<=n₁)
  (hn3:0<=n₃)
  (hElo:0+45000<=E)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄<=3936928*n₃+283376*E+1003588*tau+0xf44a40967f)
  (hInvoice:3936928*n₃+274000*E+1003588*tau+0xf43dc09680<=4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hTrade:3936928*n₃+344000*E+913588*tau+0xf43dc09680<=4000250*t+6291493*n₀+2984740*n₁+76791*f+244671*r₄)
  (hFourthCount:r₄<=n₁):
  wct q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold wct
 refine ⟨?_,?_,?_⟩
 ·unfold affineWeight
  linarith only[hNo,hGeo,hn0,hn1,hElo,hNoDirect,hInvoice,hFourthCount]
 ·unfold affineWeight
  linarith only[hNo,hGeo,hn0,hn1,hElo,hNoDirect,hInvoice,hFourthCount]
 rcases hq with rfl|rfl<;>refine ⟨?_,?_,?_⟩ <;>
  norm_num[rawMargin,affineWeight,sourcePart,cofactorPart,wcu,wca,
   umo.1,umo.2,umn.1,umn.2,wcG.1,wcG.2,wcr.1,wcr.2,
   usM.1,usM.2,wcP.1,wcP.2,usO.1,usO.2,usN.1,usN.2,
   umq.1,umq.2,usL.1,usL.2,umr.1,umr.2]
 ·linarith only[hr_le,hn0,hn1,hn3,hElo,hInvoice,hTrade,hFourthCount]
 ·linarith only[hr_le,hn0,hn1,hn3,hElo,hInvoice,hTrade,hFourthCount]
 ·linarith only[hr_le,hn0,hn1,hn3,hElo,hInvoice,hTrade,hFourthCount]
 ·linarith only[hr_le,hn0,hn1,hn3,hElo,hInvoice,hTrade,hFourthCount]
 ·linarith only[hr_le,hn0,hn1,hn3,hElo,hInvoice,hTrade,hFourthCount]
 ·linarith only[hr_le,hn0,hn1,hn3,hElo,hInvoice,hTrade,hFourthCount]
attribute [local irreducible] rankKerD localMoment in
theorem wyG (q:ℕ) (hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hNo:1000000*t+2284487*n₀+1142110*n₁<=1125920*n₃+108072*tau+284084999999)
  (hGeo:16*n₃+E+2097176<=8*t+12*n₀+7*n₁)
  (hn0:0<=n₀)
  (hn1:0<=n₁)
  (hn3:0<=n₃)
  (hf:0<=f)
  (hElo:0+45000<=E)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄<=3936928*n₃+283376*E+1003588*tau+0xf44a40967f)
  (hInvoice:3936928*n₃+283376*E+1003588*tau+0xf41e809680<=4000125*t+6226368*n₀+3014615*n₁+56791*f+224671*r₄)
  (hTrade:3936928*n₃+348376*E+933588*tau+0xf41e809680<=4000125*t+6226368*n₀+2964615*n₁+76791*f+244671*r₄)
  (hFourthCount:r₄<=n₁):
  wct q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold wct
 refine ⟨?_,?_,?_⟩
 ·unfold affineWeight
  linarith only[hNo,hGeo,hn0,hn1,hElo,hNoDirect,hInvoice,hFourthCount]
 ·unfold affineWeight
  linarith only[hNo,hGeo,hn0,hn1,hElo,hNoDirect,hInvoice,hFourthCount]
 rcases hq with rfl|rfl<;>refine ⟨?_,?_,?_⟩ <;>
  norm_num[rawMargin,affineWeight,sourcePart,cofactorPart,wcu,wca,
   umo.1,umo.2,umn.1,umn.2,wcG.1,wcG.2,wcr.1,wcr.2,
   usM.1,usM.2,wcP.1,wcP.2,usO.1,usO.2,usN.1,usN.2,
   umq.1,umq.2,usL.1,usL.2,umr.1,umr.2]
 ·linarith only[hn0,hn1,hn3,hf,hElo,hInvoice,hTrade,hFourthCount]
 ·linarith only[hn0,hn1,hn3,hf,hElo,hInvoice,hTrade,hFourthCount]
 ·linarith only[hn0,hn1,hn3,hf,hElo,hInvoice,hTrade,hFourthCount]
 ·linarith only[hn0,hn1,hn3,hf,hElo,hInvoice,hTrade,hFourthCount]
 ·linarith only[hn0,hn1,hn3,hf,hElo,hInvoice,hTrade,hFourthCount]
 ·linarith only[hn0,hn1,hn3,hf,hElo,hInvoice,hTrade,hFourthCount]
private theorem uzL {u₀ u₁:I->K} {q:ℕ} (_f:Model u₀ u₁ q):
  2097152*(42*q)+wcB q <=
   0x526f1e874dd20000*q-500000000*q-escapeReserve q-wcl q:=by
 unfold escapeReserve wcl
 simp only[wcB]
 omega
private theorem uxt {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):
  (regular f).card<=2097152:=
 (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
theorem uzB {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874<= f.WF) (wfHi:f.WF<=5667430)
  (height:mixed q f.F<=42*q)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i<=3) (ev:exceptionalCount f+3*(three f).card<=282504)
  (smallOnes:count f.k 1<=262535)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (credit: ∀ z∈S,(wcg:ℤ)*G_val f.WF f.k (Az z)+
    2*(wcb:ℤ)*(((uhD f).card:ℤ)-(Az z ∩ uhD f).card)<=wcU+1)
  (surplus:wcy f den marks):
  FamilyPayment u₀ u₁ q S P Az
   (0x526f1e874dd20000*q-500000000*q-escapeReserve q-wcl q):=by
 have many: ∀ z∈S,A6430<=(Az z).card:=by
  intro z hz
  obtain ⟨d⟩:=native z hz
  exact (by decide:A6430<= ubx.A).trans (d.fitSet ▸ d.D.hAz_card)
 let H:=mixed q f.F
 have hT:H<= wcj q:=height.trans (Nat.mul_le_mul_right q (by decide))
 have wf:wY-1<= f.WF:=(by decide:wY-1<=5242874).trans wfLo
 obtain ⟨Q',E',qn',qd',loss',zcap',weight',order',root'⟩:=uy5 f den red
  wcg wcK (wcj q) H (by decide) hT (by decide) le_rfl wf surplus
 have comb:(uhD f).card<=45000:=by
  rw[u2x]
  exact min_le_left _ _
 have qw':ubm Q' wY<= wcC:=ufw wfHi comb (by omega) weight'
 have zc' (j a:ℕ):((Q'.coeff j).coeff a).natDegree<= wcS q:=
  (zcap' j a).trans (uyx q H height)
 have van' (z:K) (hz:z∈S) (he:z ∉ E'):BCHKSSubstitutionVanish.triEval Q' z (P z)=0:=by
  obtain ⟨d⟩:=native z hz
  have pd:(P z).natDegree<= wY:=d.message ▸ d.D.hPdeg
  have onF:evalContact (ubu f.F z) (P z)=0:=by
   rw[<- d.message,<- d.contact]
   unfold ubY.ubN.F
   exact d.D.hFvan
  have fit (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z:=by
   rw[ubx.udz,<- d.fitSet,d.fullFits,d.message,d.received]
  exact root' z he (P z) (Az z) pd onF fit (fit_load (marks:=marks) d (many z hz))
 have deficit' (z:K) (hz:z∈S):
   (ubm Q' wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q' (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(base:ℤ)*((Az z).card-(ubx.A:ℤ))<= wcU:=by
  obtain ⟨d⟩:=native z hz
  have ch:G_val f.WF f.k (Az z)=(f.WF:ℤ)-1048574 - ∑ i∈Az z,(2*(f.k i:ℤ)-1):=
   uld.uz9 d cap
  have forced:three f ⊆ Az z:=upI d
  have hdef:=ufv _ f.WF _ _ _ _ _ _ _ _ weight' wf (credit z hz) ch
   (wem (marks:=marks) forced cap
    (fun i=>lineOrd Q' (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) order')
  have hA:(A6430:ℤ)<=(ubx.A:ℤ):=by decide
  have hbase:(0:ℤ)<=2*(base:ℤ):=by decide
  nlinarith only[hdef,hA,hbase]
 have ticket:SliceTicket u₀ u₁ q (S \ E') P Az (wcB q):=
  SliceTicket.lineOrder Q' base wdh (wcS q) wcC wcU (usQ q)
   (uzE q hq) qn' qd' zc' qw'
   (fun z hz=>van' z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=>deficit' z (Finset.mem_sdiff.mp hz).1)
 refine ⟨E',1,fun _=>S \ E',fun _=>wcB q,fun _=>Finset.sdiff_subset,?_,fun _=>ticket,?_⟩
 ·intro z hz
  by_cases zz:z∈E'
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw[Fin.sum_univ_one]
  exact (Nat.add_le_add_right (loss'.trans (Nat.mul_le_mul (uxt f) height)) _).trans (uzL f)
end ProximityPrize.SubmissionBinaryLower.ufn.uADfEarlydirectrefund376
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
def wgR:Rate:=⟨6291243,3014490,3936928,979588,56791,271000,224671⟩
private theorem qLr {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:wdd j a ρ τ y t φ) (lev:j=1):
 0  <=  316136*((8*a+20*ρ-8*τ))+1470912*(H)+314511*(y)-1480734*(τ)+13000*((wci 2 τ))+1562000*(φ)+56791*(i)+224671*(m)-979588*((a%2))+6291243:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol⟩:=s.z rfl
 have floor0:=info.floor.second lev
 have f0:0 <= (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ/\0 <= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f1:0 <= (a+y+ρ-2*τ)-a-y-ρ+2*τ/\0 <= -((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
 have f2:0 <= (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)/\0 <= -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)):=by omega
 have f4:0 <= (a%2)/\0 <= 1-(a%2):=by omega
 have f5:0 <= a-(a%2):=by clear*-ha;omega
 have f6:0 <= 2*t-a-H-y/\0 <= -(2*t-a-H-y):=by clear*-tt0;omega
 have f7:0 <= a:=by clear*-ha;omega
 have f8:0 <= τ:=by clear*-ht;omega
 have f9:0 <= i:=by clear*-hn;omega
 have f10:0 <= m:=by clear*-mn;omega
 have f11:0 <= τ-2*(τ/2)/\0 <= -(τ-2*(τ/2)):=by clear*-dv;omega
 have f13:0 <= H+1:=by clear*-mh;omega
 have f14:0 <= (8*a+20*ρ-8*τ)+12:=by clear*-d;omega
 have f15:0 <= (wci 2 τ):=by unfold wci ucQ;split_ifs<;>omega
 have f16:0 <= (wci 2 τ)-τ+2:=by unfold wci ucQ;split_ifs<;>omega
 have f19:0 <= y/\0 <= 1-y:=by clear*-hy;split_ifs at hy<;>omega
 have f20:0 <= -τ/\0 <= -y\/0 <= τ-1/\0 <= y-1:=by clear*-hy;split_ifs at hy<;>omega
 have f22:0 <= τ-1\/0 <= (8*a+20*ρ-8*τ)-a+13:=by clear*-pol;omega
 have f23:0 <= -τ\/0 <= (8*a+20*ρ-8*τ)-a\/0 <= (8*a+20*ρ-8*τ)-4*a+4*H+(16):=by clear*-pol;omega
 have f26:0 <= (t)-2*(t/2)/\0 <= 1-(t)+2*(t/2):=by omega
 have f27:0 <= φ+t-2*(t/2):=by clear*-floor0;omega
 have f28:0 <= φ+1:=by clear*-floor0;omega
 have f33:0 <= (3*a+1)-(3*a+1)/\0 <= -((3*a+1)-(3*a+1)):=by omega
 have f34:0 <= (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)/\0 <= -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)):=by omega
 have f35:0 <= (t+4*τ-y)-(t+4*τ-y)/\0 <= -((t+4*τ-y)-(t+4*τ-y)):=by omega
 have f36:0 <= (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))/\0 <= -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))):=by omega
 have f39:0 <= -τ\/0 <= -t-1\/0 <= 1-a-ρ-6*τ\/0 <= -(4*a+3*y+4*ρ+1)-1\/0 <= -(t+4*τ-y)-1\/0 <= -(t+4*τ-y+(a+y+ρ-2*τ))-1\/0 <= (a+y+ρ-2*τ)\/0 <= 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1)\/0 <= 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1)\/0 <= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y)\/0 <= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ))\/0 <= φ+(a+y+ρ-2*τ):=by
  clear*-info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).second lev
   simp only[zz,wd1,wfi,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98:0 <= (wci 2 τ):=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 have f110:0 <= τ-2*(τ/2)/\0 <= 2*(τ/2)-τ:=by clear*-dv;omega
 have f111:0 <= 2*t-a-H-y/\0 <= a+H+y-2*t:=by have xx:=s.intt;clear*-xx;omega
 have f112:0 <= τ:=by exact s.ht
 have f113:0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0 <= 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear*-xx;omega
 have f116:0 <= -τ\/0 <= (8*a+20*ρ-8*τ)+4*H-4*a+16\/0 <= (8*a+20*ρ-8*τ)-a-16*τ-3*H+13\/0 <= (8*a+20*ρ-8*τ)-3*a-32*τ+20:=by
  have hp0 (h:0<τ):=s.uv5 (by decide) h
  norm_num [ubQ.uhx,ubQ.ufX] at hp0
  clear*-hp0;omega
 have f104:0 <= 3-τ\/0 <= τ-5\/0 <= (wci 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 have f108:0 <= 7-τ\/0 <= τ-9\/0 <= (wci 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 by_contra! bad64
 have bad:0 <= -1-(316136*((8*a+20*ρ-8*τ))+1470912*(H)+314511*(y)-1480734*(τ)+13000*((wci 2 τ))+1562000*(φ)+56791*(i)+224671*(m)-979588*((a%2))+6291243):=by clear*-bad64;omega
 exact _go 120 (_B 6 (_B 3 (_B 1 (_L (a%2)) (_B 2 (_L (a)) (_L (t)))) (_B 4 (_L (H)) (_B 5 (_L (y)) (_L (τ))))) (_B 9 (_B 7 (_L (i)) (_B 8 (_L (m)) (_L (τ/2)))) (_B 11 (_B 10 (_L (ρ)) (_L (t/2))) (_B 12 (_L (φ)) (_L (((wci 2 τ)))))))) (_B 16 (_B 8 (_B 4 (_B 2 (_B 1 (_L (_p _v0)) (_L (_p (_s (_n 1) _v0)))) (_B 3 (_L (_p (_s _v1 _v0))) (_L (_p (_s (_s (_s (_m 2 _v2) _v1) _v3) _v4))))) (_B 6 (_B 5 (_L (_p (_g (_s (_s (_s (_m 2 _v2) _v1) _v3) _v4)))) (_L (_p _v1))) (_B 7 (_L (_p _v5)) (_L (_p _v6))))) (_B 12 (_B 10 (_B 9 (_L (_p _v7)) (_L (_p (_s _v5 (_m 2 _v8))))) (_B 11 (_L (_p (_g (_s _v5 (_m 2 _v8))))) (_L (_p (_a _v3 (_n 1)))))) (_B 14 (_B 13 (_L (_p (_a (_s (_a (_m 8 _v1) (_m 20 _v9)) (_m 8 _v5)) (_n 12)))) (_L (_p _v4))) (_B 15 (_L (_p (_s (_n 1) _v4))) (_L (_al (_bo (_p (_g _v5)) (_p (_g _v4))) (_bo (_p (_s _v5 (_n 1))) (_p (_s _v4 (_n 1)))))))))) (_B 24 (_B 20 (_B 18 (_B 17 (_L (_al (_p (_s _v5 (_n 1))) (_p (_a (_s (_s (_a (_m 8 _v1) (_m 20 _v9)) (_m 8 _v5)) _v1) (_n 13))))) (_L (_al (_p (_g _v5)) (_al (_p (_s (_s (_a (_m 8 _v1) (_m 20 _v9)) (_m 8 _v5)) _v1)) (_p (_a (_a (_s (_s (_a (_m 8 _v1) (_m 20 _v9)) (_m 8 _v5)) (_m 4 _v1)) (_m 4 _v3)) (_n 16))))))) (_B 19 (_L (_p (_s _v2 (_m 2 _v10)))) (_L (_p (_a (_s (_n 1) _v2) (_m 2 _v10)))))) (_B 22 (_B 21 (_L (_p (_s (_a _v11 _v2) (_m 2 _v10)))) (_L (_p (_a _v11 (_n 1))))) (_B 23 (_L (_al (_p (_g _v5)) (_al (_p (_s (_g _v2) (_n 1))) (_al (_p (_s (_s (_s (_n 1) _v1) _v9) (_m 6 _v5))) (_al (_p (_s (_g (_a (_a (_a (_m 4 _v1) (_m 3 _v4)) (_m 4 _v9)) (_n 1))) (_n 1))) (_al (_p (_s (_g (_s (_a _v2 (_m 4 _v5)) _v4)) (_n 1))) (_al (_p (_s (_g (_a (_s (_a _v2 (_m 4 _v5)) _v4) (_s (_a (_a _v1 _v4) _v9) (_m 2 _v5)))) (_n 1))) (_al (_p (_s (_a (_a _v1 _v4) _v9) (_m 2 _v5))) (_al (_p (_s (_a (_a (_a (_m 2 _v11) (_m 2 (_s (_a (_a _v1 _v4) _v9) (_m 2 _v5)))) (_m 2 _v2)) (_n 3)) (_a (_m 3 _v1) (_n 1)))) (_al (_p (_s (_a (_a (_a (_m 2 _v11) (_m 2 (_s (_a (_a _v1 _v4) _v9) (_m 2 _v5)))) (_m 2 _v2)) (_n 3)) (_a (_a (_a (_m 4 _v1) (_m 3 _v4)) (_m 4 _v9)) (_n 1)))) (_al (_p (_s (_a (_a (_a _v11 (_s (_a (_a _v1 _v4) _v9) (_m 2 _v5))) _v2) (_n 1)) (_s (_a _v2 (_m 4 _v5)) _v4))) (_al (_p (_s (_a (_a (_a _v11 (_s (_a (_a _v1 _v4) _v9) (_m 2 _v5))) _v2) (_n 1)) (_a (_s (_a _v2 (_m 4 _v5)) _v4) (_s (_a (_a _v1 _v4) _v9) (_m 2 _v5))))) (_p (_a _v11 (_s (_a (_a _v1 _v4) _v9) (_m 2 _v5)))))))))))))))) (_L (_p _v12))))) (_B 28 (_B 26 (_B 25 (_L (_al (_p (_g _v5)) (_al (_p (_a (_s (_a (_s (_a (_m 8 _v1) (_m 20 _v9)) (_m 8 _v5)) (_m 4 _v3)) (_m 4 _v1)) (_n 16))) (_al (_p (_a (_s (_s (_s (_s (_a (_m 8 _v1) (_m 20 _v9)) (_m 8 _v5)) _v1) (_m 16 _v5)) (_m 3 _v3)) (_n 13))) (_p (_a (_s (_s (_s (_a (_m 8 _v1) (_m 20 _v9)) (_m 8 _v5)) (_m 3 _v1)) (_m 32 _v5)) (_n 20))))))) (_L (_al (_p (_s (_n 3) _v5)) (_al (_p (_s _v5 (_n 5))) (_p (_s _v12 _v5)))))) (_B 27 (_L (_p (_s (_g (_n 1)) (_a (_s (_a (_a (_a (_a (_s (_a (_a (_m 316136 (_s (_a (_m 8 _v1) (_m 20 _v9)) (_m 8 _v5))) (_m 1470912 _v3)) (_m 314511 _v4)) (_m 1480734 _v5)) (_m 13000 _v12)) (_m 1562000 _v11)) (_m 56791 _v6)) (_m 224671 _v7)) (_m 979588 _v0)) (_n 6291243))))) (_L _0))) (_B 30 (_B 29 (_L _0) (_L _0)) (_B 31 (_L _0) (_L _0)))))) (_E _v10 (-1) (_V 6 0x41b010501030213010d010b) (_J 15 (_J 16 (_Z 15 16) (_E _v9 (-2) (_E _v2 1 (_V 7 0x101e141d08060803080d010c080b) (_E _v10 0 (_V 3 0x21f011e0113) (_V 13 0x134ba00e7f775c28704d2e80e103bca103810e2fc00e5426974039404d2e80e40196429c16981e0e3c467b6038b036d9f0e20cb20297011a))) (_V 13 0x86527c0e757d590039b01bbae0e1c5f56403841de5080e08beac803940e3c720e718bab5038f02ee7d0e305437c038b06db3e0e219640297021a))) (_J 22 (_Z 15 22) (_J 22 (_V 5 0x10501030216011c010b) (_J 22 (_V 4 0xc051416800f010c) (_J 22 (_V 5 0xc0505160f1c080f010c) (_J 22 (_V 6 0x10501030216080f010e010b) (_J 22 (_V 7 0x16050a0314160a1c300f010c0a0b) (_J 22 (_E _v8 0 (_V 3 0x21d010f010a) (_J 17 (_Z 15 17) (_J 17 (_J 24 (_Z 24 15) (_J 24 (_V 11 0x2998500e1c0b35e30048102a5d384125811e02c004957ff9100e4406fde2d048e031e9af4122d16b90c398a48dd00e20261600397301a) (_J 24 (_V 11 0x5a1f580e1c184a16804810303d100125826bb0a00495018968bd12440442dba048e09ef40c9122d16b90c398016488981220528500397681a) (_V 11 0x2998500e1c0b35e300481018f1a78125811e02c00495c5a7530e46a2fea038e04355400122c37be9c398a48dd00e20261600397301a)))) (_V 12 0x7ff91039dddd70a1c3bca10381181e880e585f5640395039e2e0e444d47e438e07f9080e2c3ffc88389036d9f0e20cb20297011a)))) (_J 22 (_J 17 (_Z 15 17) (_J 17 (_V 12 0x3775c2870beac80e1034a9d038201c8100e042fab2039603a1d40e443e298838f1ef3c90e382a1be038b036d9f0e20cb20297011a) (_V 12 0x3775c2870beac80e103bca103820beac80e580569e43910f8a620e3c7bcf2438e02475b0e3014745038b036d9f0e20cb20297011a))) (_J 22 (_V 12 0x3775c2870beac80e100988a03820c905c0e042fab2039604cc8f0e708a6e8838f0603fc0e302a1be038b036d9f0e20cb20297011a) (_J 22 (_J 17 (_Z 15 17) (_J 17 (_V 11 0xb43eb0e1f0942d0381607a200e5b5578c039539e2e00e47da2fe838f8290fd0e38048f1b0048b2c91130e200a50a03970d1a) (_V 11 0xddd70a1c3bca1038117d5900e580e4cf03916ee0a20e3cab7a4438e0e980a3020934038b036d9f0e20cb20297011a))) (_J 22 (_V 10 0x3775c2870ef2840e045f564039648be220e3c4c240438e04d2e80e3059c70038b036d9f0e20cb20297011a) (_J 17 (_Z 15 17) (_J 17 (_J 25 (_V 11 0xb43eb0e1f0942d0381607a200e5b5578c039539e2e00e44885b7438e0123c6c0122e2d72183992c91130e200a50a03970d1a) (_J 25 (_J 24 (_Z 24 15) (_J 24 (_V 11 0x299850e1cb35e303814780b00e58e980291391b030e3862a34038b0aab1c0e60ba7c983990a48dd0e226160297031a) (_J 24 (_V 11 0xb43eb0e1f0942d0381607a200e5b5578c03952216dd0e380745bd8048b39e2e00e600c4b45e84992c91130e200a50a03970d1a) (_V 11 0x455330e1d2af250381607a200e585ac6c0395487b550e39c0e30038b134ba00e600a4b61a849911241b0e23f7a0297051a)))) (_J 24 (_Z 24 15) (_J 24 (_V 11 0x2998500e1c0b35e30048102a5d38412580748ddf04957ff9100e4406fde2d048e031e9af4122d16b90c398a48dd00e20261600397301a) (_J 24 (_V 11 0x5a1f580e1c184a16804810303d10012581aabc600495018968bd12440442dba048e09ef40c9122d16b90c398016488981220528500397681a) (_V 11 0x2998500e1c0b35e300481018f1a7812580ba3c220495c5a7530e46a2fea038e04355400122c37be9c398a48dd00e20261600397301a)))))) (_V 11 0xddd70a1ce9802820eb8240e045f564039603a1d40e443e298838f1309010e381fa9c038b036d9f0e20cb20297011a)))))))))))))))) 27 ⟨⟨⟨⟨⟨f4.1,f4.2⟩,⟨f5,f6.1⟩⟩,⟨⟨f6.2,f7⟩,⟨f8,f9⟩⟩⟩,⟨⟨⟨f10,f11.1⟩,⟨f11.2,f13⟩⟩,⟨⟨f14,f19.1⟩,⟨f19.2,f20⟩⟩⟩⟩,⟨⟨⟨⟨f22,f23⟩,⟨f26.1,f26.2⟩⟩,⟨⟨f27,f28⟩,⟨f39,f98⟩⟩⟩,⟨⟨⟨f116,f104⟩,⟨bad,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem qPj {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:wdd j a ρ τ y t φ) (lev:j=1):
 0  <=  316136*((8*a+20*ρ-8*τ))+1470912*(H)+314511*(y)-1480734*(τ)+13000*((wci 2 τ))+1562000*(φ)+56791*(i)+224671*(m)-979588*((a%2))+3014490:=by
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
 have f0:0 <= (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ/\0 <= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f1:0 <= (a+y+ρ-2*τ)-a-y-ρ+2*τ/\0 <= -((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
 have f2:0 <= (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)/\0 <= -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)):=by omega
 have f3:0 <= (a%2)-a+2*(a/2)/\0 <= -((a%2)-a+2*(a/2)):=by omega
 have f4:0 <= (a%2)/\0 <= 1-(a%2):=by omega
 have f5:0 <= a-(a%2):=by clear*-ha;omega
 have f6:0 <= 2*t-a-H-y/\0 <= -(2*t-a-H-y):=by clear*-tt0;omega
 have f7:0 <= a:=by clear*-ha;omega
 have f8:0 <= τ:=by clear*-ht;omega
 have f9:0 <= i:=by clear*-hn;omega
 have f10:0 <= m:=by clear*-mn;omega
 have f11:0 <= τ-2*(τ/2)/\0 <= -(τ-2*(τ/2)):=by clear*-dv;omega
 have f12:0 <= (ρ)-2*(ρ/2)/\0 <= 1-(ρ)+2*(ρ/2):=by omega
 have f13:0 <= H+1:=by clear*-mh;omega
 have f14:0 <= (8*a+20*ρ-8*τ)+8:=by clear*-d;omega
 have f15:0 <= (wci 2 τ):=by unfold wci ucQ;split_ifs<;>omega
 have f16:0 <= (wci 2 τ)-τ+2:=by unfold wci ucQ;split_ifs<;>omega
 have f19:0 <= y/\0 <= 1-y:=by clear*-hy;split_ifs at hy<;>omega
 have f20:0 <= -τ/\0 <= -y\/0 <= τ-1/\0 <= y-1:=by clear*-hy;split_ifs at hy<;>omega
 have f21:0 <= -τ\/0 <= (8*a+20*ρ-8*τ)+4*H-4*a+12\/0 <= (8*a+20*ρ-8*τ)-a-16*τ-3*H+11\/0 <= (8*a+20*ρ-8*τ)-3*a-32*τ+15:=by clear*-hp;omega
 have f23:0 <= -τ\/0 <= (8*a+20*ρ-8*τ)-a\/0 <= (8*a+20*ρ-8*τ)-4*a+4*H+(12):=by clear*-pol;omega
 have f24:0 <= (8*a+20*ρ-8*τ)-a+11\/0 <= (8*a+20*ρ-8*τ)-4*a+4*H+(12):=by clear*-pol;omega
 have f26:0 <= (8*a+20*ρ-8*τ)+7\/0 <= H-a-1/\0 <= τ-1:=by clear*-d pos;omega
 have f27:0 <= (8*a+20*ρ-8*τ)-(-3)\/0 <= (-5)-(8*a+20*ρ-8*τ)\/0 <= τ-(1)\/0 <= (-1)-τ\/0 <= a-(8)\/0 <= (6)-a\/0 <= H-5:=by clear*-first;omega
 have f31:0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0 <= -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=by clear*-ze;omega
 have f32:0 <= (t)-2*(t/2)/\0 <= 1-(t)+2*(t/2):=by omega
 have f33:0 <= φ+t-2*(t/2):=by clear*-floor0;omega
 have f34:0 <= φ+1:=by clear*-floor0;omega
 have f39:0 <= (3*a+1)-(3*a+1)/\0 <= -((3*a+1)-(3*a+1)):=by omega
 have f40:0 <= (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)/\0 <= -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)):=by omega
 have f41:0 <= (t+4*τ-y)-(t+4*τ-y)/\0 <= -((t+4*τ-y)-(t+4*τ-y)):=by omega
 have f42:0 <= (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))/\0 <= -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))):=by omega
 have f45:0 <= -τ\/0 <= -t-1\/0 <= 1-a-ρ-6*τ\/0 <= -(4*a+3*y+4*ρ+1)-1\/0 <= -(t+4*τ-y)-1\/0 <= -(t+4*τ-y+(a+y+ρ-2*τ))-1\/0 <= (a+y+ρ-2*τ)\/0 <= 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1)\/0 <= 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1)\/0 <= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y)\/0 <= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ))\/0 <= φ+(a+y+ρ-2*τ):=by
  clear*-info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).second lev
   simp only[zz,wd1,wfi,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98:0 <= (wci 2 τ):=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 have f110:0 <= τ-2*(τ/2)/\0 <= 2*(τ/2)-τ:=by clear*-dv;omega
 have f111:0 <= 2*t-a-H-y/\0 <= a+H+y-2*t:=by have xx:=s.intt;clear*-xx;omega
 have f112:0 <= τ:=by exact s.ht
 have f113:0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0 <= 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear*-xx;omega
 have f104:0 <= 3-τ\/0 <= τ-5\/0 <= (wci 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 have f108:0 <= 7-τ\/0 <= τ-9\/0 <= (wci 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 by_contra! bad64
 have bad:0 <= -1-(316136*((8*a+20*ρ-8*τ))+1470912*(H)+314511*(y)-1480734*(τ)+13000*((wci 2 τ))+1562000*(φ)+56791*(i)+224671*(m)-979588*((a%2))+3014490):=by clear*-bad64;omega
 obtain hh0|hh0:=lt_or_ge t 0
 ·linarith only[f13,f19,f6,f7,hh0]
 ·obtain f20|f20:=f20
  ·obtain hh2|hh2:=lt_or_ge (t/2) 0
   ·linarith only[f32,hh0,hh2]
   ·obtain f26|f26:=f26
    ·obtain hh4|hh4:=lt_or_ge ρ 0
     ·obtain hh5|hh5:=lt_or_ge (ρ/2) 0
      ·obtain hh6|hh6:=lt_or_ge φ 0
       ·obtain hh7|hh7:=lt_or_ge a 2
        ·linarith only[f26,f8,hh4,hh7]
        ·obtain hh8|hh8:=lt_or_ge ((a+y+ρ-2*τ)/2) 1
         ·linarith only[f19,f20,f26,f31,hh7,hh8]
         ·obtain hh9|hh9:=lt_or_ge (2*a+5*ρ-2*τ) 1
          ·obtain hh10|hh10:=lt_or_ge ρ (-1)
           ·obtain f24|f24:=f24
            ·obtain hh12|hh12:=lt_or_ge t 2
             ·linarith only[f13,f19,f26,f6,f8,hh10,hh12]
             ·obtain hh13|hh13:=lt_or_ge (t/2) 1
              ·linarith only[f32,hh12,hh13]
              ·obtain hh14|hh14:=lt_or_ge (2*a+5*ρ-2*τ) (-1)
               ·linarith only[f26,hh14]
               ·obtain hh15|hh15:=lt_or_ge ((a+y+ρ-2*τ)/2) 2
                ·linarith only[f19,f20,f26,f31,hh10,hh15]
                ·obtain hh16|hh16:=lt_or_ge (ρ/2) (-1)
                 ·obtain f27|f27|f27|f27|f27|f27|f27:=f27
                  ·obtain hh18|hh18:=lt_or_ge (a/2) 4
                   ·linarith only[f12,f27,f3,f4,f8,hh16,hh18]
                   ·obtain hh19|hh19:=lt_or_ge t 4
                    ·linarith only[f13,f19,f3,f4,f6,hh18,hh19]
                    ·obtain hh20|hh20:=lt_or_ge (t/2) 2
                     ·linarith only[f32,hh19,hh20]
                     ·obtain hh21|hh21:=lt_or_ge (a/2) 5
                      ·linarith only[bad,f98,f10,f20,f27,f3,f33,f4,f6,f9,hh20,hh21,hh6]
                      ·obtain hh22|hh22:=lt_or_ge H 0
                       ·obtain hh23|hh23:=lt_or_ge (a/2) 6
                        ·obtain hh24|hh24:=lt_or_ge ρ (-4)
                         ·linarith only[f27,f3,f4,f8,hh23,hh24]
                         ·linarith only[bad,f98,f10,f20,f3,f33,f6,f9,hh20,hh21,hh22,hh24,hh6]
                        ·linarith only[f24,f3,f4,hh23,hh9]
                       ·linarith only[bad,f98,f10,f19,f20,f24,f3,f34,f4,f9,hh21,hh22]
                  ·linarith only[f27,hh14]
                  ·linarith only[f20,f27]
                  ·linarith only[f27,f8]
                  ·obtain hh18|hh18:=lt_or_ge (a/2) 4
                   ·linarith only[f27,f3,f4,hh18]
                   ·obtain hh19|hh19:=lt_or_ge (t/2) 2
                    ·linarith only[f13,f19,f27,f32,f6,hh19]
                    ·obtain hh20|hh20:=lt_or_ge ρ (-4)
                     ·linarith only[f24,f8,hh20,hh9]
                     ·linarith only[bad,f98,f10,f20,f24,f33,f4,f6,f9,hh19,hh20,hh6]
                  ·linarith only[f12,f26,f27,f8,hh16]
                  ·linarith only[bad,f98,f10,f19,f20,f26,f27,f34,f4,f9]
                 ·linarith only[bad,f98,f10,f12,f13,f20,f31,f34,f4,f8,f9,hh15,hh16]
            ·first | linarith only[bad,f98,f10,f19,f24,f26,f34,f4,f8,f9,hh10] | (unfold wci ucQ at bad64;split_ifs at bad64<;>omega)
           ·linarith only[bad,f98,f10,f13,f20,f31,f34,f4,f8,f9,hh10,hh8]
          ·linarith only[bad,f98,f10,f13,f19,f20,f34,f4,f9,hh9]
       ·obtain hh7|hh7:=lt_or_ge a 2
        ·linarith only[f26,f8,hh4,hh7]
        ·obtain hh8|hh8:=lt_or_ge t 1
         ·linarith only[f13,f19,f6,hh7,hh8]
         ·obtain hh9|hh9:=lt_or_ge (a/2) 1
          ·linarith only[f3,f4,hh7,hh9]
          ·obtain hh10|hh10:=lt_or_ge ((a+y+ρ-2*τ)/2) 1
           ·linarith only[bad,f98,f10,f19,f20,f26,f3,f31,f6,f9,hh10,hh6,hh8,hh9]
           ·obtain hh11|hh11:=lt_or_ge (a/2) 2
            ·linarith only[bad,f98,f10,f13,f20,f3,f31,f4,f8,f9,hh10,hh11,hh6]
            ·obtain hh12|hh12:=lt_or_ge t 2
             ·linarith only[f13,f19,f3,f4,f6,hh11,hh12]
             ·obtain f24|f24:=f24
              ·obtain hh14|hh14:=lt_or_ge (t/2) 1
               ·linarith only[f32,hh12,hh14]
               ·obtain hh15|hh15:=lt_or_ge a 5
                ·linarith only[bad,f98,f10,f20,f26,f3,f6,f9,hh11,hh12,hh15,hh6]
                ·obtain hh16|hh16:=lt_or_ge ((a+y+ρ-2*τ)/2) 2
                 ·linarith only[f19,f20,f26,f31,hh15,hh16]
                 ·obtain hh17|hh17:=lt_or_ge (2*a+5*ρ-2*τ) 0
                  ·obtain f27|f27|f27|f27|f27|f27|f27:=f27
                   ·linarith only[f27,hh17]
                   ·linarith only[f20,f24,f27,f31,f8,hh16]
                   ·linarith only[f20,f27]
                   ·linarith only[f27,f8]
                   ·linarith only[f24,f27,hh17]
                   ·linarith only[bad,f98,f10,f13,f20,f27,f31,f4,f8,f9,hh16,hh6]
                   ·linarith only[bad,f98,f10,f19,f20,f26,f27,f4,f9,hh6]
                  ·linarith only[bad,f98,f10,f13,f19,f20,f4,f9,hh17,hh6]
              ·linarith only[bad,f98,f10,f19,f20,f24,f26,f3,f6,f9,hh11,hh12,hh6]
      ·linarith only[f12,hh4,hh5]
     ·linarith only[bad,f98,f10,f20,f34,f4,f6,f7,f9,hh0,hh4]
    ·linarith only[f20,f26]
  ·obtain f26|f26:=f26
   ·obtain hh3|hh3:=lt_or_ge (τ/2) 1
    ·linarith only[f11,f20,hh3]
    ·obtain f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45:=f45
     ·linarith only[f20,f45]
     ·linarith only[f45,hh0]
     ·linarith only[f11,f26,f45,f7,hh3]
     ·linarith only[f11,f20,f26,f45,f7,hh3]
     ·linarith only[f11,f19,f45,hh0,hh3]
     ·linarith only[f11,f26,f45,f7,hh0,hh3]
     ·obtain hh5|hh5:=lt_or_ge t 2
      ·linarith only[bad,f98,f10,f11,f13,f19,f34,f4,f45,f6,f9,hh3,hh5]
      ·obtain hh6|hh6:=lt_or_ge (t/2) 1
       ·linarith only[f32,hh5,hh6]
       ·obtain f23|f23|f23:=f23
        ·linarith only[f20,f23]
        ·obtain hh8|hh8:=lt_or_ge a 4
         ·linarith only[bad,f98,f10,f11,f19,f33,f4,f45,f6,f9,hh3,hh5,hh6,hh8]
         ·obtain hh9|hh9:=lt_or_ge (a/2) 2
          ·linarith only[f3,f4,hh8,hh9]
          ·obtain f21|f21|f21|f21:=f21
           ·linarith only[f20,f21]
           ·obtain hh11|hh11:=lt_or_ge t 3
            ·linarith only[bad,f98,f10,f13,f19,f21,f3,f33,f45,f6,f9,hh11,hh6,hh9]
            ·obtain hh12|hh12:=lt_or_ge ((a+y+ρ-2*τ)/2) 1
             ·obtain hh13|hh13:=lt_or_ge t 4
              ·obtain hh14|hh14:=lt_or_ge ρ 0
               ·linarith only[f13,f20,f23,f31,f6,hh12,hh13,hh14]
               ·linarith only[bad,f98,f10,f13,f19,f34,f4,f45,f6,f9,hh11,hh14]
              ·linarith only[bad,f98,f10,f19,f21,f23,f34,f4,f45,f6,f9,hh13]
             ·linarith only[bad,f98,f10,f11,f13,f19,f21,f31,f34,f4,f9,hh12,hh3]
           ·first | linarith only[bad,f98,f10,f11,f13,f21,f33,f34,f4,f6,f9,hh3,hh6] | (unfold wci ucQ at bad64;split_ifs at bad64<;>omega)
           ·linarith only[bad,f98,f10,f11,f13,f19,f21,f3,f33,f4,f6,f9,hh3,hh6,hh9]
        ·obtain hh8|hh8:=lt_or_ge a 4
         ·linarith only[bad,f98,f10,f11,f19,f33,f4,f45,f6,f9,hh3,hh5,hh6,hh8]
         ·obtain hh9|hh9:=lt_or_ge (a/2) 2
          ·linarith only[f3,f4,hh8,hh9]
          ·obtain hh10|hh10:=lt_or_ge t 3
           ·linarith only[bad,f98,f10,f13,f19,f23,f3,f33,f45,f6,f9,hh10,hh6,hh9]
           ·obtain hh11|hh11:=lt_or_ge ((a+y+ρ-2*τ)/2) 1
            ·obtain hh12|hh12:=lt_or_ge τ 3
             ·linarith only[bad,f98,f10,f20,f23,f3,f31,f34,f9,hh11,hh12,hh8,hh9]
             ·obtain hh13|hh13:=lt_or_ge (τ/2) 2
              ·linarith only[f11,hh12,hh13]
              ·linarith only[bad,f98,f10,f11,f13,f19,f23,f34,f4,f45,f9,hh13]
            ·linarith only[bad,f98,f10,f11,f13,f19,f23,f31,f34,f4,f9,hh11,hh3]
     ·obtain hh5|hh5:=lt_or_ge ρ 1
      ·obtain f23|f23|f23:=f23
       ·linarith only[f20,f23]
       ·linarith only[bad,f98,f10,f11,f13,f19,f23,f4,f45,f6,f9,hh3,hh5]
       ·obtain hh7|hh7:=lt_or_ge φ 2
        ·linarith only[bad,f98,f10,f11,f19,f26,f4,f45,f6,f9,hh3,hh5,hh7]
        ·first | linarith only[bad,f98,f10,f11,f20,f23,f26,f4,f9,hh3,hh5,hh7] | (unfold wci ucQ at bad64;split_ifs at bad64<;>omega)
      ·linarith only[bad,f98,f10,f13,f19,f26,f45,f5,f6,f7,f9,hh5]
     ·linarith only[bad,f98,f10,f11,f13,f20,f26,f4,f45,f6,f9,hh0,hh3]
     ·obtain f24|f24:=f24
      ·obtain f23|f23|f23:=f23
       ·linarith only[f20,f23]
       ·linarith only[bad,f98,f10,f11,f13,f19,f23,f34,f4,f45,f9,hh3]
       ·linarith only[bad,f98,f10,f11,f13,f19,f23,f24,f4,f45,f9,hh3]
      ·linarith only[bad,f98,f10,f11,f13,f19,f24,f26,f4,f45,f9,hh3]
     ·linarith only[bad,f98,f10,f11,f13,f19,f26,f4,f45,f9,hh3]
     ·obtain f23|f23|f23:=f23
      ·linarith only[f20,f23]
      ·obtain hh6|hh6:=lt_or_ge (2*a+5*ρ-2*τ) 1
       ·linarith only[bad,f98,f10,f11,f13,f19,f23,f4,f45,f9,hh3,hh6]
       ·obtain f21|f21|f21|f21:=f21
        ·linarith only[f20,f21]
        ·obtain hh8|hh8:=lt_or_ge (a/2) 2
         ·obtain hh9|hh9:=lt_or_ge t 2
          ·linarith only[bad,f98,f10,f11,f13,f19,f4,f45,f6,f9,hh3,hh6,hh9]
          ·linarith only[bad,f98,f10,f11,f19,f23,f3,f4,f45,f6,f9,hh3,hh8,hh9]
         ·obtain hh9|hh9:=lt_or_ge ρ 0
          ·linarith only[bad,f98,f10,f11,f20,f21,f23,f34,f4,f9,hh3,hh9]
          ·linarith only[bad,f98,f10,f13,f19,f23,f3,f4,f45,f9,hh8,hh9]
        ·linarith only[bad,f98,f10,f11,f13,f19,f21,f34,f4,f45,f9,hh3]
        ·linarith only[bad,f98,f10,f11,f13,f19,f21,f34,f4,f45,f9,hh3]
      ·obtain hh6|hh6:=lt_or_ge H 0
       ·obtain hh7|hh7:=lt_or_ge a 1
        ·linarith only[bad,f98,f10,f11,f13,f19,f26,f45,f5,f9,hh3,hh7]
        ·obtain hh8|hh8:=lt_or_ge t 1
         ·linarith only[f13,f20,f6,hh7,hh8]
         ·obtain hh9|hh9:=lt_or_ge (a/2) 1
          ·linarith only[f19,f3,f4,f6,hh6,hh8,hh9]
          ·obtain hh10|hh10:=lt_or_ge a 3
           ·linarith only[bad,f98,f10,f11,f13,f19,f23,f3,f45,f9,hh10,hh3,hh9]
           ·obtain hh11|hh11:=lt_or_ge t 2
            ·linarith only[f13,f20,f6,hh10,hh11]
            ·obtain hh12|hh12:=lt_or_ge (a/2) 2
             ·linarith only[f19,f3,f4,f6,hh11,hh12,hh6]
             ·obtain hh13|hh13:=lt_or_ge t 3
              ·linarith only[bad,f98,f10,f11,f13,f19,f23,f3,f45,f6,f9,hh12,hh13,hh3]
              ·linarith only[bad,f98,f10,f19,f23,f34,f4,f45,f6,f9,hh13,hh6]
       ·obtain hh7|hh7:=lt_or_ge (2*a+5*ρ-2*τ) (-1)
        ·linarith only[f26,hh7]
        ·obtain hh8|hh8:=lt_or_ge (a/2) 1
         ·linarith only[bad,f98,f10,f11,f19,f26,f3,f4,f45,f9,hh3,hh6,hh8]
         ·linarith only[bad,f98,f10,f11,f19,f23,f3,f4,f45,f9,hh3,hh6,hh8]
   ·obtain hh3|hh3:=lt_or_ge (τ/2) 1
    ·linarith only[f11,f20,hh3]
    ·obtain f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45:=f45
     ·linarith only[f20,f45]
     ·linarith only[f45,hh0]
     ·linarith only[f11,f14,f45,f7,hh3]
     ·linarith only[f11,f14,f20,f45,f7,hh3]
     ·linarith only[f11,f19,f26,f45,f6,f7,hh3]
     ·linarith only[f11,f14,f20,f26,f45,f6,f7,hh3]
     ·linarith only[bad,f98,f10,f11,f14,f19,f26,f34,f4,f45,f9,hh3]
     ·linarith only[bad,f98,f10,f11,f14,f19,f26,f45,f5,f6,f7,f9,hh3]
     ·linarith only[bad,f98,f10,f11,f14,f20,f26,f4,f45,f6,f7,f9,hh3]
     ·linarith only[bad,f98,f10,f11,f14,f19,f26,f4,f45,f7,f9,hh3]
     ·linarith only[bad,f98,f10,f11,f14,f19,f26,f4,f45,f7,f9,hh3]
     ·linarith only[bad,f98,f10,f11,f14,f19,f26,f4,f45,f7,f9,hh3]
private theorem qSw {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:wdd j a ρ τ y t φ) (lev:j=1):
 0  <=  316136*((8*a+20*ρ-8*τ))+1470912*(H)+314511*(y)-1480734*(τ)+13000*((wci 2 τ))+1562000*(φ)+56791*(i)+224671*(m)-979588*((a%2))-271000*(if (1:ℤ) <= a then (1:ℤ) else 0)+0:=by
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
 have f0:0 <= (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ/\0 <= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f1:0 <= (a+y+ρ-2*τ)-a-y-ρ+2*τ/\0 <= -((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
 have f2:0 <= (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)/\0 <= -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)):=by omega
 have f3:0 <= (a%2)-a+2*(a/2)/\0 <= -((a%2)-a+2*(a/2)):=by omega
 have f4:0 <= (a%2)/\0 <= 1-(a%2):=by omega
 have f5:0 <= a-(a%2):=by clear*-ha;omega
 have f6:0 <= 2*t-a-H-y/\0 <= -(2*t-a-H-y):=by clear*-tt0;omega
 have f7:0 <= a:=by clear*-ha;omega
 have f8:0 <= τ:=by clear*-ht;omega
 have f9:0 <= i:=by clear*-hn;omega
 have f10:0 <= m:=by clear*-mn;omega
 have f11:0 <= τ-2*(τ/2)/\0 <= -(τ-2*(τ/2)):=by clear*-dv;omega
 have f13:0 <= H:=by clear*-mh;omega
 have f14:0 <= (8*a+20*ρ-8*τ):=by clear*-d;omega
 have f15:0 <= (wci 2 τ):=by unfold wci ucQ;split_ifs<;>omega
 have f16:0 <= (wci 2 τ)-τ+2:=by unfold wci ucQ;split_ifs<;>omega
 have f19:0 <= y/\0 <= 1-y:=by clear*-hy;split_ifs at hy<;>omega
 have f20:0 <= -τ/\0 <= -y\/0 <= τ-1/\0 <= y-1:=by clear*-hy;split_ifs at hy<;>omega
 have f21:0 <= -τ\/0 <= (8*a+20*ρ-8*τ)+4*H-4*a+(-4)\/0 <= (8*a+20*ρ-8*τ)-a-16*τ-3*H+3\/0 <= (8*a+20*ρ-8*τ)-3*a-32*τ+5:=by clear*-hp;omega
 have f22:0 <= τ-1\/0 <= (8*a+20*ρ-8*τ)-a+0:=by clear*-pol;omega
 have f26:0 <= -a/\0 <= -(if (1:ℤ) <= a then (1:ℤ) else 0)\/0 <= a-1/\0 <= (if (1:ℤ) <= a then (1:ℤ) else 0)-1/\0 <= 1-(if (1:ℤ) <= a then (1:ℤ) else 0):=by split_ifs<;>omega
 have f27:0 <= 1-(if (1:ℤ) <= a then (1:ℤ) else 0):=by split_ifs<;>omega
 have f28:0 <= (8*a+20*ρ-8*τ)-1\/0 <= -τ\/0 <= H-a-1:=by clear*-pos d;omega
 have f35:0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0 <= -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=by clear*-ze;omega
 have f36:0 <= (t)-2*(t/2)/\0 <= 1-(t)+2*(t/2):=by omega
 have f37:0 <= φ+t-2*(t/2):=by clear*-floor0;omega
 have f38:0 <= φ+1:=by clear*-floor0;omega
 have f39:0 <= ((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2)/\0 <= 1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2):=by omega
 have f40:0 <= ((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)/\0 <= -(((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)):=by omega
 have f42:0 <= (((a+y+ρ-2*τ+t)/2)+t)-2*(((a+y+ρ-2*τ+t)/2+t)/2)/\0 <= 1-(((a+y+ρ-2*τ+t)/2)+t)+2*(((a+y+ρ-2*τ+t)/2+t)/2):=by omega
 have f43:0 <= (3*a+1)-(3*a+1)/\0 <= -((3*a+1)-(3*a+1)):=by omega
 have f44:0 <= (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)/\0 <= -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)):=by omega
 have f45:0 <= (t+4*τ-y)-(t+4*τ-y)/\0 <= -((t+4*τ-y)-(t+4*τ-y)):=by omega
 have f46:0 <= (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))/\0 <= -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))):=by omega
 have f48:0 <= -τ\/0 <= -t-1\/0 <= 1-a-ρ-6*τ\/0 <= -(4*a+3*y+4*ρ+1)-1\/0 <= -(t+4*τ-y)-1\/0 <= -(t+4*τ-y+(a+y+ρ-2*τ))-1\/0 <= (a+y+ρ-2*τ)+t\/0 <= 2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t:=by
  clear*-info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.2
   simp only[zz,wd1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f49:0 <= -τ\/0 <= -t-1\/0 <= 1-a-ρ-6*τ\/0 <= -(4*a+3*y+4*ρ+1)-1\/0 <= -(t+4*τ-y)-1\/0 <= -(t+4*τ-y+(a+y+ρ-2*τ))-1\/0 <= (a+y+ρ-2*τ)\/0 <= 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1)\/0 <= 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1)\/0 <= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y)\/0 <= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ))\/0 <= φ+(a+y+ρ-2*τ):=by
  clear*-info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).second lev
   simp only[zz,wd1,wfi,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98:0 <= (wci 2 τ):=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 have f110:0 <= τ-2*(τ/2)/\0 <= 2*(τ/2)-τ:=by clear*-dv;omega
 have f111:0 <= 2*t-a-H-y/\0 <= a+H+y-2*t:=by have xx:=s.intt;clear*-xx;omega
 have f112:0 <= τ:=by exact s.ht
 have f113:0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0 <= 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear*-xx;omega
 have f104:0 <= 3-τ\/0 <= τ-5\/0 <= (wci 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 have f108:0 <= 7-τ\/0 <= τ-9\/0 <= (wci 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 by_contra! bad64
 have bad:0 <= -1-(316136*((8*a+20*ρ-8*τ))+1470912*(H)+314511*(y)-1480734*(τ)+13000*((wci 2 τ))+1562000*(φ)+56791*(i)+224671*(m)-979588*((a%2))-271000*(if (1:ℤ) <= a then (1:ℤ) else 0)+0):=by clear*-bad64;omega
 exact _go 120 (_B 9 (_B 4 (_B 2 (_B 1 (_L (a%2)) (_L (a))) (_B 3 (_L (a/2)) (_L (t)))) (_B 6 (_B 5 (_L (H)) (_L (y))) (_B 7 (_L (τ)) (_B 8 (_L (i)) (_L (m)))))) (_B 13 (_B 11 (_B 10 (_L (τ/2)) (_L (ρ))) (_B 12 (_L (((if (1:ℤ) <= a then (1:ℤ) else 0)))) (_L ((a+y+ρ-2*τ)/2)))) (_B 15 (_B 14 (_L (t/2)) (_L (φ))) (_B 16 (_L ((a+y+ρ-2*τ+t)/2)) (_B 17 (_L (((a+y+ρ-2*τ+t)/2+t)/2)) (_L (((wci 2 τ))))))))) (_B 26 (_B 13 (_B 6 (_B 3 (_B 1 (_L (_p (_a (_s _v0 _v1) (_m 2 _v2)))) (_B 2 (_L (_p (_g (_a (_s _v0 _v1) (_m 2 _v2))))) (_L (_p _v0)))) (_B 4 (_L (_p (_s (_n 1) _v0))) (_B 5 (_L (_p (_s _v1 _v0))) (_L (_p (_s (_s (_s (_m 2 _v3) _v1) _v4) _v5)))))) (_B 9 (_B 7 (_L (_p (_g (_s (_s (_s (_m 2 _v3) _v1) _v4) _v5)))) (_B 8 (_L (_p _v1)) (_L (_p _v6)))) (_B 11 (_B 10 (_L (_p _v7)) (_L (_p _v8))) (_B 12 (_L (_p (_s _v6 (_m 2 _v9)))) (_L (_p (_g (_s _v6 (_m 2 _v9))))))))) (_B 19 (_B 16 (_B 14 (_L (_p _v4)) (_B 15 (_L (_p (_s (_a (_m 8 _v1) (_m 20 _v10)) (_m 8 _v6)))) (_L (_p _v5)))) (_B 17 (_L (_p (_s (_n 1) _v5))) (_B 18 (_L (_al (_bo (_p (_g _v6)) (_p (_g _v5))) (_bo (_p (_s _v6 (_n 1))) (_p (_s _v5 (_n 1)))))) (_L (_al (_p (_g _v6)) (_al (_p (_a (_s (_a (_s (_a (_m 8 _v1) (_m 20 _v10)) (_m 8 _v6)) (_m 4 _v4)) (_m 4 _v1)) (_g (_n 4)))) (_al (_p (_a (_s (_s (_s (_s (_a (_m 8 _v1) (_m 20 _v10)) (_m 8 _v6)) _v1) (_m 16 _v6)) (_m 3 _v4)) (_n 3))) (_p (_a (_s (_s (_s (_a (_m 8 _v1) (_m 20 _v10)) (_m 8 _v6)) (_m 3 _v1)) (_m 32 _v6)) (_n 5)))))))))) (_B 22 (_B 20 (_L (_al (_p (_s _v6 (_n 1))) (_p (_a (_s (_s (_a (_m 8 _v1) (_m 20 _v10)) (_m 8 _v6)) _v1) (_n 0))))) (_B 21 (_L (_al (_bo (_p (_g _v1)) (_p (_g _v11))) (_bo (_p (_s _v1 (_n 1))) (_bo (_p (_s _v11 (_n 1))) (_p (_s (_n 1) _v11)))))) (_L (_p (_s (_n 1) _v11))))) (_B 24 (_B 23 (_L (_al (_p (_s (_s (_a (_m 8 _v1) (_m 20 _v10)) (_m 8 _v6)) (_n 1))) (_al (_p (_g _v6)) (_p (_s (_s _v4 _v1) (_n 1)))))) (_L (_p (_s (_s (_a (_a _v1 _v5) _v10) (_m 2 _v6)) (_m 2 _v12))))) (_B 25 (_L (_p (_g (_s (_s (_a (_a _v1 _v5) _v10) (_m 2 _v6)) (_m 2 _v12))))) (_L (_p (_s _v3 (_m 2 _v13))))))))) (_B 39 (_B 32 (_B 29 (_B 27 (_L (_p (_a (_s (_n 1) _v3) (_m 2 _v13)))) (_B 28 (_L (_p (_s (_a _v14 _v3) (_m 2 _v13)))) (_L (_p (_a _v14 (_n 1)))))) (_B 30 (_L (_p (_s (_a (_s (_a (_a _v1 _v5) _v10) (_m 2 _v6)) _v3) (_m 2 _v15)))) (_B 31 (_L (_p (_a (_s (_n 1) (_a (_s (_a (_a _v1 _v5) _v10) (_m 2 _v6)) _v3)) (_m 2 _v15)))) (_L (_p (_s (_a _v15 _v3) (_m 2 _v16))))))) (_B 35 (_B 33 (_L (_p (_a (_s (_n 1) (_a _v15 _v3)) (_m 2 _v16)))) (_B 34 (_L (_al (_p (_g _v6)) (_al (_p (_s (_g _v3) (_n 1))) (_al (_p (_s (_s (_s (_n 1) _v1) _v10) (_m 6 _v6))) (_al (_p (_s (_g (_a (_a (_a (_m 4 _v1) (_m 3 _v5)) (_m 4 _v10)) (_n 1))) (_n 1))) (_al (_p (_s (_g (_s (_a _v3 (_m 4 _v6)) _v5)) (_n 1))) (_al (_p (_s (_g (_a (_s (_a _v3 (_m 4 _v6)) _v5) (_s (_a (_a _v1 _v5) _v10) (_m 2 _v6)))) (_n 1))) (_al (_p (_a (_s (_a (_a _v1 _v5) _v10) (_m 2 _v6)) _v3)) (_p (_s (_s (_m 2 _v15) (_s (_a (_a _v1 _v5) _v10) (_m 2 _v6))) _v3)))))))))) (_L (_al (_p (_g _v6)) (_al (_p (_s (_g _v3) (_n 1))) (_al (_p (_s (_s (_s (_n 1) _v1) _v10) (_m 6 _v6))) (_al (_p (_s (_g (_a (_a (_a (_m 4 _v1) (_m 3 _v5)) (_m 4 _v10)) (_n 1))) (_n 1))) (_al (_p (_s (_g (_s (_a _v3 (_m 4 _v6)) _v5)) (_n 1))) (_al (_p (_s (_g (_a (_s (_a _v3 (_m 4 _v6)) _v5) (_s (_a (_a _v1 _v5) _v10) (_m 2 _v6)))) (_n 1))) (_al (_p (_s (_a (_a _v1 _v5) _v10) (_m 2 _v6))) (_al (_p (_s (_a (_a (_a (_m 2 _v14) (_m 2 (_s (_a (_a _v1 _v5) _v10) (_m 2 _v6)))) (_m 2 _v3)) (_n 3)) (_a (_m 3 _v1) (_n 1)))) (_al (_p (_s (_a (_a (_a (_m 2 _v14) (_m 2 (_s (_a (_a _v1 _v5) _v10) (_m 2 _v6)))) (_m 2 _v3)) (_n 3)) (_a (_a (_a (_m 4 _v1) (_m 3 _v5)) (_m 4 _v10)) (_n 1)))) (_al (_p (_s (_a (_a (_a _v14 (_s (_a (_a _v1 _v5) _v10) (_m 2 _v6))) _v3) (_n 1)) (_s (_a _v3 (_m 4 _v6)) _v5))) (_al (_p (_s (_a (_a (_a _v14 (_s (_a (_a _v1 _v5) _v10) (_m 2 _v6))) _v3) (_n 1)) (_a (_s (_a _v3 (_m 4 _v6)) _v5) (_s (_a (_a _v1 _v5) _v10) (_m 2 _v6))))) (_p (_a _v14 (_s (_a (_a _v1 _v5) _v10) (_m 2 _v6)))))))))))))))))) (_B 37 (_B 36 (_L (_p _v17)) (_L (_p (_s (_g (_n 1)) (_a (_s (_s (_a (_a (_a (_a (_s (_a (_a (_m 316136 (_s (_a (_m 8 _v1) (_m 20 _v10)) (_m 8 _v6))) (_m 1470912 _v4)) (_m 314511 _v5)) (_m 1480734 _v6)) (_m 13000 _v17)) (_m 1562000 _v14)) (_m 56791 _v7)) (_m 224671 _v8)) (_m 979588 _v0)) (_m 271000 _v11)) (_n 0)))))) (_B 38 (_L _0) (_L _0))))) (_B 46 (_B 42 (_B 40 (_L _0) (_B 41 (_L _0) (_L _0))) (_B 44 (_B 43 (_L _0) (_L _0)) (_B 45 (_L _0) (_L _0)))) (_B 49 (_B 47 (_L _0) (_B 48 (_L _0) (_L _0))) (_B 51 (_B 50 (_L _0) (_L _0)) (_B 52 (_L _0) (_L _0))))))) (_J 20 (_E _v14 (-1) (_E _v13 (-1) (_V 6 0x42701070105021a010f010d) (_J 17 (_V 14 0x1671c003a7150df00e9b775c2891671c00e183bca103842ce3800e6c108a603a52564440e504694c43a816981e0e44134ba038e036d9f0e28cb202a30124) (_E _v9 0 (_V 3 0x2290111010c) (_J 34 (_Z 17 34) (_J 34 (_V 5 0x107010502220128010d) (_J 34 (_V 5 0x4002a90c071422010e800b) (_J 34 (_V 6 0x10290c0705220f28010e080b) (_J 34 (_V 7 0x829022701260122011b0110040b) (_J 34 (_V 8 0x6029282714260c071422141b010e300b) (_J 34 (_V 15 0x10789c412a5671c003a7150df00e9b775c2891671c00e1981e8803a20ef2840e0cb38e0039b0422980e95415280394721f510e420f138838b036d9f0e28cb202a30124) (_J 34 (_V 14 0x7b11b504a96945b00e981154cc3890f0a6c0e1dc0e3003864abc940e11c0e3003a214acf80e9404e2add44900ce5a80e3bd88da838b11241b0e2bf7a02a30524) (_J 34 (_V 14 0xd4d8b504a96945b00e981154cc3891671c00e1dc0e3003867038c00e892af25038314acf80e945ffb2c3a82357680e3806a6c5a848b11241b0e2bf7a02a30524) (_J 34 (_V 15 0x40b5ac412a5671c003a77588100e9b775c2891671c00e1981e8803a20ef2840e0cb38e0039b0422980e95415280394d299710e400816b58848b036d9f0e28cb202a30124) (_J 34 (_V 5 0x829012601220110040b) (_V 15 0x10789c412a5671c003a77588100e9b775c2891671c00e1981e8803a20ef2840e0cb38e0039b0422980e95415280394721f510e420f138838b036d9f0e28cb202a30124))))))))))))))) (_J 17 (_V 12 0x5f56403a6ddd70a243bca103840422980e943bca1039416981e0e4413323c38f04d2e80e3859c70038d036d9f0e28cb202a30124) (_J 22 (_J 18 (_Z 17 18) (_J 18 (_E _v3 0 (_V 5 0x228010701050127010d) (_E _v6 1 (_V 13 0x16981e0ea4b38e003a817d5900e9b775c2891671c00e183bca1038404d2e80e58108a603a52564440e504694c4390036d9f0e28cb202a30124) (_J 34 (_Z 17 34) (_J 34 (_Z 34 40) (_J 34 (_V 4 0x80290c0714220116) (_J 34 (_V 5 0x8290c07052201160f27) (_J 34 (_V 4 0x429012801220110) (_J 34 (_V 5 0x302914280c0714220116) (_J 34 (_V 13 0x83c4e20ea4b38e003a817d5900e9b775c2891671c00e1981e8803a20ef2840e0c108a603a55054a00e51c87d44390036d9f0e28cb202a30124) (_J 34 (_E _v15 (-1) (_J 33 (_Z 17 33) (_J 33 (_Z 33 40) (_J 33 (_V 4 0x80290c0714210116) (_J 33 (_V 5 0x8290c07052101160f27) (_J 33 (_V 4 0x429012801210110) (_J 33 (_V 5 0x302914280c0714210116) (_J 33 (_V 13 0xf6236a0ea5dcaf403a60455330e25c0e3003864abc940e1381c6003a10ce5a80e5852b3e03a501419fd4125004e2add449011241b0e2bf7a02a30524) (_E _v12 (-2) (_V 14 0x5437c004a80136cfa812ac3775c038901671c00121bbca100384beac800e8a6d9f5039841e2710e5908a6003a5a1cf740e5007f110f049036d9f00e280cb2003a31024) (_V 14 0x20f13883a92ce3800ea303d1003ab17d5900e9b775c2891671c00e183bca10384607a200e5c108a603a55f47240e51c87d44390036d9f0e28cb202a30124))))))))) (_V 14 0x7038c004aaf6236a0ea5dcaf403a60455330e25c0e3003864abc940e1381c60039d0ce5a80e5852b3e03a501419fd4125004e2add449011241b0e2bf7a02a30524)) (_J 34 (_V 13 0x229ba20ea45437c03a8ddd70a2459c7003860beac80e883bca103830603fc0e58108a603a50824d00e5016e9a4390036d9f0e28cb202a30124) (_J 34 (_V 13 0x6ee0a20ea4b38e003a8ddd70a2459c70038617d5900e883bca1038303a1d40e58108a603a524beb00e51054144390036d9f0e28cb202a30124) (_J 34 (_V 13 0x48be220ea4b38e003a8ddd70a2459c70038617d5900e883bca1038304d2e80e58108a603a51671c00e50a5eb04390036d9f0e28cb202a30124) (_V 13 0xf8a620ea4b38e003a8ddd70a2459c70038617d5900e883bca1038303a1d40e58108a603a524beb00e50a5eb04390036d9f0e28cb202a30124)))))))))))))) (_J 18 (_V 12 0x5f56403a6ddd70a24134ba03870ef2840e0c108a603a504d2e80e4813323c3a73696620e4493a9e038d036d9f0e28cb202a30124) (_V 12 0x5f56403a6ddd70a2439e2e03870ef2840e0c108a603a504d2e80e4813323c3a783c4e20e4459c70038d036d9f0e28cb202a30124)))) (_J 22 (_Z 17 22) (_E _v10 0 (_V 4 0x142808140811010e) (_J 34 (_Z 17 34) (_J 34 (_V 5 0x107010502220127010d) (_J 34 (_V 4 0x128010701220611) (_J 34 (_V 4 0x428040701220327) (_J 34 (_V 13 0x181e88012a17d59003a603775c0e27d625383871e97af0e14ef28403843d2f5e0e89e17abc396108a600e942d95cc3900db67c0e2b2c802a30424) (_J 34 (_V 7 0x228040701050222011601270411) (_J 34 (_V 12 0x10789c43a817d5900e9b775c2890f7ecd0e1c3bca103841e97af0e8859c7003960422980e94672c80390036d9f0e28cb202a30124) (_J 34 (_E (_s (_a _v3 (_m 4 _v6)) _v5) 8 (_V 13 0xd843e0ea4048a49004a803775c0e2658cc3838728e9010e18ef28403842fab200e88c377fc396108a600e960a450c3900db67c0e2b2c802a30424) (_E _v14 0 (_V 13 0xd843e0eaa0f13883a801bbae0e24f655243871e97af0e187794203841e97af0e88392f443960845300e9548b7bc39006db3e0e2996402a30224) (_E _v6 2 (_V 12 0xf4bd783ab17d5900ea981e8803a8ddd70a245e92f03870ef2840e10108a603a504cc8f0e9c59c70038d036d9f0e28cb202a30124) (_V 13 0xf8a620eaf775c289051d140e1c2fab203860ef2840e102fab203a20a86f80e58108a603a51ef3c90e400e875038e036d9f0e28cb202a30124)))) (_J 34 (_V 13 0x15a145412a00ddd703898248f80e1cbeac803863bca100e10beac803a22a1be00e584229803a513323c0e9c1b087c38e0db67c0e2b2c802a30424) (_J 34 (_V 12 0x40b5ac44a828e9010e980a66143896babc50e1cb35e303841e97af0e890d55003960c67c80e94bb26c43900a48dd0e2a61602a30324) (_J 34 (_V 12 0x303d1003a81113710e9806eeb83895c2cf80e1c7794203841e97af0e88b38e003960845300e9453fa4439006db3e0e2996402a30224) (_V 12 0x26d9f503a803775c0e248bcae03873bca100e117d59003a259c7000e584229803a54c24040e401b087c38e0db67c0e2b2c802a30424))))))))))))))))) (_E _v3 0 (_V 5 0x22701050114010f010d) (_J 17 (_E _v12 0 (_V 6 0x282914180c142011140f010e) (_E _v1 2 (_V 14 0x14152803aac0f4400ea4b38e003a7ddd70a260f13883881671c00e183bca1038317d5900e7181e8803970422980e55c87d443a8036d9f0e28cb202a30124) (_E _v3 1 (_V 5 0x22b012a0105010f010d) (_E _v13 0 (_V 3 0x22c012b011a) (_J 19 (_Z 17 19) (_E _v2 1 (_V 15 0x2ce3800eb4beac803ac150df00eaf775c2891671c00e1895911038317d5900e6c59c7003800422980e544694c43a816981e0e44134ba038e036d9f0e28cb202a30124) (_E (_s (_a (_a _v1 _v5) _v10) (_m 2 _v6)) 3 (_V 15 0x1b8cfd012b8061285a04ad026bb0a012b02d0fac3899aec280e1804d7614049bc250b40e04d706e039554c02c0e4c0f9c1818491015c46eb123e236a6038d2c91130e280a50a03a30d24) (_E (_s (_a (_m 2 _v1) (_m 5 _v10)) (_m 2 _v6)) 1 (_V 5 0x52e0d2f080803130528) (_E _v16 2 (_V 16 0x6b426c04ae8f01600eb008b9b5004b00299850e24062d3a98488ada8a00e14045cda804a02cd78c0e0e2e6d4039e4780b00e6c319f203956560130ea3c3f78038d0a48dd0e2a61602a30324) (_E _v2 2 (_V 17 0x2cb06e012b00a65dfa04b101a516c012c033fe643890150aa40121b4a2d8039f022cf1b0120da516c039d01658370126c0532efd04803e06e80e550c60703930171f38f12a2a9e908391336c510e280be6e03a30f24) (_E _v3 3 (_V 14 0x50fce03b21de5080ec7775c2890a1f9c0e145f564039c0ef2840e04108a6039504d2e80e4c5a60783910eec2b0e3c82457038d036d9f0e28cb202a30124) (_E _v2 3 (_V 14 0x8cf6c03b32ce3800ecb775c2891671c00e1882457038317d5900e70467b603800422980e54134ba039311a5310ea05a6078391036d9f0e28cb202a30124) (_E _v3 4 (_V 14 0x50fce03b41de5080ecf775c2890a1f9c0e145f564039c0ef2840e04108a6039504d2e80e4c5a60783910eec2b0e3c82457038d036d9f0e28cb202a30124) (_V 13 0x9a5d00ed3775c28904d2e80e183bca1038317d5900e70108a6039504d2e80e4c19642a816981e0e44467b6038d036d9f0e28cb202a30124)))))))))))))) (_J 22 (_J 18 (_Z 17 18) (_J 18 (_E _v9 0 (_V 3 0x2290111010c) (_J 34 (_Z 17 34) (_J 34 (_Z 34 39) (_J 34 (_V 5 0x4002a9142201160c14800b) (_J 34 (_V 6 0x1029052201160c140f28080b) (_J 34 (_V 5 0x829012701220110040b) (_J 34 (_V 8 0x60290a0514221a1401120a28060d300b) (_J 34 (_E _v2 0 (_V 14 0x1cf17003aa010789c412a7775c289607a200e8923559038317d5900e70e78b803800422980e556eb6443901671c00e360f138838b036d9f0e28cb202a30124) (_E _v16 0 (_V 10 0x82b062a0305022204200302021e03010328030d) (_E _v1 2 (_V 14 0x12355903ac1de5080ea8041e27104a9ddd70a2581e8803a217d5900e703bca103810422980e556eb6443901671c00e360f138838b036d9f0e28cb202a30124) (_E _v13 0 (_V 6 0x12c042d0105021a0128010d) (_V 14 0x819b503ac017e48f012b43775c03895f923c0e1b87c4b03a2ef28400e0ef8d22039cbf24780e6d08a60039541e2710e4bd2e9e039036d9f00e280cb2003a31024))))) (_J 34 (_E _v16 0 (_J 33 (_Z 17 33) (_J 33 (_Z 33 39) (_J 33 (_V 9 0x80a83014d08440802078f0500c4850a00500291) (_J 33 (_V 9 0x102a060504210820041e161401121628020d) (_J 33 (_V 5 0x829012701210110040b) (_J 33 (_V 7 0xa0514211a1401120a283011060d) (_J 33 (_E _v3 1 (_V 14 0x232fcc03ab010789c412a7775c2891622880e142fab203a248a4900e843bca103830422980e55162c243902c94480e360f138838b036d9f0e28cb202a30124) (_V 15 0x323167c12ac09b67d404aa0ddd700e24059c7000486beac800e8804db3ea04a0ef28400e0e6d9f5039e41e2710e5908a6003a64d58cc0e5007f110f049036d9f00e280cb2003a31024)) (_E _v6 2 (_E _v12 (-1) (_V 6 0x202b282c141801160c141428) (_V 17 0x9a5d000ea8041e27104a9010e22c012b3775c28939e2e00e149a5d003a14d2e800e803bca1038317d5900e721c45803970422980e54872ac43905054a00e360f138838b036d9f0e28cb202a30124)) (_V 15 0x8a017a0eae8037003aa0b43eb0e257b9c003869aec280e88a00dc03a15006e00e830942d038335c1b80e5406535c604943137f00e4804b962744902c91130e280a50a03a30d24))))))))) (_E _v10 0 (_V 14 0xc89bf03ab4733f40ea7775c2890beac80e182fab203a20ef2840e0c0e08243960422980e540a86f83921ef3c90e408e67e838b036d9f0e28cb202a30124) (_V 15 0x10789c412adc97a203aa03775c0e25671c003862ee38d0e88e4bd1039f3bca100e0c725e8839d018f260e7042298039552e1eb0e5303ce003900db67c0e2b2c802a30424))) (_J 34 (_V 14 0x114dd103a9ddd70a242fab203860beac80e883bca1038303623e0e58108a603950ce9200e500a86f839204cc8f0ea08a6e8838b036d9f0e28cb202a30124) (_J 34 (_V 13 0xddc1440ea7775c28917d5900e883bca103830422980e54e98029403a1d40e48ab7a4439007ea700e35bb828838b036d9f0e28cb202a30124) (_J 34 (_V 13 0x917c440ea7775c28917d5900e883bca103830422980e544d2e8039404d2e80e484c24043900326200e3522f88838b036d9f0e28cb202a30124) (_V 13 0x1f14c40ea7775c28917d5900e883bca103830422980e54e98029403a1d40e484c240439007ea700e343e298838b036d9f0e28cb202a30124))))))))))))) (_J 18 (_V 12 0x3775c2890ef2840e0c5f564039c0422980e54134ba039404d2e80e4813323c3a83696620e4493a9e038d036d9f0e28cb202a30124) (_V 12 0x3775c2890ef2840e0c5f564039c0422980e5439e2e039404d2e80e4813323c3a883c4e20e4459c70038d036d9f0e28cb202a30124)))) (_J 22 (_Z 17 22) (_E _v9 0 (_V 3 0x2290111010c) (_J 34 (_Z 17 34) (_J 34 (_Z 34 39) (_J 34 (_V 5 0x4002a914220c14010e800b) (_J 34 (_V 6 0x102905220c140f28010e080b) (_J 34 (_V 7 0x102901050222011602140110080b) (_J 34 (_V 8 0x60290a0514220a1620140a28010e300b) (_J 34 (_V 13 0x4a83c40ea7775c2892568400e883bca1038317d5900e7059c7003960422980e54826ec439002f4180e3895078838b036d9f0e28cb202a30124) (_J 34 (_E _v10 0 (_V 14 0xc89bf03aa4733f40ea7775c2890beac80e182fab203a20ef2840e0c2a1be03960422980e547bcf243900623c70e388e67e838b036d9f0e28cb202a30124) (_V 13 0x9b67d40ea80ddd703892fab200e18beac803a23bca100e0ca86f80396108a600e56399fa03947bcf240e401b087c38e0db67c0e2b2c802a30424)) (_J 34 (_V 14 0x114dd103a9ddd70a242fab203860beac80e883bca103830a86f80e58108a603a60ce9200e5013323c3a80603fc0e388a6e8838b036d9f0e28cb202a30124) (_J 34 (_V 13 0xddc1440ea7775c28917d5900e883bca103831671c00e58108a603950824d00e50ab7a4439003a1d40e39bb828838b036d9f0e28cb202a30124) (_J 34 (_V 13 0x917c440ea7775c28917d5900e883bca103831671c00e58108a603951671c00e504c240439004d2e80e3922f88838b036d9f0e28cb202a30124) (_V 13 0x1f14c40ea7775c28917d5900e883bca103831671c00e58108a603950824d00e504c240439003a1d40e383e298838b036d9f0e28cb202a30124)))))))))))))))))) 37 ⟨⟨⟨⟨⟨f3.1,⟨f3.2,f4.1⟩⟩,⟨f4.2,⟨f5,f6.1⟩⟩⟩,⟨⟨f6.2,⟨f7,f8⟩⟩,⟨⟨f9,f10⟩,⟨f11.1,f11.2⟩⟩⟩⟩,⟨⟨⟨f13,⟨f14,f19.1⟩⟩,⟨f19.2,⟨f20,f21⟩⟩⟩,⟨⟨f22,⟨f26,f27⟩⟩,⟨⟨f28,f35.1⟩,⟨f35.2,f36.1⟩⟩⟩⟩⟩,⟨⟨⟨⟨f36.2,⟨f37,f38⟩⟩,⟨f39.1,⟨f39.2,f42.1⟩⟩⟩,⟨⟨f42.2,⟨f48,f49⟩⟩,⟨⟨f98,bad⟩,⟨_r0,_r0⟩⟩⟩⟩,⟨⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem qHy {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:wdd j a ρ τ y t φ) (lev:j=1):
 0  <=  316136*((8*a+20*ρ-8*τ))+1470912*(H)+314511*(y)-1480734*(τ)+13000*((wci 2 τ))+1562000*(φ)+56791*(i)+224671*(m)-979588*((a%2))-3936928:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have floor0:=info.floor.second lev
 have f0:0 <= (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ/\0 <= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f1:0 <= (a+y+ρ-2*τ)-a-y-ρ+2*τ/\0 <= -((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
 have f4:0 <= (a%2)/\0 <= 1-(a%2):=by omega
 have f5:0 <= a-(a%2):=by clear*-ha;omega
 have f6:0 <= 2*t-a-H-y/\0 <= -(2*t-a-H-y):=by clear*-tt0;omega
 have f9:0 <= i:=by clear*-hn;omega
 have f10:0 <= m:=by clear*-mn;omega
 have f11:0 <= τ-2*(τ/2)/\0 <= -(τ-2*(τ/2)):=by clear*-dv;omega
 have f13:0 <= H:=by clear*-mh;omega
 have f14:0 <= (8*a+20*ρ-8*τ)-16:=by clear*-d;omega
 have f15:0 <= (wci 2 τ):=by unfold wci ucQ;split_ifs<;>omega
 have f16:0 <= (wci 2 τ)-τ+2:=by unfold wci ucQ;split_ifs<;>omega
 have f19:0 <= y/\0 <= 1-y:=by clear*-hy;split_ifs at hy<;>omega
 have f20:0 <= -τ/\0 <= -y\/0 <= τ-1/\0 <= y-1:=by clear*-hy;split_ifs at hy<;>omega
 have f22:0 <= a-1/\0 <= -(a-1):=by clear*-sim;omega
 have f27:0 <= φ+1:=by clear*-floor0;omega
 have f32:0 <= (3*a+1)-(3*a+1)/\0 <= -((3*a+1)-(3*a+1)):=by omega
 have f33:0 <= (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)/\0 <= -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)):=by omega
 have f34:0 <= (t+4*τ-y)-(t+4*τ-y)/\0 <= -((t+4*τ-y)-(t+4*τ-y)):=by omega
 have f35:0 <= (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))/\0 <= -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))):=by omega
 have f38:0 <= -τ\/0 <= -t-1\/0 <= 1-a-ρ-6*τ\/0 <= -(4*a+3*y+4*ρ+1)-1\/0 <= -(t+4*τ-y)-1\/0 <= -(t+4*τ-y+(a+y+ρ-2*τ))-1\/0 <= (a+y+ρ-2*τ)\/0 <= 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1)\/0 <= 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1)\/0 <= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y)\/0 <= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ))\/0 <= φ+(a+y+ρ-2*τ):=by
  clear*-info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).second lev
   simp only[zz,wd1,wfi,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98:0 <= (wci 2 τ):=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 have f110:0 <= τ-2*(τ/2)/\0 <= 2*(τ/2)-τ:=by clear*-dv;omega
 have f111:0 <= 2*t-a-H-y/\0 <= a+H+y-2*t:=by have xx:=s.intt;clear*-xx;omega
 have f112:0 <= τ:=by exact s.ht
 have f113:0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0 <= 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear*-xx;omega
 have f104:0 <= 3-τ\/0 <= τ-5\/0 <= (wci 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 have f108:0 <= 7-τ\/0 <= τ-9\/0 <= (wci 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 by_contra! bad64
 have bad:0 <= -1-(316136*((8*a+20*ρ-8*τ))+1470912*(H)+314511*(y)-1480734*(τ)+13000*((wci 2 τ))+1562000*(φ)+56791*(i)+224671*(m)-979588*((a%2))-3936928):=by clear*-bad64;omega
 exact _go 120 (_B 6 (_B 3 (_B 1 (_L (a%2)) (_B 2 (_L (t)) (_L (a)))) (_B 4 (_L (H)) (_B 5 (_L (y)) (_L (i))))) (_B 9 (_B 7 (_L (m)) (_B 8 (_L (τ)) (_L (τ/2)))) (_B 11 (_B 10 (_L (ρ)) (_L (φ))) (_B 12 (_L (((wci 2 τ)))) (_L ((a+y+ρ-2*τ)/2)))))) (_B 13 (_B 6 (_B 3 (_B 1 (_L (_p _v0)) (_B 2 (_L (_p (_s (_n 1) _v0))) (_L (_p (_s (_s (_s (_m 2 _v1) _v2) _v3) _v4))))) (_B 4 (_L (_p (_g (_s (_s (_s (_m 2 _v1) _v2) _v3) _v4)))) (_B 5 (_L (_p _v5)) (_L (_p _v6))))) (_B 9 (_B 7 (_L (_p (_s _v7 (_m 2 _v8)))) (_B 8 (_L (_p (_g (_s _v7 (_m 2 _v8))))) (_L (_p _v3)))) (_B 11 (_B 10 (_L (_p (_s (_s (_a (_m 8 _v2) (_m 20 _v9)) (_m 8 _v7)) (_n 16)))) (_L (_p _v4))) (_B 12 (_L (_p (_s (_n 1) _v4))) (_L (_al (_bo (_p (_g _v7)) (_p (_g _v4))) (_bo (_p (_s _v7 (_n 1))) (_p (_s _v4 (_n 1)))))))))) (_B 20 (_B 16 (_B 14 (_L (_p (_s _v2 (_n 1)))) (_B 15 (_L (_p (_g (_s _v2 (_n 1))))) (_L (_p (_a _v10 (_n 1)))))) (_B 18 (_B 17 (_L (_al (_p (_g _v7)) (_al (_p (_s (_g _v1) (_n 1))) (_al (_p (_s (_s (_s (_n 1) _v2) _v9) (_m 6 _v7))) (_al (_p (_s (_g (_a (_a (_a (_m 4 _v2) (_m 3 _v4)) (_m 4 _v9)) (_n 1))) (_n 1))) (_al (_p (_s (_g (_s (_a _v1 (_m 4 _v7)) _v4)) (_n 1))) (_al (_p (_s (_g (_a (_s (_a _v1 (_m 4 _v7)) _v4) (_s (_a (_a _v2 _v4) _v9) (_m 2 _v7)))) (_n 1))) (_al (_p (_s (_a (_a _v2 _v4) _v9) (_m 2 _v7))) (_al (_p (_s (_a (_a (_a (_m 2 _v10) (_m 2 (_s (_a (_a _v2 _v4) _v9) (_m 2 _v7)))) (_m 2 _v1)) (_n 3)) (_a (_m 3 _v2) (_n 1)))) (_al (_p (_s (_a (_a (_a (_m 2 _v10) (_m 2 (_s (_a (_a _v2 _v4) _v9) (_m 2 _v7)))) (_m 2 _v1)) (_n 3)) (_a (_a (_a (_m 4 _v2) (_m 3 _v4)) (_m 4 _v9)) (_n 1)))) (_al (_p (_s (_a (_a (_a _v10 (_s (_a (_a _v2 _v4) _v9) (_m 2 _v7))) _v1) (_n 1)) (_s (_a _v1 (_m 4 _v7)) _v4))) (_al (_p (_s (_a (_a (_a _v10 (_s (_a (_a _v2 _v4) _v9) (_m 2 _v7))) _v1) (_n 1)) (_a (_s (_a _v1 (_m 4 _v7)) _v4) (_s (_a (_a _v2 _v4) _v9) (_m 2 _v7))))) (_p (_a _v10 (_s (_a (_a _v2 _v4) _v9) (_m 2 _v7)))))))))))))))) (_L (_p _v11))) (_B 19 (_L (_p (_s (_s (_a (_a _v2 _v4) _v9) (_m 2 _v7)) (_m 2 _v12)))) (_L (_p (_s (_m 2 _v12) (_s (_a (_a _v2 _v4) _v9) (_m 2 _v7)))))))) (_B 23 (_B 21 (_L (_p (_s (_g (_n 1)) (_s (_s (_a (_a (_a (_a (_s (_a (_a (_m 316136 (_s (_a (_m 8 _v2) (_m 20 _v9)) (_m 8 _v7))) (_m 1470912 _v3)) (_m 314511 _v4)) (_m 1480734 _v7)) (_m 13000 _v11)) (_m 1562000 _v10)) (_m 56791 _v5)) (_m 224671 _v6)) (_m 979588 _v0)) (_n 3936928))))) (_B 22 (_L _0) (_L _0))) (_B 25 (_B 24 (_L _0) (_L _0)) (_B 26 (_L _0) (_L _0)))))) (_E _v1 0 (_V 5 0x2150102010d010a0108) (_J 12 (_V 12 0xb38e00395ddd70a1059c7003830ef2840e045f564038f1671c00e384694c439616981e0e30134ba0389036d9f0e14cb202910114) (_E _v8 0 (_V 3 0x217010c0107) (_J 16 (_Z 12 16) (_J 16 (_Z 16 21) (_J 16 (_V 5 0x40029714100c0d01098006) (_J 16 (_V 6 0x101705100c0d0f1601090806) (_J 16 (_V 5 0x81701150110010b0406) (_J 16 (_V 6 0x6017141514100c0d01093006) (_J 16 (_V 12 0x41e2710497ddd70a103bca10381607a200e405f564038f39e2e00e396eb64438b1671c00e220f1388386036d9f0e14cb202910114) (_J 16 (_E _v3 0 (_E _v12 (-1) (_E _v9 1 (_V 5 0x141a1017080e01090806) (_V 12 0x26d9f5039a03775c0e10beac803833bca100e04beac80390644c080e35ef3c9038b06c21f0e24a86f803880db67c0e172c802910414)) (_V 13 0xc0f4400e64041e2710497ddd70a103bca1038117d5900e3ce78b8038e5bad910e2c59c700388607a200e4a0f1388386036d9f0e14cb202910114)) (_E _v1 1 (_V 5 0x21901180102010d0116) (_E _v12 (-1) (_V 13 0x136cfa8126805437c004990ddd700e10059c7000483ef28400e06fab2003904d58cc0e3407f110f048b41e2710e266d9f5039336d9f00e140cb2003911014) (_V 14 0x303d10039a2ce3800e64041e2710497ddd70a1059c7003830ef2840e045f564038f5054a00e39c87d4438b607a200e4a0f1388386036d9f0e14cb202910114)))) (_J 16 (_V 13 0x4537440e5f775c2840beac80e0c3bca103810beac80e400988a038d04cc8f0e58180ff03890a86f80e208a6e88386036d9f0e14cb202910114) (_J 16 (_V 12 0x3770510397ddd70a103bca1038117d5900e403933c038e2ade910e2c0e87503891671c00e21bb8288386036d9f0e14cb202910114) (_J 16 (_V 11 0x917c440e5f775c2840ef2840e045f56403901309010e2c134ba03891671c00e2122f888386036d9f0e14cb202910114) (_E _v12 (-1) (_E _v9 1 (_V 5 0x14191017080e01090806) (_V 11 0x9b67d40e640ddd703843bca100e057d590039004f5c80e3530901038b06c21f0e25671c003880db67c0e172c802910414)) (_V 13 0xc0f4400e60041e2710497ddd70a103bca1038117d5900e3ce78b8038e5bad910e2c59c700388607a200e4a0f1388386036d9f0e14cb202910114)))))))))))))))) 21 ⟨⟨⟨⟨f4.1,⟨f4.2,f6.1⟩⟩,⟨f6.2,⟨f9,f10⟩⟩⟩,⟨⟨f11.1,⟨f11.2,f13⟩⟩,⟨⟨f14,f19.1⟩,⟨f19.2,f20⟩⟩⟩⟩,⟨⟨⟨f22.1,⟨f22.2,f27⟩⟩,⟨⟨f38,f98⟩,⟨f113.1,f113.2⟩⟩⟩,⟨⟨bad,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem qIB {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:wdd j a ρ τ y t φ) (lev:j=1):
 0  <=  316136*((8*a+20*ρ-8*τ))+1470912*(H)+314511*(y)-1480734*(τ)+13000*((wci 2 τ))+1562000*(φ)+56791*(i)+224671*(m)-979588*((a%2))+0:=by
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
 have f0:0 <= (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ/\0 <= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f1:0 <= (a+y+ρ-2*τ)-a-y-ρ+2*τ/\0 <= -((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
 have f2:0 <= (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)/\0 <= -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)):=by omega
 have f3:0 <= (a%2)-a+2*(a/2)/\0 <= -((a%2)-a+2*(a/2)):=by omega
 have f4:0 <= (a%2)/\0 <= 1-(a%2):=by omega
 have f5:0 <= a-(a%2):=by clear*-ha;omega
 have f6:0 <= 2*t-a-H-y/\0 <= -(2*t-a-H-y):=by clear*-tt0;omega
 have f7:0 <= a:=by clear*-ha;omega
 have f8:0 <= τ:=by clear*-ht;omega
 have f9:0 <= i:=by clear*-hn;omega
 have f10:0 <= m:=by clear*-mn;omega
 have f11:0 <= τ-2*(τ/2)/\0 <= -(τ-2*(τ/2)):=by clear*-dv;omega
 have f12:0 <= (ρ)-2*(ρ/2)/\0 <= 1-(ρ)+2*(ρ/2):=by omega
 have f13:0 <= H:=by clear*-mh;omega
 have f14:0 <= (8*a+20*ρ-8*τ):=by clear*-d;omega
 have f15:0 <= (wci 2 τ):=by unfold wci ucQ;split_ifs<;>omega
 have f16:0 <= (wci 2 τ)-τ+2:=by unfold wci ucQ;split_ifs<;>omega
 have f19:0 <= y/\0 <= 1-y:=by clear*-yl yh;omega
 have f20:0 <= -τ\/0 <= -y:=by clear*-yu;omega
 have f22:0 <= (8*a+20*ρ-8*τ)-a+3*y\/0 <= (8*a+20*ρ-8*τ)-4*a+4*H:=by clear*-pol;omega
 have f24:0 <= -τ\/0 <= (8*a+20*ρ-8*τ)-1\/0 <= -(a%2)\/0 <= -ρ-2/\0 <= 3*a-8*τ:=by clear*-pos d;omega
 have f28:0 <= τ-(2)\/0 <= (0)-τ\/0 <= (8*a+20*ρ-8*τ)-(5)\/0 <= (3)-(8*a+20*ρ-8*τ)\/0 <= H-1:=by clear*-e1 mh;omega
 have f30:0 <= (8*a+20*ρ-8*τ)-1\/0 <= τ-1\/0 <= -a:=by have hn70:=s.ht;clear*-d e0 hn70;omega
 have f31:0 <= (8*a+20*ρ-8*τ)+4*H-4*a-4*y\/0 <= (8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H\/0 <= (8*a+20*ρ-8*τ)+5*y-3*a-32*τ:=by clear*-ext0;omega
 have f33:0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0 <= -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=by clear*-ze;omega
 have f34:0 <= (t)-2*(t/2)/\0 <= 1-(t)+2*(t/2):=by omega
 have f35:0 <= φ+t-2*(t/2):=by clear*-floor0;omega
 have f36:0 <= φ+1:=by clear*-floor0;omega
 have f37:0 <= ((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2)/\0 <= 1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2):=by omega
 have f41:0 <= (3*a+1)-(3*a+1)/\0 <= -((3*a+1)-(3*a+1)):=by omega
 have f42:0 <= (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)/\0 <= -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)):=by omega
 have f43:0 <= (t+4*τ-y)-(t+4*τ-y)/\0 <= -((t+4*τ-y)-(t+4*τ-y)):=by omega
 have f44:0 <= (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))/\0 <= -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))):=by omega
 have f47:0 <= -τ\/0 <= -t-1\/0 <= 1-a-ρ-6*τ\/0 <= -(4*a+3*y+4*ρ+1)-1\/0 <= -(t+4*τ-y)-1\/0 <= -(t+4*τ-y+(a+y+ρ-2*τ))-1\/0 <= (a+y+ρ-2*τ)\/0 <= 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1)\/0 <= 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1)\/0 <= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y)\/0 <= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ))\/0 <= φ+(a+y+ρ-2*τ):=by
  clear*-info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).second lev
   simp only[zz,wd1,wfi,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98:0 <= (wci 2 τ):=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 have f110:0 <= τ-2*(τ/2)/\0 <= 2*(τ/2)-τ:=by clear*-dv;omega
 have f111:0 <= 2*t-a-H-y/\0 <= a+H+y-2*t:=by have xx:=s.intt;clear*-xx;omega
 have f112:0 <= τ:=by exact s.ht
 have f113:0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0 <= 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear*-xx;omega
 have f104:0 <= 3-τ\/0 <= τ-5\/0 <= (wci 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 have f108:0 <= 7-τ\/0 <= τ-9\/0 <= (wci 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 by_contra! bad64
 have bad:0 <= -1-(316136*((8*a+20*ρ-8*τ))+1470912*(H)+314511*(y)-1480734*(τ)+13000*((wci 2 τ))+1562000*(φ)+56791*(i)+224671*(m)-979588*((a%2))+0):=by clear*-bad64;omega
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
        ·linarith only[bad,f98,f10,f20,f30,f35,f47,f5,f6,f9,hh0,hh1,hh5]
        ·linarith only[bad,f98,f10,f19,f30,f35,f47,f5,f6,f9,hh0,hh1,hh5]
        ·linarith only[f20,f35,f47,hh0,hh1,hh5]
        ·linarith only[bad,f98,f10,f20,f30,f35,f47,f5,f6,f9,hh0,hh1,hh5]
        ·obtain f22|f22:=f22
         ·obtain f31|f31|f31:=f31
          ·obtain hh10|hh10:=lt_or_ge (τ/2) 1
           ·linarith only[f11,hh10,hh5]
           ·linarith only[f11,f20,f22,f47,hh10,hh4]
          ·linarith only[bad,f98,f10,f13,f20,f31,f36,f4,f47,f9,hh5]
          ·linarith only[bad,f98,f10,f13,f20,f31,f36,f4,f47,f9,hh5]
         ·obtain hh9|hh9:=lt_or_ge (τ/2) 1
          ·linarith only[f11,hh5,hh9]
          ·linarith only[bad,f98,f10,f11,f20,f22,f36,f4,f47,f9,hh4,hh9]
        ·linarith only[bad,f98,f10,f20,f30,f35,f47,f5,f6,f9,hh0,hh1,hh5]
        ·linarith only[bad,f98,f10,f19,f30,f4,f47,f5,f6,f9,hh0,hh5]
        ·linarith only[f20,f33,f47,hh0,hh3,hh5]
        ·linarith only[f20,f47,hh0,hh5]
        ·linarith only[f33,f47,hh0,hh3]
     ·obtain f20|f20:=f20
      ·linarith only[f19,f20,f30,f33,f7,hh3]
      ·obtain f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47:=f47
       ·linarith only[f19,f30,f33,f47,f7,hh3]
       ·linarith only[f13,f19,f47,f6,f7]
       ·linarith only[bad,f98,f10,f13,f19,f35,f36,f4,f47,f6,f9,hh1,hh4]
       ·linarith only[bad,f98,f10,f19,f35,f4,f47,f5,f6,f9,hh0,hh1,hh4]
       ·linarith only[bad,f98,f10,f13,f20,f35,f36,f4,f47,f9,hh1,hh4]
       ·linarith only[bad,f98,f10,f13,f20,f35,f36,f4,f47,f6,f9,hh1,hh4]
       ·obtain hh7|hh7:=lt_or_ge (τ/2) 1
        ·linarith only[f11,f19,f30,f33,f7,hh3,hh7]
        ·obtain f31|f31|f31:=f31
         ·obtain hh9|hh9:=lt_or_ge t 3
          ·obtain hh10|hh10:=lt_or_ge (a/2) 2
           ·linarith only[bad,f98,f10,f11,f13,f20,f3,f36,f4,f47,f9,hh10,hh7]
           ·linarith only[bad,f98,f10,f11,f13,f20,f3,f36,f47,f6,f9,hh10,hh7,hh9]
          ·linarith only[bad,f98,f10,f11,f20,f31,f36,f4,f47,f6,f9,hh7,hh9]
         ·linarith only[bad,f98,f10,f11,f13,f20,f31,f36,f4,f47,f9,hh7]
         ·linarith only[bad,f98,f10,f11,f13,f20,f31,f36,f4,f47,f9,hh7]
       ·linarith only[bad,f98,f10,f13,f20,f35,f4,f47,f6,f9,hh0,hh1,hh4]
       ·linarith only[bad,f98,f10,f13,f19,f35,f36,f4,f47,f6,f9,hh1,hh4]
       ·linarith only[bad,f98,f10,f20,f33,f35,f4,f47,f6,f9,hh0,hh1,hh3,hh4]
       ·linarith only[bad,f98,f10,f20,f33,f35,f4,f47,f6,f9,hh0,hh1,hh3,hh4]
       ·linarith only[f33,f47,hh0,hh3]
    ·obtain hh4|hh4:=lt_or_ge (2*a+5*ρ-2*τ) 2
     ·obtain hh5|hh5:=lt_or_ge t 2
      ·linarith only[bad,f98,f10,f13,f19,f33,f36,f4,f6,f8,f9,hh3,hh5]
      ·obtain hh6|hh6:=lt_or_ge (t/2) 1
       ·linarith only[f34,hh5,hh6]
       ·obtain f31|f31|f31:=f31
        ·linarith only[bad,f98,f10,f30,f31,f33,f35,f36,f4,f6,f7,f9,hh3,hh6]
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
          ·linarith only[bad,f98,f10,f19,f31,f35,f4,f6,f9,hh0,hh4,hh6,hh9]
        ·linarith only[bad,f98,f10,f13,f19,f31,f35,f4,f6,f8,f9,hh0,hh6]
     ·obtain hh5|hh5:=lt_or_ge ρ 0
      ·obtain hh6|hh6:=lt_or_ge a 4
       ·linarith only[f8,hh4,hh5,hh6]
       ·obtain hh7|hh7:=lt_or_ge (a/2) 2
        ·linarith only[f3,f4,hh6,hh7]
        ·obtain hh8|hh8:=lt_or_ge t 3
         ·linarith only[bad,f98,f10,f13,f19,f3,f36,f6,f9,hh4,hh5,hh7,hh8]
         ·obtain hh9|hh9:=lt_or_ge (a/2) 3
          ·obtain f20|f20:=f20
           ·linarith only[bad,f98,f10,f13,f20,f3,f36,f4,f6,f9,hh4,hh8,hh9]
           ·linarith only[bad,f98,f10,f20,f3,f33,f36,f4,f6,f9,hh3,hh4,hh8,hh9]
          ·obtain hh10|hh10:=lt_or_ge t 4
           ·obtain f31|f31|f31:=f31
            ·linarith only[bad,f98,f10,f19,f3,f31,f36,f6,f9,hh10,hh5,hh6,hh9]
            ·linarith only[bad,f98,f10,f13,f19,f3,f31,f36,f6,f9,hh10,hh4,hh9]
            ·linarith only[bad,f98,f10,f13,f19,f3,f31,f36,f6,f9,hh10,hh4,hh9]
           ·obtain hh11|hh11:=lt_or_ge (a/2) 4
            ·obtain f20|f20:=f20
             ·linarith only[bad,f98,f10,f13,f20,f3,f36,f4,f6,f9,hh10,hh11,hh4]
             ·obtain f31|f31|f31:=f31
              ·first | linarith only[bad,f98,f10,f19,f3,f30,f31,f36,f4,f9,hh5,hh9] | (unfold wci ucQ at bad64;split_ifs at bad64<;>omega)
              ·linarith only[bad,f98,f10,f20,f3,f31,f36,f4,f6,f9,hh10,hh11,hh4]
              ·linarith only[bad,f98,f10,f20,f3,f31,f36,f4,f6,f9,hh10,hh11,hh4]
            ·obtain f22|f22:=f22
             ·obtain f20|f20:=f20
              ·linarith only[bad,f98,f10,f13,f20,f22,f3,f36,f4,f9,hh11,hh4]
              ·obtain f31|f31|f31:=f31
               ·first | linarith only[bad,f98,f10,f19,f3,f30,f31,f36,f4,f9,hh11,hh5] | (unfold wci ucQ at bad64;split_ifs at bad64<;>omega)
               ·linarith only[bad,f98,f10,f13,f20,f22,f3,f31,f36,f4,f9,hh11]
               ·linarith only[bad,f98,f10,f13,f20,f22,f3,f31,f36,f4,f9,hh11]
             ·first | linarith only[bad,f98,f10,f19,f22,f3,f30,f36,f4,f9,hh11,hh5] | (unfold wci ucQ at bad64;split_ifs at bad64<;>omega)
      ·linarith only[bad,f98,f10,f13,f19,f33,f36,f4,f8,f9,hh3,hh5]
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
       ·linarith only[bad,f98,f10,f11,f13,f20,f34,f36,f4,f47,f6,f9,hh5,hh6]
       ·obtain f22|f22:=f22
        ·obtain f31|f31|f31:=f31
         ·linarith only[bad,f98,f10,f11,f20,f31,f35,f36,f4,f47,f6,f9,hh5,hh6]
         ·linarith only[bad,f98,f10,f11,f13,f20,f31,f36,f4,f47,f9,hh5]
         ·linarith only[bad,f98,f10,f11,f13,f20,f31,f36,f4,f47,f9,hh5]
        ·linarith only[bad,f98,f10,f11,f20,f22,f35,f36,f4,f47,f6,f9,hh5,hh6]
    ·obtain f20|f20:=f20
     ·linarith only[f20,f30]
     ·linarith only[bad,f98,f10,f14,f20,f30,f4,f47,f6,f7,f9,hh0]
    ·linarith only[bad,f98,f10,f14,f19,f30,f4,f47,f6,f7,f9,hh0]
    ·obtain f20|f20:=f20
     ·linarith only[f20,f30]
     ·obtain f31|f31|f31:=f31
      ·linarith only[bad,f98,f10,f13,f20,f30,f31,f4,f47,f9,hh0]
      ·linarith only[bad,f98,f10,f13,f20,f30,f31,f36,f4,f47,f9]
      ·linarith only[bad,f98,f10,f13,f20,f30,f31,f36,f4,f47,f9]
    ·linarith only[f19,f30,f47,hh0]
    ·obtain f20|f20:=f20
     ·linarith only[f20,f30]
     ·obtain f31|f31|f31:=f31
      ·linarith only[bad,f98,f10,f13,f20,f30,f31,f4,f47,f9,hh0]
      ·linarith only[bad,f98,f10,f13,f20,f30,f31,f36,f4,f47,f9]
      ·linarith only[bad,f98,f10,f13,f20,f30,f31,f36,f4,f47,f9]
   ·obtain f20|f20:=f20
    ·linarith only[bad,f98,f10,f14,f19,f20,f30,f35,f5,f6,f9,hh0,hh1]
    ·obtain f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47:=f47
     ·linarith only[bad,f98,f10,f14,f20,f30,f35,f47,f5,f6,f9,hh0,hh1]
     ·linarith only[f13,f19,f47,f6,f7]
     ·linarith only[bad,f98,f10,f14,f20,f30,f35,f47,f5,f6,f9,hh0,hh1]
     ·linarith only[bad,f98,f10,f14,f19,f30,f35,f47,f5,f6,f9,hh0,hh1]
     ·linarith only[bad,f98,f10,f14,f20,f30,f35,f47,f5,f6,f9,hh0,hh1]
     ·linarith only[bad,f98,f10,f14,f20,f30,f35,f47,f5,f6,f9,hh0,hh1]
     ·linarith only[bad,f98,f10,f14,f20,f30,f35,f47,f5,f6,f9,hh0,hh1]
     ·linarith only[bad,f98,f10,f14,f20,f30,f35,f47,f5,f6,f9,hh0,hh1]
     ·linarith only[bad,f98,f10,f14,f20,f30,f35,f47,f5,f6,f9,hh0,hh1]
     ·linarith only[bad,f98,f10,f14,f20,f30,f35,f47,f5,f6,f9,hh0,hh1]
     ·linarith only[bad,f98,f10,f14,f20,f30,f35,f47,f5,f6,f9,hh0,hh1]
     ·linarith only[bad,f98,f10,f14,f20,f30,f35,f47,f5,f6,f9,hh0,hh1]
 ·obtain f22|f22:=f22
  ·obtain f30|f30|f30:=f30
   ·obtain hh3|hh3:=lt_or_ge a 1
    ·obtain hh4|hh4:=lt_or_ge (a+y+ρ-2*τ) 0
     ·obtain hh5|hh5:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
      ·obtain f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47:=f47
       ·linarith only[bad,f98,f10,f13,f19,f30,f47,f5,f9,hh0,hh3]
       ·linarith only[f13,f19,f47,f6,f7]
       ·linarith only[f19,f30,f33,f47,f7,hh5]
       ·linarith only[f19,f30,f33,f47,f7,hh5]
       ·linarith only[f13,f19,f30,f33,f47,f6,f7,hh5]
       ·linarith only[f13,f19,f30,f33,f47,f6,f7,hh5]
       ·linarith only[f47,hh4]
       ·obtain f20|f20:=f20
        ·linarith only[bad,f98,f10,f13,f19,f20,f30,f5,f9,hh0,hh3]
        ·first
         | (clear*-bad f98 ha ht mn hn tt0 mh yl yh yu dv d mi hh0 hh3 hh4 hh5 f20 f30 f47 ze;omega)
         | linarith only[bad,f98,f8,f9,f10,f11,f19,f20,f30,f47,ze,hh0,hh3,hh4,hh5]
         | (clear*-bad f98 ha ht mn hn tt0 mh yl yh yu dv d mi hh0 hh3 hh4 hh5 f20 f30 f47 ze
            obtain hτ|hτ:=lt_or_ge (τ/2) 3<;>omega)
       ·linarith only[bad,f98,f10,f13,f19,f30,f33,f47,f5,f6,f7,f9,hh5]
       ·linarith only[bad,f98,f10,f13,f19,f30,f33,f47,f5,f7,f9,hh5]
       ·linarith only[bad,f98,f10,f13,f19,f30,f33,f47,f5,f7,f9,hh5]
       ·linarith only[bad,f98,f10,f13,f19,f30,f33,f47,f5,f9,hh3,hh5]
      ·linarith only[f33,hh4,hh5]
     ·obtain f20|f20:=f20
      ·linarith only[bad,f98,f10,f13,f19,f20,f30,f5,f9,hh0,hh3]
      ·linarith only[bad,f98,f10,f13,f20,f30,f5,f9,hh0,hh3,hh4]
    ·obtain hh4|hh4:=lt_or_ge t 1
     ·linarith only[f13,f19,f6,hh3,hh4]
     ·obtain hh5|hh5:=lt_or_ge ρ 0
      ·obtain hh6|hh6:=lt_or_ge (ρ/2) 0
       ·obtain hh7|hh7:=lt_or_ge (a%2) 1
        ·obtain f20|f20:=f20
         ·linarith only[bad,f98,f10,f13,f19,f20,f30,f9,hh0,hh7]
         ·obtain f31|f31|f31:=f31
          ·linarith only[bad,f98,f10,f13,f19,f22,f31,f9,hh0,hh5,hh7]
          ·linarith only[bad,f98,f10,f13,f20,f22,f31,f9,hh0,hh5,hh7]
          ·linarith only[bad,f98,f10,f13,f20,f22,f31,f9,hh0,hh5,hh7]
        ·obtain hh8|hh8:=lt_or_ge y 1
         ·obtain hh9|hh9:=lt_or_ge t 2
          ·linarith only[f13,f19,f30,f6,f8,hh5,hh9]
          ·obtain f31|f31|f31:=f31
           ·first | linarith only[bad,f98,f10,f19,f30,f31,f4,f9,hh0,hh3,hh5] | (unfold wci ucQ at bad64;split_ifs at bad64<;>omega)
           ·linarith only[bad,f98,f10,f13,f22,f31,f4,f6,f9,hh0,hh8,hh9]
           ·linarith only[bad,f98,f10,f13,f22,f31,f4,f6,f9,hh0,hh8,hh9]
         ·obtain hh9|hh9:=lt_or_ge (t/2) 1
          ·linarith only[f13,f30,f34,f6,f8,hh5,hh8,hh9]
          ·obtain hh10|hh10:=lt_or_ge ((a+y+ρ-2*τ)/2) 2
           ·obtain f20|f20:=f20
            ·linarith only[f20,f30,f33,hh10,hh5,hh8]
            ·linarith only[f20,hh8]
           ·obtain hh11|hh11:=lt_or_ge (2*a+5*ρ-2*τ) 1
            ·linarith only[f19,f22,f33,f8,hh10,hh11]
            ·obtain f20|f20:=f20
             ·linarith only[bad,f98,f10,f13,f20,f4,f9,hh0,hh11,hh8]
             ·linarith only[f20,hh8]
       ·linarith only[f12,hh5,hh6]
      ·obtain f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47:=f47
       ·linarith only[bad,f98,f10,f13,f19,f4,f47,f9,hh0,hh3,hh5]
       ·linarith only[f47,hh4]
       ·linarith only[bad,f98,f10,f13,f4,f47,f6,f9,hh0,hh3,hh4,hh5]
       ·linarith only[f19,f47,hh3,hh5]
       ·linarith only[bad,f98,f10,f13,f19,f4,f47,f6,f9,hh0,hh3,hh5]
       ·linarith only[bad,f98,f10,f13,f4,f47,f6,f9,hh0,hh3,hh4,hh5]
       ·obtain f20|f20:=f20
        ·linarith only[bad,f98,f10,f13,f19,f20,f4,f9,hh0,hh3,hh5]
        ·linarith only[bad,f98,f10,f13,f20,f4,f47,f6,f9,hh0,hh4,hh5]
       ·obtain f20|f20:=f20
        ·linarith only[bad,f98,f10,f13,f19,f20,f4,f9,hh0,hh3,hh5]
        ·obtain hh8|hh8:=lt_or_ge (2*a+5*ρ-2*τ) 1
         ·linarith only[f30,hh8]
         ·linarith only[bad,f98,f10,f20,f4,f47,f6,f9,hh3,hh4,hh5,hh8]
       ·linarith only[bad,f98,f10,f13,f30,f4,f47,f6,f9,hh3,hh4,hh5]
       ·obtain f20|f20:=f20
        ·linarith only[bad,f98,f10,f13,f19,f20,f4,f9,hh0,hh3,hh5]
        ·linarith only[bad,f98,f10,f20,f4,f47,f6,f9,hh0,hh3,hh4,hh5]
       ·obtain f20|f20:=f20
        ·linarith only[bad,f98,f10,f13,f19,f20,f4,f9,hh0,hh3,hh5]
        ·linarith only[bad,f98,f10,f20,f4,f47,f6,f9,hh0,hh3,hh4,hh5]
       ·obtain f20|f20:=f20
        ·linarith only[bad,f98,f10,f13,f19,f20,f4,f9,hh0,hh3,hh5]
        ·obtain f31|f31|f31:=f31
         ·linarith only[bad,f98,f10,f13,f20,f31,f4,f47,f6,f9,hh4,hh5]
         ·linarith only[bad,f98,f10,f13,f20,f31,f4,f47,f6,f9,hh4,hh5]
         ·linarith only[bad,f98,f10,f13,f20,f31,f4,f47,f6,f9,hh4,hh5]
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
      ·linarith only[bad,f98,f10,f13,f20,f30,f31,f4,f47,f9,hh0]
      ·linarith only[bad,f98,f10,f13,f20,f30,f31,f4,f47,f9,hh0]
      ·linarith only[bad,f98,f10,f13,f20,f30,f31,f4,f47,f9,hh0]
    ·obtain hh4|hh4:=lt_or_ge (τ/2) 1
     ·linarith only[f11,f30,hh4]
     ·obtain f20|f20:=f20
      ·linarith only[f20,f30]
      ·linarith only[bad,f98,f10,f11,f13,f14,f20,f4,f47,f5,f6,f9,hh4]
    ·obtain f20|f20:=f20
     ·linarith only[f20,f30]
     ·linarith only[bad,f98,f10,f13,f20,f22,f30,f4,f47,f5,f6,f9]
    ·obtain f20|f20:=f20
     ·linarith only[f20,f30]
     ·obtain f31|f31|f31:=f31
      ·linarith only[bad,f98,f10,f13,f20,f22,f30,f31,f4,f47,f9]
      ·linarith only[bad,f98,f10,f13,f20,f30,f31,f4,f47,f9,hh0]
      ·linarith only[bad,f98,f10,f13,f20,f30,f31,f4,f47,f9,hh0]
    ·linarith only[bad,f98,f10,f13,f14,f19,f30,f4,f47,f9]
    ·obtain f20|f20:=f20
     ·linarith only[f20,f30]
     ·obtain f31|f31|f31:=f31
      ·linarith only[bad,f98,f10,f13,f20,f30,f31,f4,f47,f5,f9]
      ·linarith only[bad,f98,f10,f13,f20,f30,f31,f4,f5,f9,hh0]
      ·linarith only[bad,f98,f10,f13,f20,f30,f31,f4,f5,f9,hh0]
   ·obtain hh3|hh3:=lt_or_ge (t+4*τ-y) 1
    ·linarith only[bad,f98,f10,f13,f14,f19,f30,f5,f6,f9,hh0,hh3]
    ·obtain hh4|hh4:=lt_or_ge (a+y+ρ-2*τ) 0
     ·obtain hh5|hh5:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
      ·obtain f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47:=f47
       ·linarith only[bad,f98,f10,f13,f14,f19,f30,f47,f5,f9,hh0]
       ·linarith only[f13,f19,f47,f6,f7]
       ·linarith only[f14,f19,f33,f47,f7,hh5]
       ·linarith only[f14,f19,f33,f47,f7,hh5]
       ·linarith only[f47,hh3]
       ·linarith only[f13,f14,f19,f33,f47,f6,f7,hh5]
       ·linarith only[f47,hh4]
       ·obtain hh7|hh7:=lt_or_ge ρ 1
        ·linarith only[bad,f98,f10,f13,f14,f19,f30,f5,f9,hh0,hh7]
        ·obtain f20|f20:=f20
         ·linarith only[bad,f98,f10,f13,f19,f20,f4,f7,f9,hh0,hh7]
         ·linarith only[bad,f98,f10,f13,f14,f20,f47,f5,f6,f7,f9,hh7]
       ·linarith only[bad,f98,f10,f13,f14,f19,f33,f47,f5,f6,f7,f9,hh5]
       ·linarith only[bad,f98,f10,f13,f14,f19,f33,f47,f5,f7,f9,hh5]
       ·linarith only[bad,f98,f10,f13,f14,f19,f33,f47,f5,f7,f9,hh5]
       ·linarith only[bad,f98,f10,f13,f14,f19,f30,f33,f47,f5,f9,hh5]
      ·linarith only[f33,hh4,hh5]
     ·obtain f20|f20:=f20
      ·linarith only[bad,f98,f10,f13,f14,f19,f20,f30,f5,f9,hh0]
      ·linarith only[bad,f98,f10,f13,f20,f30,f5,f6,f9,hh0,hh3,hh4]
  ·obtain hh2|hh2:=lt_or_ge (t+4*τ-y) 1
   ·linarith only[bad,f98,f10,f13,f14,f19,f22,f5,f6,f9,hh0,hh2]
   ·obtain hh3|hh3:=lt_or_ge (a+y+ρ-2*τ) 0
    ·obtain hh4|hh4:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
     ·obtain f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47:=f47
      ·linarith only[bad,f98,f10,f13,f14,f19,f33,f47,f5,f9,hh0,hh4]
      ·linarith only[f13,f19,f47,f6,f7]
      ·linarith only[f14,f19,f33,f47,f7,hh4]
      ·linarith only[f14,f19,f33,f47,f7,hh4]
      ·linarith only[f47,hh2]
      ·linarith only[f13,f14,f19,f33,f47,f6,f7,hh4]
      ·linarith only[f47,hh3]
      ·obtain hh6|hh6:=lt_or_ge ρ 1
       ·linarith only[bad,f98,f10,f14,f19,f22,f33,f4,f47,f6,f9,hh4,hh6]
       ·obtain f20|f20:=f20
        ·linarith only[bad,f98,f10,f13,f19,f20,f4,f7,f9,hh0,hh6]
        ·linarith only[bad,f98,f10,f13,f14,f20,f47,f5,f6,f7,f9,hh6]
      ·linarith only[bad,f98,f10,f13,f14,f19,f33,f47,f5,f6,f7,f9,hh4]
      ·linarith only[bad,f98,f10,f13,f14,f19,f33,f47,f5,f7,f9,hh4]
      ·linarith only[bad,f98,f10,f13,f14,f19,f33,f47,f5,f7,f9,hh4]
      ·linarith only[bad,f98,f10,f13,f19,f22,f33,f4,f47,f5,f9,hh4]
     ·linarith only[f33,hh3,hh4]
    ·obtain f20|f20:=f20
     ·linarith only[bad,f98,f10,f13,f14,f19,f20,f22,f5,f9,hh0]
     ·obtain f30|f30|f30:=f30
      ·obtain hh6|hh6:=lt_or_ge a 1
       ·linarith only[bad,f98,f10,f13,f20,f5,f6,f9,hh0,hh2,hh3,hh6]
       ·obtain f28|f28|f28|f28|f28:=f28
        ·linarith only[bad,f98,f10,f13,f20,f22,f28,f4,f9,hh0,hh3]
        ·linarith only[bad,f98,f10,f13,f19,f22,f28,f4,f9,hh0,hh6]
        ·obtain hh8|hh8:=lt_or_ge t 1
         ·linarith only[f13,f19,f6,hh6,hh8]
         ·linarith only[bad,f98,f10,f20,f22,f28,f4,f6,f9,hh0,hh3,hh8]
        ·obtain hh8|hh8:=lt_or_ge (t+4*τ-y) 2
         ·linarith only[bad,f98,f10,f19,f22,f28,f4,f6,f9,hh0,hh6,hh8]
         ·obtain hh9|hh9:=lt_or_ge t 1
          ·linarith only[f13,f19,f6,hh6,hh9]
          ·obtain hh10|hh10:=lt_or_ge τ 1
           ·linarith only[bad,f98,f10,f20,f22,f30,f4,f6,f9,hh0,hh10,hh9]
           ·linarith only[bad,f98,f10,f20,f22,f28,f4,f9,hh0,hh10,hh3]
        ·linarith only[bad,f98,f10,f20,f22,f28,f30,f4,f9,hh0,hh3]
      ·linarith only[bad,f98,f10,f13,f20,f22,f30,f4,f9,hh0,hh3]
      ·linarith only[bad,f98,f10,f13,f20,f30,f5,f6,f9,hh0,hh2,hh3]
theorem qPy {j:ℕ} (lev:j=1):
 zj9 ⟨316136,1470912,0,314511,-1480734,13000,1562000⟩ wgR 2 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have cap:=s.kind
 interval_cases k
 ·have v:=qLr s div info lev
  norm_num [wgR,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=qPj s div info lev
  norm_num [wgR,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=qSw s div info lev
  by_cases ap:(1:ℤ) <= a<;>norm_num [wgR,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢<;>linarith only[v]
 ·have v:=qHy s div info lev
  norm_num [wgR,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=qIB s div info lev
  norm_num [wgR,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
theorem zxk {W A R H Y₀ S U C B n0 n1 v den E i m:ℤ}
 (b:Bounds W A R H Y₀ S U C B) (uc:4*U<=W+n0+n1)
 (paid:(⟨6291243,3014490,3936928,979588,56791,271000,224671⟩:Rate).total
  ((⟨316136,1470912,0,314511,-1480734,13000,1562000⟩:Mix).eval
   (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m):
  wcE ⟨6291243,3014490,3936928,979588,56791,271000,224671⟩
   4009610 1000 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold wcE
 simp only[Rate.total,Mix.eval] at paid
 norm_num
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,ha,paid,uc]
end ProximityPrize.SubmissionBinaryLower.ufn.J60
