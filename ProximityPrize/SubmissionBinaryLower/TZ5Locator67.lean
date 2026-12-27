import ProximityPrize.SubmissionBinaryLower.BetaClose62
import ProximityPrize.SubmissionBinaryLower.TLocalF3std64
import ProximityPrize.SubmissionBinaryLower.BetaLocal64u3x64hi
import ProximityPrize.SubmissionBinaryLower.TMiddle69
set_option linter.all false
set_option Elab.async false
section
open ProximityPrize.SubmissionBinaryLower.IntSum73
private def Za:Proof:=0x30da1330d0603
end
section ProofsHPayNo73
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 18500000
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
open ProximityPrize.SubmissionBinaryLower.IntSum73
set_option maxRecDepth 22000
set_option maxHeartbeats 125000000 in
private theorem treeHPayNo730 {i b v k r e w g a z u n D m t xx0 yn remG remU:ℤ}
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
 exact FastIntSum73.sumFalse
  (ProximityPrize.SubmissionBinaryLower.ContextRows73.Ybi i b v k r e w g a z u n D m t xx0 yn remG remU)
  (open ProximityPrize.SubmissionBinaryLower.ContextRows73 in (Yw (YC (Yac XcE (YN XaK (YP Xab XaT))) (Yu (Yp Xbw X7) (Yv XW (Yi XZ XaC)))) (Ym (Yf (Yj XaE XbT) (Yg Xbu (Yh Xby Xap))) (Yn (Yk (Yc (Yd XX (Yd (Yb Xa Xq) (Yb Xa (Ya (Ye Xd Xq) Xc))))) Xbo) (Yl XdL (Yo XgO Xav))))))
  (.d 19 0x301b022098603 (.d 14 (.d 16 0xc841a32009ad601c321000c840860f060c8020003090b08 (.d 11 0x191038c8026190058644004b102ad601c320080bbc18003090b09 0x190058c8026321000c840ab58070c802019102183c18003090b09)) (.d 15 0xa1039e080c284222820114103140824a0414cb00f2810032003933c1814208003090a8d (.d 15 0x6401e64203191008c8818c84126420a519013548019001cc1e0c003090a8b 0xc801e4b080c321008642062584124b0829589013dd2004b001c915830007090b8b))))
  ⟨⟨⟨⟨q0,q2⟩,⟨q4,⟨q6,q7⟩⟩⟩,⟨⟨q8,q9⟩,⟨q10,⟨q19,q20⟩⟩⟩⟩,⟨⟨⟨q22,q23⟩,⟨q25,⟨q26,q28⟩⟩⟩,⟨⟨q30,q31⟩,⟨q32,⟨q33,extra34⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 125000000 in
private theorem treeHPayNo731 {i b v k r e w g a z u n D m t xx0 yn remG remU:ℤ}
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
 exact FastIntSum73.sumFalse
  (ProximityPrize.SubmissionBinaryLower.ContextRows73.Ybi i b v k r e w g a z u n D m t xx0 yn remG remU)
  (open ProximityPrize.SubmissionBinaryLower.ContextRows73 in (Yp (YN Xeh (YP Xab (YC X7 XW))) (Yi (Yu XZ Xht) (Yj (Yw Xaw XbB) (Yf XdL XgO)))))
  0x281042364003c10185040865901050402281039904140a10285cc120a103000c180a1058b0d
  ⟨⟨⟨q0,⟨q2,q4⟩⟩,⟨q6,⟨q9,q10⟩⟩⟩,⟨⟨q19,⟨q20,q22⟩⟩,⟨⟨q25,q28⟩,⟨q34,q35⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 125000000 in
private theorem treeHPayNo732 {i b v k r e w g a z u n D m t xx0 yn remG remU:ℤ}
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
 exact FastIntSum73.sumFalse
  (ProximityPrize.SubmissionBinaryLower.ContextRows73.Ybi i b v k r e w g a z u n D m t xx0 yn remG remU)
  (open ProximityPrize.SubmissionBinaryLower.ContextRows73 in (Yo (Yi (YP Xfp (Yp (YC XaK Xab) Xfv)) (Yh (Yj Xei (Yf Xco (Yg X0 Xa2))) (Yk Xhp (Yn XaG (Yl XZ Xaw))))) (YE (Yx (Yr (Yq Xbs Xcm) (Ys Xap (Yt XdL XgO))) (Yz (Yy XaQ XdE) (YA Xa0 (YB Xav XeD)))) (YJ (YF (YD Xa6 Xa7) (YG Xcj (YH Xey Xaj))) (YI (YK Xbr XaP) (YL XcH (YM Xaq Xdb)))))))
  (.d 24 (.d 25 (.d 26 (.d 27 0x302a0db030603 0x6400d8c8421321020c840e3200cb20034449018c8422641078c841a6410980cc240030b8c842c321010b0f) (.d 28 0x3010e0a0c0e3070d0208185406284c5028789 0x3210886400e1e1907c641071199058961040641080b590217d80c3c300d00330900030b83210b1e19028c0e)) (.d 29 (.d 27 0x303302a0d8603 (.d 21 0x2d602a3210419003a0030b9900366400c80cc243210b0c8422641000b0a 0x20c20ab028603)) (.d 30 (.d 26 (.d 31 (.d 27 0x30320db028603 0x8cc8088cc42823320709080f8af0820af003646601e000f0b84840748cc41e12120423310480af8483544232bc21646600d0c90) (.d 21 0xb580a99041c9610419040cc800f000c2e641080c84220330919003e3210b19040a641000b0d 0x206882a41e3078684)) 0xc1c304141f40c0c2020ea0345028708) (.d 31 (.d 32 0x307cc0ef01883c50618407020c04309c709 (.d 33 0xc2ec821432103990834c803e2520332101320079904126402103309190846c842c64210e41028a8f 0x2d64084b08503210686401f4660421900606400f12c20925804001984864108c642160c842100185c961028b8f)) (.d 34 (.d 21 0x19003c640110c84100030b99041fc810619040ab580a80cc243210b0c8422641000b0c 0x20ab02a0c0603) (.d 33 0xc043039844502942640c18429018708 0x3208389610400061732041f5ac8106410832020c32040a320060033090c801f0c842c190845198108b8e)))))) (.d 33 (.d 35 0x1b184288303a5841096108a20c0424211b2042609709001c2e9610b190030c81028b0c (.d 36 0x909022bc01215e10415e1089a2811919901119903815f09000f0b95e10b2bc109abc1028c0c (.d 37 0x32109ad604a321040c84223201219040003309000c2e3210b0c8030321028b0b (.d 38 (.d 34 0x4664001908500030b8642080c84275ac8106400c006612190044190858321048b8b 0xc0450a14237021412303940a4131844e12870a) 0x242402c8102a5841096108a42408c810999040e09709001c2e9610b19004cf49010b0c)))) 0x24240864103a584109610899040490810b2042609709001c2e9610b190030c81028b0c))
  ⟨⟨⟨⟨⟨q0,q1⟩,⟨q2,q3⟩⟩,⟨⟨q4,q6⟩,⟨q7,⟨q9,q10⟩⟩⟩⟩,⟨⟨⟨q11,q12⟩,⟨q13,⟨q14,q15⟩⟩⟩,⟨⟨q16,q17⟩,⟨q18,⟨q19,q25⟩⟩⟩⟩⟩,⟨⟨⟨⟨q28,q32⟩,⟨q33,⟨q34,q35⟩⟩⟩,⟨⟨extra36,extra37⟩,⟨extra38,⟨extra39,extra40⟩⟩⟩⟩,⟨⟨⟨extra41,extra42⟩,⟨extra43,⟨extra44,extra45⟩⟩⟩,⟨⟨extra46,extra47⟩,⟨extra48,⟨extra49,extra50⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 125000000 in
private theorem treeHPayNo733 {i b v k r e w g a z u n D m t xx0 yn remG remU:ℤ}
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
 exact FastIntSum73.sumFalse
  (ProximityPrize.SubmissionBinaryLower.ContextRows73.Ybi i b v k r e w g a z u n D m t xx0 yn remG remU)
  (open ProximityPrize.SubmissionBinaryLower.ContextRows73 in (Yf (Yp (YN (YaI Xdf (Yac XcL Xbe)) (YP XaK (YC Xab X7))) (Yi (Yu XW Xht) (Yw Xaw (Yj Xbt XbA)))) (Yl (Ym (Yg Xbx (Yh Xbp XgO)) (Yk Xc9 (Yn Xar Xbb))) (Yr (Yo Xaj (Yq Xdc Xcl)) (Ys Xbq (Yt XaP XbK))))))
  (.d 15 (.d 16 0x321043200819102b210319105b2103833048030719100b2105529010a0b (.d 17 (.d 18 0x3008c0a208a4046090705 (.d 19 0x3e841000160e5be9022bfc819bde0261f42070fa007a5a582446641871720357f9054c8b (.d 20 0x60e0a00060e2580265ac80c3210386400f0c84108cc048640080b89 0x321040030712901321033210232103b20078320a3200932105b21054a0b))) (.d 21 (.d 19 0xfa104000b073aa10227110331d4098fa1038e2f05a23304836b0627110547d0088c0b (.d 13 (.d 22 (.d 20 0x1f4208435c0987d081c0dac187520102bee0a0fa005838bc1600160e4e200a8c8a 0x2584109f50567d40c46700919c0a0070725840e41d05812c188cd0202502a0960a0b0c) (.d 23 0x138c0888200d01c2098f238184b040e0c1e0c12c104039d800791c15258017000d070c8b 0x16ac08b58034096098c1e0619040e2ee05c64104190200183c15307058005070b8b)) 0x96104220c1604b0627d01a8cd0225840e09704a334009f50565802a007070b0b)) (.d 13 0x24201a9610219040a9610325802a64100825c12007070c80229610565840e961040b0c 0x1212035784088cc8155e006abc0154664020af82400f07089011578415af081d5e1040b8c)))) 0x190820c8408642053210319080cc801e6420703304801838c84026420ac49010a8c)
  ⟨⟨⟨⟨q0,⟨q2,q3⟩⟩,⟨q4,⟨q6,q9⟩⟩⟩,⟨⟨q10,⟨q20,q22⟩⟩,⟨q25,⟨q28,q29⟩⟩⟩⟩,⟨⟨⟨q30,⟨q31,q34⟩⟩,⟨extra36,⟨extra38,extra39⟩⟩⟩,⟨⟨extra40,⟨extra41,extra42⟩⟩,⟨extra43,⟨extra44,extra45⟩⟩⟩⟩⟩
  (by decide +kernel)

theorem HPayNo73 {j:ℕ} {i b v k r e w g a z u n D m t xx0 yn:ℤ}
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
 ·refine treeHPayNo730 (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
 ·refine treeHPayNo731 (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
 ·refine treeHPayNo732 (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
 ·refine treeHPayNo733 (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 18500000
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
open ProximityPrize.SubmissionBinaryLower.IntSum73
set_option maxRecDepth 22000
set_option maxHeartbeats 125000000 in
private theorem treeZ5PayYes730 {i b v k r e w g a z u n D m t xx0 yn remG remU H feeY remY remN remT remO:ℤ}
 (q0:0 ≤ i)
 (q1:0 ≤ i-b)
 (q2:0 ≤ b)
 (q3:0 ≤ v)
 (q4:0 ≤ 1-i-v)
 (q5:0 ≤ e)
 (q6:0 ≤ 1-e)
 (q7:0 ≤ r)
 (q8:0 ≤ k+i)
 (q9:0 ≤ 2*k-w-4*v+3*i-b)
 (q10:0 ≤ a)
 (q14:0 ≤ xx0)
 (q16:0 ≤ 1-yn)
 (q17:r ≤ t+2*xx0∧t+2*xx0 ≤ r)
 (q18:a+m ≤ 2*t+yn∧2*t+yn ≤ a+m)
 (q19:u ≤ z+k-r+w∧z+k-r+w ≤ u)
 (q20:0 ≤ D+remU)
 (q21:0 ≤ remU)
 (q22:0 ≤ 1-remU)
 (q23:0 ≤ k-a-2*g+2*w∨0 ≤ 2*k-r+2*w)
 (q24:0 ≤ g-1∨0 ≤ -g-1∨0 ≤ -r∨0 ≤ r-2∨0 ≤ -w∨0 ≤ w-2)
 (q25:g ≤ 0∧0 ≤ g)
 (q26:0 ≤ r+i-w)
 (q28:0 ≤ -v∨0 ≤ r-2)
 (q29:0 ≤ -v∨0 ≤ -w)
 (q31:0 ≤ D+k-r+w∨0 ≤ D-k+r-w)
 (q33:0 ≤ 15-remY)
 (q38:0 ≤ remT)
 (q39:0 ≤ 1-remT)
 (q40:0 ≤ feeY+8)
 (q41:0 ≤ remY-8∨0 ≤ feeY+4)
 (q42:0 ≤ remY-4∨0 ≤ feeY)
 (q44:0 ≤ -v∨0 ≤ k-1+2*w∨0 ≤ 2*k-2-r+2*w)
 (q45:0 ≤ -v∨0 ≤ 1-2*w-k∨0 ≤ 2*k-2-r+2*w)
 (q50:0 ≤ -1-(1294*i-1452*v+363*k+888*r-443*e-4*w-726*g+363*D-41*m+363*feeY))
 (extra51:0 ≤ (-16)-(e+u-z-remY)∨0 ≤ (e+u-z-remY)-(0))
 (extra52:0 ≤ (0)-(r-e)∨0 ≤ (r-e)-(2))
 (extra54:0 ≤ (-2)-(u-z-remU)∨0 ≤ (u-z-remU)-(0))
 (extra55:0 ≤ (12)-(remY-remT)∨0 ≤ (remY-remT)-(16))
 (extra56:0 ≤ (2)-(r-e)∨0 ≤ (r-e)-(4))
 (extra59:0 ≤ (-6)-(u-z-remU)∨0 ≤ (u-z-remU)-(-4))
 (extra60:0 ≤ (0)-(w)∨0 ≤ (w)-(1))
 (extra61:0 ≤ (0)-(v)∨0 ≤ (v)-(1))
 (extra63:0 ≤ (-1)-(w)∨0 ≤ (w)-(0))
 (extra64:0 ≤ (0)-(m-w)∨0 ≤ (m-w)-(2))
 (extra65:0 ≤ (0)-(t)∨0 ≤ (t)-(1))
 (extra66:0 ≤ (0)-(i)∨0 ≤ (i)-(1))
 (extra71:0 ≤ (0)-(k)∨0 ≤ (k)-(1))
 (extra74:0 ≤ (2)-(m-w)∨0 ≤ (m-w)-(4))
 (extra75:0 ≤ (-2)-(r-e)∨0 ≤ (r-e)-(0))
 (extra81:0 ≤ (0)-(yn)∨0 ≤ (yn)-(1))
 (extra85:0 ≤ (6)-(u-z-remU)∨0 ≤ (u-z-remU)-(8))
 (extra86:0 ≤ (0)-(e+u-z-remY)∨0 ≤ (e+u-z-remY)-(16))
 (extra87:0 ≤ (2)-(u-z-remU)∨0 ≤ (u-z-remU)-(4)):False:=by
 exact FastIntSum73.sumFalse
  (ProximityPrize.SubmissionBinaryLower.ContextRows73.Ybl i b v k r e w g a z u n D m t xx0 yn remG remU H feeY remY remN remT remO)
  (open ProximityPrize.SubmissionBinaryLower.ContextRows73 in (YA (Yg (Yp Xek (Yi (Yu Xab (Yv XaT Xbw)) (Yj Xho (Yf X0 XaH)))) (Yq (Yk (Yh XaR (Ym XaG XZ)) (Yl (Yn XaC (Yc Xet)) (Yo XaE XbT))) (Yt (Yr XeS (Ys Xbu Xby)) (Yy (Yx Xap XcG) (Yz Xbo (Yc (Yb Xa (Ya (.num 15) XK)))))))) (YQ (YH (YD (YB XbL (YE (Yc (Yb Xa (Ya Xc XI))) XgB)) (YF (Yc (Yd (Yb Xa (Ya XK XC)) (Yb Xa (Ye XD Xl)))) (YG (Yc (Yd (Yb Xa (Ya XK Xl)) XdD)) (Yc (Yd XX (Yd (Yb Xa (Ye (Ya Xd Xc) XY)) (Yb Xa (Ye (Ya (Ya XT Xi) Xg) XY)))))))) (YI (YJ (Yc (Yd XX (Yd (Yb Xa (Ya (Ya Xc XY) Xd)) (Yb Xa (Ye (Ya (Ya XT Xi) Xg) XY))))) (YK XgM (Yc (Yd (Yb Xa (Ya Xbf X9)) (Yb Xa (Ya X9 Xa)))))) (YM (YL XaQ (Yc (Yd (Yb Xa (Ya Xu Xai)) (Yb Xa (Ya Xai Xa))))) (YO (Yc (Yd (Yb Xa (Ya Xad XcY)) (Yb Xa (Ya XcY XO)))) Xdb)))) (YY (YT (YS (Yc (Yd (Yb Xa (Ya Xas Xai)) (Yb Xa (Ya Xai Xs)))) (YR Xbr Xaq)) (YV (YW (Yc (Yd (Yb Xa (Ya Xj Xq)) (Yb Xa (Ya Xq Xa)))) Xcj) (YX Xa7 Xaj))) (Y1 (YU Xc7 (Y0 (Yc (Yd (Yb Xa (Ya Xi X6)) (Yb Xa (Ya X6 Xl)))) Xav)) (Y2 (YZ Xck (Yc (Yd (Yb Xa (Ya XL Xai)) (Yb Xa (Ya Xai XC))))) (Y3 (Yc (Yd (Yb Xa (Ya Xa X9)) (Yb Xa (Ya X9 XO)))) (Yc (Yd (Yb Xa (Ya Xi Xai)) (Yb Xa (Ya Xai Xl)))))))))))
  (.d 31 (.d 35 (.d 19 (.d 38 (.d 39 0x530602d7092534118b590212e9051f810ae5341302d70ea53507d5750402d70801490580530700a506e5350e12960982d7028003111ee8138c13 (.d 40 0x33506c19b070c0104914f0315aa09819b060e2f0eadab091745051f7d07ce2f0817450086690588b9021f7c142345010ef90ac00b110c12 (.d 42 0xf68368830e85be0903dc188828555aa13ab760103dc142de8498990107b20b5a405407b8382c614169205220c2016383c007110b92 (.d 32 0x2102150602 (.d 32 (.d 43 0x2941b02983864c1196b2040b5c242d685464d0e0c9a0f99304c0298295750005ae1d052416029830c00159244200b5c0a16b840003110b93 (.d 33 0x210a150602 (.d 33 0x10423049c08e150c04a158706 0x3da0da20c24d0908ca1d0481ee0c44142ad09871a1307f4242603dc143970846681511061d0f641607b838a1d012b742b3ec40a441840007110b94))) 0xf706088309288e1182df0491050aa88f0e288f07e88e1300f70508830eac4b0096910203d90580f70701ed06ef290115aa101e2d028883080007110c14))))) 0x30db0d2130603) (.d 37 (.d 42 (.d 41 (.d 38 0x53050b5c24f6e11814c18f6f0e0b7852f6e133dbc1f0a506cb5c2014905814c1c5ad0a8b5c3abf902a87400b5815248826003110b13 Za) (.d 46 (.d 47 0x105e304a406214985c3010706 (.d 39 0x213a11b0d307e14a178606 0x204a2d708014c1c64413ad60540530600241f2d70e8524160530516b42a2df090b3c0aa1d0082941b2de17800c44a1d010b12)) (.d 38 0x1ed06c88308288e1180f707288f0e08830e80f706288e13288f07c2df0483d90580f70511050a82df011e2d0288830916910215aa098007112c4a170c14 Za))) (.d 32 0x2102150602 (.d 32 (.d 43 (.d 38 0x14a0d8b5c2432608c053070c9a1c2d640802983064c130c9a0f8b5c200a482c053050b5a150b5c3a16b8155750098002b55d404001888922100b94 0x30db0d2130603) (.d 33 0x210a150602 (.d 33 0x1042304b8547020c04a158706 (.d 24 0x1ed06c88309288e1180f707288f0d02df0480f706288f07c8830803d90580f70511050a88830e9e2d0296900c15aa1098990100071115bb008c13 (.d 38 0xa60a0b5c207b708c053061ede1c0b78307b7098f6f07c14a0d8b5c3a0a482c053070b5a150b5c245fc814b590212442155d404001889575008b94 Za))))) (.d 24 0x1ed06c88309288e1180f707288f0d02df0495bb0080f706288f07c8830803d90580f70511050a88830e9e2d0298990116900c15aa100007110c13 (.d 38 0xa60a0b5c207b708c053061ede1c0b7830aba804f6e131ede0f82941b16b8741490580a60e16b42a16b848bf902aaea022d6408491080003110b94 Za))))) 0x308a12a11b0d3028605)) (.d 23 (.d 49 0x218b03b030603 (.d 30 (.d 51 (.d 20 0x20a30a8602 (.d 20 0x90488830800f70711040a15bb0080f70608730780f70501ed06c8720f03d90588721192d41888830e95c30121e80b88830908830b0007110c13 (.d 20 0x20a219a0f211a18b090606 (.d 20 0x53050b5c200530716b42a73f00814c182d7078b5c3a0a506cb583c149058b584664d030b5c2473f012d602e6440a0b7c2c003110b13 (.d 20 (.d 48 0x5ad0a8b5c20a1d008b5c1e37a1999403c65011a718622d70e814860a1d012d602e651090cc028003110b0f 0x2d7090b5c20331050b7860a1d008cc41c5ad0a8b5c1e66106cb583c36618b304162d6118b5c3aa1d012d602e331060b9c0c003110b13) 0x14c142d708014c1c5ad0a814c182d70799340c0a506cb583c149058b58460fb000b5c246440a2d602e2d70ea48c2c003110b12))))) (.d 52 (.d 44 0x52160b5c205ad0a9bb4022d7078c840e2d70e8b5866376189bb404b580b8cc42c003110b0d 0x110d08830809790711050a9e3d0089790608730789790512f106c0101a000904a5e10588830e8882198a52189e450121e80b8882160007110c13) 0x90488830800f70711050a95bb0080f70608730780f70501ed06c8720f08721a03d90588830e88830912d41895c30121e80b88830b0007110c13)) (.d 53 (.d 20 0x20a30a8602 (.d 20 0x90488830800f70711040a15bb0080f70608730780f70501ed06c8720f83d90588721192d41888820f15c30121e80b88830908830b0007110c13 (.d 20 0x20a21aa0fa11a18b090606 (.d 20 0x53050b5c200530716b42a73f00814c182d7078b583c0a506cb583e149058b584664d030b5c2473f012d602e6440a0b7c2c003110b13 (.d 20 (.d 48 0x5ad0a8b5c20a1d008b5c1e37a1a99403e65011a718622d60f014860a1d012d602e651090cc028003110b0f 0x2d7090b5c20331050b7860a1d008cc41c5ad0a8b5c1e66106cb583e36618b304162d6118b583ca1d012d602e331060b9c0c003110b13) 0x14c142d708014c1c5ad0a814c182d70799340c0a506cb583e149058b58460fb000b5c246440a2d602e2d60f248c2c003110b12))))) (.d 52 (.d 44 0x52160b5c205ad0a9bb4022d7078c840e2d60f0b586a376189bb404b580b8cc42c003110b0d 0x110d08830809790711050a9e3d0089790608730789790512f106c0101a000904a5e10588820f08821a8a52189e450121e80b8882160007110c13) 0x90488830800f70711050a95bb0080f70608730780f70501ed06c8720f88721a03d90588820f08830912d41895c30121e80b88830b0007110c13)))) (.d 24 (.d 30 0x53050b5c20053071cfc04053060b5c1e5ad0a82941b2d60f0b5c3a149058b58462d70919340c2df0b1cfc02b580c19102e003110b13 0x53050b5c20053071cfc04053060b5c1e5ad0a82941b2d60f8b583c149058b58462d70919340c2df0b1cfc02b580c19102e003110b13) (.d 30 (.d 36 0x21230320b8603 0x14c1416b8415750100a60e014c1816b83c5ad0a85ac1e0b5c3a0a482c2d61185ae1202941b3260902de0c2aea012d640816b05c003110b93) (.d 36 0x21230320b8603 0x14c1416b8415750100a60e014c1816b83c5ad0a85ac1f0b583c0a482c2d61185ae1202941b3260902de0c2aea012d640816b05c003110b93))))) (.d 23 (.d 49 0x303218b038603 (.d 25 (.d 44 0x148582d60f8b5832321038dd8623310b2d602e6ed0016b42a003110b0a 0x909002420005010c94182d60f8014122ce0c8c941437618b24416325070b4858b480ba844005ad0a99241b003110b11) (.d 19 (.d 44 0x1485846f0404f8262d60f8b58320a5038dd862b580b96bc003310a84fc14003110b0c (.d 37 (.d 50 0xa506c2642b37707d80410322098dd84a2d60f8ddc0c3770901486414905814c1c2d60cad602e41d000dd414003110b11 (.d 45 0x2d60c9bc215906c1f50e8089c6098834250b583e1bb818a1d0088361233dc18cf60b4cf70716b017329058b5e828003110b91 (.d 48 0xa50096b06506c1f1ee0832409a0d094b583e6ee062d704a0d848c941d6f60209d0ad920c8dd86000622648168a91 0x5ad090de20e0a3c1018f04c5ad080b581f1bb40c28e854de106cde20c46ac04de082d6b00ba35601283c1400288864c180b91))) 0x10322d30816b42a005010b4c1e2d60f8b4858005048c9418c910599241b325070b484ab480ba84400376188c9414003110b12)) (.d 44 0x52160cc4102d60f8b58321e3038dd862b580b9bb4005ad0a84f826003110b0b 0x2e701073f05073f060e2e0f85a41602e7048e2e0c914e189cf9058e7d06c73f072d200ba9db001c5d0a8b4809800b110c10)))) (.d 19 (.d 32 0x530616b84014c1c5ac1f125049bb8199302ed9020149058528363841411c132d7093588012442a24a02003110a91 (.d 32 (.d 25 0xf70605bd0800f70708820f82df048a630315aa0b96910200f70501ed06c2c60c83d90585bd092c4b0011050a82df010007110c11 0x19b06019b070e2e0f888b04914f03114e0b969102019b05033506cb48100669058e2e0caf7f001c5d0a888b01000b110c10) 0x1ed06088284007b41c22081f05bd048a62818a2382e5a420401ed0501ec8360b18400f620b1105092c4a80088242a0b7a02000d110c91)) (.d 32 0x1ed0511050801ed0611040f85bd0494c503288e0bad201007b10583d906c1ed0702c6099105092b750022090a85bd01000d110c11 (.d 32 (.d 25 0xf70505bd0800f70608820f82df048a630315aa0b96910203d90581ed06c0f70702c60c85bd092c4b0011050a82df010007110c11 0x19b05019b060e2e0f888b04914f03114e0b969102066905833506c19b070b48100e2e0caf7f001c5d0a888b01000b110c10) 0x1ed05088284007b41822081f05bd048a62818a2382e5a420407b10581ec83607b41c058c201105092c4a80088242a0b7a02000d110c91)))))
  ⟨⟨⟨⟨⟨q0,⟨q1,q2⟩⟩,⟨q3,⟨q4,q5⟩⟩⟩,⟨⟨q6,⟨q7,q8⟩⟩,⟨⟨q9,q10⟩,⟨q14,q16⟩⟩⟩⟩,⟨⟨⟨q17,⟨q18,q19⟩⟩,⟨⟨q20,q21⟩,⟨q22,q23⟩⟩⟩,⟨⟨q24,⟨q25,q26⟩⟩,⟨⟨q28,q29⟩,⟨q31,q33⟩⟩⟩⟩⟩,⟨⟨⟨⟨q38,⟨q39,q40⟩⟩,⟨q41,⟨q42,q44⟩⟩⟩,⟨⟨q45,⟨q50,extra51⟩⟩,⟨⟨extra52,extra54⟩,⟨extra55,extra56⟩⟩⟩⟩,⟨⟨⟨extra59,⟨extra60,extra61⟩⟩,⟨⟨extra63,extra64⟩,⟨extra65,extra66⟩⟩⟩,⟨⟨extra71,⟨extra74,extra75⟩⟩,⟨⟨extra81,extra85⟩,⟨extra86,extra87⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 125000000 in
private theorem treeZ5PayYes731 {i b v k r e w g a z u n D m t xx0 yn remG remU H feeY remY remN remT remO:ℤ}
 (q0:0 ≤ i)
 (q2:0 ≤ b)
 (q4:0 ≤ 1-i-v)
 (q6:0 ≤ 1-e)
 (q9:0 ≤ 2*k-w-4*v+3*i-b)
 (q10:0 ≤ a)
 (q14:0 ≤ xx0)
 (q16:0 ≤ 1-yn)
 (q17:r ≤ t+2*xx0∧t+2*xx0 ≤ r)
 (q18:a+m ≤ 2*t+yn∧2*t+yn ≤ a+m)
 (q19:u ≤ z+k-r+w∧z+k-r+w ≤ u)
 (q20:0 ≤ D+remU)
 (q22:0 ≤ 1-remU)
 (q25:0 ≤ g-32)
 (q26:z ≤ 0∧0 ≤ z)
 (q28:0 ≤ r-g)
 (q42:0 ≤ feeY+8)
 (q46:0 ≤ H+xx0+1)
 (q47:0 ≤ D+u-z-a-2*g+w+r-4*xx0+e+yn∨0 ≤ D+u-g-H)
 (q50:0 ≤ -1-(1294*i-1452*v+363*k+888*r-443*e-4*w-726*g+363*D-41*m+363*feeY)):False:=by
 exact FastIntSum73.sumFalse
  (ProximityPrize.SubmissionBinaryLower.ContextRows73.Ybl i b v k r e w g a z u n D m t xx0 yn remG remU H feeY remY remN remT remO)
  (open ProximityPrize.SubmissionBinaryLower.ContextRows73 in (Yw (YC Xhq (Yu (Yp XW X0) (Yv XaH (Yi XaR XaG)))) (Ym (Yf (Yj XZ XaC) (Yg XaE (Yh (Yc (Yb Xa (Ya Xb X3))) Xak))) (Yn (Yk XbB XgB) (Yl XbX (Yo Xci XgM))))))
  (.d 18 0x29411249059014060e103849402249060b5c2038103014c1208e0903840a1250206f41a08f051b240464d07b5e400003098b12 0x1130305bd0582c6090a630182c70700f70382df0085bd0608830802c70880f70481ed0440f70282df02076d0682c70516910115ab07ac4b000007098c14)
  ⟨⟨⟨⟨q0,q2⟩,⟨q4,⟨q6,q9⟩⟩⟩,⟨⟨q10,q14⟩,⟨q16,⟨q17,q18⟩⟩⟩⟩,⟨⟨⟨q19,q20⟩,⟨q22,⟨q25,q26⟩⟩⟩,⟨⟨q28,q42⟩,⟨q46,⟨q47,q50⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 125000000 in
private theorem treeZ5PayYes732 {i b v k r e w g a z u n D m t xx0 yn remG remU H feeY remY remN remT remO:ℤ}
 (q0:0 ≤ i)
 (q1:0 ≤ i-b)
 (q2:0 ≤ b)
 (q4:0 ≤ 1-i-v)
 (q5:0 ≤ e)
 (q6:0 ≤ 1-e)
 (q7:0 ≤ r)
 (q9:0 ≤ 2*k-w-4*v+3*i-b)
 (q10:0 ≤ a)
 (q11:0 ≤ z)
 (q12:0 ≤ m+i)
 (q14:0 ≤ xx0)
 (q16:0 ≤ 1-yn)
 (q17:r ≤ t+2*xx0∧t+2*xx0 ≤ r)
 (q18:a+m ≤ 2*t+yn∧2*t+yn ≤ a+m)
 (q19:u ≤ z+k-r+w∧z+k-r+w ≤ u)
 (q25:0 ≤ g-32)
 (q26:z ≤ 0∧0 ≤ z)
 (q27:0 ≤ -v∨0 ≤ e-1)
 (q28:k ≤ r-w∧r-w ≤ k)
 (q29:0 ≤ r+i+D-g)
 (q31:0 ≤ n-a-2*g+w+r∨0 ≤ 2*n-2*g+r+i)
 (q32:u ≤ 0∧0 ≤ u)
 (q33:0 ≤ -v∨0 ≤ r-2)
 (q34:0 ≤ remY)
 (q35:0 ≤ 15-remY)
 (q36:0 ≤ remN)
 (q37:0 ≤ 15-remN)
 (q38:0 ≤ remO)
 (q39:0 ≤ 1-remO)
 (q40:0 ≤ remT)
 (q41:0 ≤ 1-remT)
 (q42:0 ≤ feeY+8)
 (q46:0 ≤ feeY-n-e+remN)
 (q47:0 ≤ 13-remN∨0 ≤ feeY-n-e+remN-12)
 (q48:0 ≤ D-n+remO)
 (q49:0 ≤ -remO∨0 ≤ n-1-D)
 (q51:0 ≤ H+xx0+1)
 (q52:0 ≤ D+u-z-a-2*g+w+r-4*xx0+e+yn∨0 ≤ D+u-g-H)
 (q55:0 ≤ -1-(1294*i-1452*v+363*k+888*r-443*e-4*w-726*g+363*D-41*m+363*feeY))
 (extra56:0 ≤ (-2)-(n-g-remO)∨0 ≤ (n-g-remO)-(0))
 (extra57:0 ≤ (-16)-(n+e-g-remN)∨0 ≤ (n+e-g-remN)-(0))
 (extra58:0 ≤ (-16)-(D+2*e-g)∨0 ≤ (D+2*e-g)-(0))
 (extra59:0 ≤ (-2)-(m-w)∨0 ≤ (m-w)-(0))
 (extra60:0 ≤ (-4)-(n-g-remO)∨0 ≤ (n-g-remO)-(-2))
 (extra61:0 ≤ (0)-(e+u-z-remY)∨0 ≤ (e+u-z-remY)-(16))
 (extra62:0 ≤ (0)-(remY-remT)∨0 ≤ (remY-remT)-(4))
 (extra63:0 ≤ (0)-(k-w)∨0 ≤ (k-w)-(1))
 (extra64:0 ≤ (0)-(i)∨0 ≤ (i)-(1))
 (extra67:0 ≤ (0)-(v)∨0 ≤ (v)-(1))
 (extra69:0 ≤ (6)-(r-e)∨0 ≤ (r-e)-(8))
 (extra72:0 ≤ (-16)-(e+u-z-remY)∨0 ≤ (e+u-z-remY)-(0))
 (extra73:0 ≤ (0)-(r-e)∨0 ≤ (r-e)-(2))
 (extra74:0 ≤ (-2)-(r-e)∨0 ≤ (r-e)-(0))
 (extra75:0 ≤ (0)-(m-w)∨0 ≤ (m-w)-(2)):False:=by
 exact FastIntSum73.sumFalse
  (ProximityPrize.SubmissionBinaryLower.ContextRows73.Ybl i b v k r e w g a z u n D m t xx0 yn remG remU H feeY remY remN remT remO)
  (open ProximityPrize.SubmissionBinaryLower.ContextRows73 in (YA (Yg (Yp Xfq (Yi Xfv (Yj Xei (Yf X0 XaH)))) (Yq (Yk (Yh XaR (Ym XaG XZ)) (Yl (Yn (Yc (Yb Xa (Ya Xb X3))) Xak) (Yo XaA Xbs))) (Yt (Yr XbY (Ys XfH Xcm)) (Yy (Yx Xap Xe1) (Yz (Yc (Yb Xa (Ya (.num 15) XK))) XdN))))) (YS (YJ (YD (YB (Yc (Yb Xa (Ya (.num 15) XE))) (YE Xcu (Yc (Yb Xa (Ya Xc X4))))) (YG (YF XbL (Yc (Yb Xa (Ya Xc XI)))) (YH XgB (Yc (Yb Xa (Ye (Ya (Ya XD XM) Xk) XE)))))) (YL (YK (Yc (Yd (Yb Xa (Ya Xfb XE)) (Yb Xa (Ya (Ye (Ya (Ya XD XM) Xk) XE) Xad)))) (YI (Yc (Yb Xa (Ye (Ya Xx XM) X4))) (Yc (Yd (Yb Xa (.neg X4)) (Yb Xa (Ya (Ya XM Xc) Xx)))))) (YO (YM XbX Xci) (YQ XgM (Yc (Yd (Yb Xa (Ya Xu Xhg)) (Yb Xa (Ya Xhg Xa)))))))) (YU (YW (YR (Yc (Yd (Yb Xa (Ya Xbf (Ya (Ya (Ye XM Xk) Xb) XE))) (Yb Xa (Ya (Ya (Ya (Ye XM Xk) Xb) XE) Xa)))) (YT (Yc (Yd (Yb Xa (Ya Xbf (Ya (Ye Xx XP) Xb))) (Yb Xa (Ya (Ya (Ye Xx XP) Xb) Xa)))) XdE)) (YX (YV (Yc (Yd (Yb Xa (Ya Xs Xhg)) (Yb Xa (Ya Xhg Xu)))) (Yc (Yd (Yb Xa (Ya Xa X9)) (Yb Xa (Ya X9 XO))))) (YY (Yc (Yd (Yb Xa (Ya Xa XcY)) (Yb Xa (Ya XcY Xl)))) (Yc (Yd (Yb Xa (Ya Xa Xaa)) (Yb Xa (Ya Xaa Xc))))))) (YZ (Y0 Xaj (Y1 Xaq (Yc (Yd (Yb Xa (Ya XL Xp)) (Yb Xa (Ya Xp XC)))))) (Y3 (Y2 (Yc (Yd (Yb Xa (Ya Xbf X9)) (Yb Xa (Ya X9 Xa)))) XaQ) (Y4 Xav Xcj)))))))
  (.d 21 0x66c184e984c6b3101c5e235d140060081c77d10866a0dd6a82a0cd8388b9018cd20b274c0a77c841745041c5e1d002c4e60080877d0d8b93 (.d 38 0x1ec8365b442c25e20c0b69010b6882417341f001a271105108a6281422082a0cee0601ed0708820982da40e220a104bc105888286c4bc41050be001671018c94 (.d 40 (.d 36 (.d 41 (.d 34 (.d 42 0xf70403d90b00f70602df0382c709d6a10022d311ba710208831081ed06d5aa0a80f70702df0103d91283d8131e281500071396910188821122d2120c14 (.d 18 (.d 44 0x22000f642c07b830b3414858e13da4024bcf0b179e1211062107b41bad50540f70705be020f644a1ec0982df03800e2703dc102550a93b6110b94 0x216214b0e3022110605) (.d 45 (.d 46 (.d 47 (.d 48 (.d 49 0x202f06681680cd830e7f85209361384d30103340b8b6e824066a0d8e2f10833487c90582a03360e019b04033484419a04c09a607066912800589c95c0620f8c2a482c110c96 (.d 50 0x432414904882a4304110686 0x8f07cfee1692a81503d90622c5010fee171d1c0907b106e209108fef0f91040a83d90722c5038f61088f601303d9040f6112a2f217a2081100191382f018b9fe190c16)) 0xf70403d81680f70622d21482c709d6a01803d8171b760901ed06c8831083d90f95aa0a80f70702df0103d90883d81302df0383d91280071396910184aa152b54110c16) (.d 48 (.d 50 0x432414904882a4304110686 0x3da0807b01680f68302550540b1a13d5cf0103d80b850682407b20d91051083d887c22082a03da0e05bd0383d88441ec04c5a420307b112a80980400344e22082222d2190c96) 0xa50405202d029418c900a42cf09f704300a405ca1c04814906cb5a210a443e7b30540a50705bc2f0a442214809829112800a275ac40618e0a9ecc110b95)) (.d 51 0x30b619b0ca093088605 0xf704179e199b770780f70622d214979f0f16a10018b109979e1708831081ed06d5aa0a80f70702df0103d90883d81302df0383d91280071396910184aa152b54110c16)) 0xf704179f049b770b179e1680f70622d21482c709d6a100179f0c08831081ed06d5aa0a80f70702df0103d91283d81302df0380071396910184aa152b54110c15))) 0xf70408830d80f70603d90b02c709d6a1001e281400071388821101ed06d5aa0a81e10282df0103d91283d81302df0380f70716910184ab11a2d2120c14) 0xf70403d90b00f70602df0102c709ca6302a6aa1400071388831081ed06d5aa0a80f70716a10003d91283d81302df0388821496910184ab11ab54120c14) (.d 41 (.d 34 (.d 42 0xb790126aa42ce9c10209aac1026ab0602de40e0b1909c8b4c1426ab0708824425a4101844102a9aa8130882044001913935541b9aa9129f54c0078a0150d13 0x302a15214a122110605) (.d 43 (.d 42 0x6fe412ddc90b000944e330d0d86fe41f30750616ee0542e29018c1d4103075070cc30446d9b0509e0c0ec1d0130cc304842ea15983a41bc1d11289e0c04ac31020d14 0x6fe412ddc90b000944edf3d0d86fe41f3075060b8a4063075040c1d41c330c111b66c14278303b07404cdf3c1210ba856507815183a41bc1d11289e0c04ac30148d14) (.d 18 (.d 42 0xcc4106608580031386620c27a85416b84e3f61405bc2b0b58441988383660a96b01233004c99a8102d70d8cc20db3044a35b8003f70e8b93 0x440207b216000713807b830e9c052058e1382df03807b82022084401ee0e15aa0a8b480480f604c2f3c2442f30d80f68360f644a05de021c48150c93) 0x198820cc10b0006270cc4186f00a42d709c5bc2b0b58441988383660a96b20333004c4f50910b70d8cc20db3044a907800d40090b92))) (.d 52 0x9560a088242c05bc81c088304011060c02c64272d2080d58fc14000322708824424459814ac7e0a844102602de40411040a45f2a1a0220a0d888244a044183958fd0e8d94 0x12ac140b7901088242c0b79038220c1008830602c6427110506c8f305000191388824420883072b1fc00220813169040645d41488f3434220912935506823cd0e8d14))) (.d 41 0x30e30da14b022140605 (.d 18 (.d 53 0x303302a1a8603 (.d 54 0x290d8b5c282b6061110100189cb5c426ec357180908881d05c005ac290b709ca8c 0x5010c94182d6140b5c46325040b486c003138b5c4264906cc941c3761ab24416b480900140ea11000b58522cf09cb11)) (.d 53 0x302a1ab030603 (.d 23 0x3dc10add8002c707858e1103dc1816f80888311ad20170b7c0e4418841ed06c1ee0e0b1c2d1ec82c88214969012001c4e4410a15aa1a8b93 0xf7042c4b0002c70782c70880f70602df010883118a630282df0388831081ed06c0f70702c70b43d90588821496910180071388821415aa0b8c13)))))))
  ⟨⟨⟨⟨⟨q0,⟨q1,q2⟩⟩,⟨q4,⟨q5,q6⟩⟩⟩,⟨⟨q7,⟨q9,q10⟩⟩,⟨⟨q11,q12⟩,⟨q14,q16⟩⟩⟩⟩,⟨⟨⟨q17,⟨q18,q19⟩⟩,⟨⟨q25,q26⟩,⟨q27,q28⟩⟩⟩,⟨⟨q29,⟨q31,q32⟩⟩,⟨⟨q33,q34⟩,⟨q35,q36⟩⟩⟩⟩⟩,⟨⟨⟨⟨q37,⟨q38,q39⟩⟩,⟨⟨q40,q41⟩,⟨q42,q46⟩⟩⟩,⟨⟨q47,⟨q48,q49⟩⟩,⟨⟨q51,q52⟩,⟨q55,extra56⟩⟩⟩⟩,⟨⟨⟨extra57,⟨extra58,extra59⟩⟩,⟨⟨extra60,extra61⟩,⟨extra62,extra63⟩⟩⟩,⟨⟨extra64,⟨extra67,extra69⟩⟩,⟨⟨extra72,extra73⟩,⟨extra74,extra75⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 125000000 in
private theorem treeZ5PayYes733 {i b v k r e w g a z u n D m t xx0 yn remG remU H feeY remY remN remT remO:ℤ}
 (q0:0 ≤ i)
 (q1:0 ≤ i-b)
 (q2:0 ≤ b)
 (q3:0 ≤ v)
 (q4:0 ≤ 1-i-v)
 (q5:0 ≤ e)
 (q6:0 ≤ 1-e)
 (q9:0 ≤ 2*k-w-4*v+3*i-b)
 (q10:0 ≤ a)
 (q11:0 ≤ z)
 (q12:0 ≤ m+i)
 (q14:0 ≤ xx0)
 (q15:0 ≤ yn)
 (q16:0 ≤ 1-yn)
 (q17:r ≤ t+2*xx0∧t+2*xx0 ≤ r)
 (q18:a+m ≤ 2*t+yn∧2*t+yn ≤ a+m)
 (q19:u ≤ z+k-r+w∧z+k-r+w ≤ u)
 (q20:0 ≤ D+remU)
 (q22:0 ≤ 1-remU)
 (q25:0 ≤ g-32)
 (q26:z ≤ 0∧0 ≤ z)
 (q27:0 ≤ -v∨0 ≤ e-1)
 (q28:w ≤ 2*g+a-r∧2*g+a-r ≤ w)
 (q29:0 ≤ 2*r+i-4*v-w)
 (q30:0 ≤ 4*g+4*r-2*e+5*i+2-5*w)
 (q31:0 ≤ -v∨0 ≤ a-1)
 (q32:0 ≤ -v∨0 ≤ 1-a)
 (q34:0 ≤ 15-remY)
 (q39:0 ≤ remT)
 (q40:0 ≤ 1-remT)
 (q41:0 ≤ feeY+8)
 (q42:0 ≤ remY-8∨0 ≤ feeY+4)
 (q45:0 ≤ H+xx0+1)
 (q47:0 ≤ z+a+2*g-w-r+4*xx0-e-yn-D-u∨0 ≤ z+a+g-w-r+4*xx0-e-yn-H)
 (q48:0 ≤ H+g-D-u∨0 ≤ H-g-z-a+w+r-4*xx0+e+yn)
 (q49:0 ≤ -1-(1294*i-1452*v+363*k+888*r-443*e-4*w-726*g+363*D-41*m+363*feeY))
 (extra50:0 ≤ (-2)-(3*(r-e)-2*g)∨0 ≤ (3*(r-e)-2*g)-(0))
 (extra51:0 ≤ (-4)-(3*(e+u-remT)-4*g)∨0 ≤ (3*(e+u-remT)-4*g)-(0))
 (extra52:0 ≤ (0)-(e+u-z-g-remY)∨0 ≤ (e+u-z-g-remY)-(16))
 (extra53:0 ≤ (0)-(i)∨0 ≤ (i)-(1))
 (extra54:0 ≤ (0)-(r-k)∨0 ≤ (r-k)-(1))
 (extra55:0 ≤ (0)-(3*(e+u-remT)-4*g)∨0 ≤ (3*(e+u-remT)-4*g)-(4))
 (extra56:0 ≤ (0)-(e)∨0 ≤ (e)-(1))
 (extra57:0 ≤ (-4)-(3*(r-e)-2*g)∨0 ≤ (3*(r-e)-2*g)-(-2))
 (extra58:0 ≤ (0)-(remT)∨0 ≤ (remT)-(1))
 (extra59:0 ≤ (0)-(a)∨0 ≤ (a)-(1))
 (extra60:0 ≤ (-1)-(r-k)∨0 ≤ (r-k)-(0))
 (extra62:0 ≤ (0)-(t)∨0 ≤ (t)-(1))
 (extra63:0 ≤ (8)-(remY-remT)∨0 ≤ (remY-remT)-(12))
 (extra64:0 ≤ (-16)-(e+u-z-g-remY)∨0 ≤ (e+u-z-g-remY)-(0))
 (extra67:0 ≤ (-8)-(3*(e+u-remT)-4*g)∨0 ≤ (3*(e+u-remT)-4*g)-(-4))
 (extra68:0 ≤ (0)-(2*k-w)∨0 ≤ (2*k-w)-(1))
 (extra69:0 ≤ (0)-(3*(r-e)-2*g)∨0 ≤ (3*(r-e)-2*g)-(2))
 (extra70:0 ≤ (-1)-(H)∨0 ≤ (H)-(0))
 (extra71:0 ≤ (-2)-(H)∨0 ≤ (H)-(0))
 (extra72:0 ≤ (2)-(3*(r-e)-2*g)∨0 ≤ (3*(r-e)-2*g)-(4))
 (extra73:0 ≤ (-1)-(2*k-w)∨0 ≤ (2*k-w)-(0))
 (extra74:0 ≤ (7)-(xx0)∨0 ≤ (xx0)-(8))
 (extra75:0 ≤ xx0-8∨0 ≤ 6-xx0∨0 ≤ xx0-g∨0 ≤ -H-xx0-1)
 (extra76:0 ≤ (-8)-(H)∨0 ≤ (H)-(-6))
 (extra77:0 ≤ (32)-(g)∨0 ≤ (g)-(64))
 (extra78:0 ≤ (1)-(r-k)∨0 ≤ (r-k)-(2))
 (extra81:0 ≤ (0)-(v)∨0 ≤ (v)-(1))
 (extra82:0 ≤ (-4)-(H)∨0 ≤ (H)-(-2))
 (extra83:0 ≤ (6)-(t)∨0 ≤ (t)-(7))
 (extra84:0 ≤ (-2)-(r-k)∨0 ≤ (r-k)-(-1))
 (extra85:0 ≤ (4)-(3*(e+u-remT)-4*g)∨0 ≤ (3*(e+u-remT)-4*g)-(8))
 (extra86:0 ≤ (12)-(remY-remT)∨0 ≤ (remY-remT)-(16)):False:=by
 exact FastIntSum73.sumFalse
  (ProximityPrize.SubmissionBinaryLower.ContextRows73.Ybl i b v k r e w g a z u n D m t xx0 yn remG remU H feeY remY remN remT remO)
  (open ProximityPrize.SubmissionBinaryLower.ContextRows73 in (YJ (Yn (Yv (YP Xfp (Yp Xfs (Yu Xab X7))) (Yf (Yw (Yi XW Xaf) (Yj Xa8 X0)) (Yh (Yg Xa2 XaH) (Ym XaR (Yk XaG XZ))))) (Yy (Yr (Yo (Yl XaC XaE) (Yq (Yc (Yb Xa (Ya Xb X3))) Xak)) (Yt (Ys XaA Xbt) (Yx XbA Xbx))) (YE (YA (Yz Xbp XbU) (YB (Yc (Yb Xa (Ya (.num 15) XK))) XbL)) (YF (YD (Yc (Yb Xa (Ya Xc XI))) XgB) (YG (Yc (Yd (Yb Xa (Ya XK XC)) (Yb Xa (Ye XD Xl)))) (YH XbX Xde)))))) (YZ (YR (YM (YI (YK Xdd XgM) (YL Xez (Yc (Yd (Yb Xa (Ya Xs XcT)) (Yb Xa (Ya XcT Xa)))))) (YQ (YO (Yc (Yd (Yb Xa (Ya Xa Xhd)) (Yb Xa (Ya Xhd XO)))) Xaj) (YS Xbq (Yc (Yd (Yb Xa (Ya Xa XcT)) (Yb Xa (Ya XcT Xl))))))) (YX (YW (YT Xar XeC) (YV (Yc (Yd (Yb Xa (Ya Xa XI)) (Yb Xa (Ya XI Xc)))) Xbd)) (YU (YY XbK Xa7) (Y0 (Yc (Yd (Yb Xa (Ya XC XcY)) (Yb Xa (Ya XcY Xad)))) (Y1 (Yc (Yd (Yb Xa (Ya Xbf Xhd)) (Yb Xa (Ya Xhd Xa)))) (Yc (Yd (Yb Xa (Ya XV XcT)) (Yb Xa (Ya XcT Xs))))))))) (Yaa (Y7 (Y3 (Y2 XaP XeF) (Y4 XcI Xc6)) (Y6 (Y8 XeO Xbb) (Y9 (Yc (Yd (Yb Xa (Ya Xat Xf)) (Yb Xa (Ya Xf XC)))) (Yc (Yd (Yb Xa (Ya Xf XC)) (Yd (Yb Xa (Ya XL Xf)) Xeg)))))) (Yad (Yab (Y5 (Yc (Yd (Yb Xa (Ya XV Xm)) (Yb Xa (Ya Xm Xas)))) (Yc (Yd (Yb Xa (Ya X3 Xb)) (Yb Xa (Ya Xb XaI))))) (Yae Xc9 Xaq)) (Yah (Yaf (Yc (Yd (Yb Xa (Ya Xs Xm)) (Yb Xa (Ya Xm Xu)))) (Yc (Yd (Yb Xa (Ya XL Xv)) (Yb Xa (Ya Xv Xat))))) (Yag XdF (Yai (Yc (Yd (Yb Xa (Ya Xl XcT)) (Yb Xa (Ya XcT XC)))) (Yc (Yd (Yb Xa (Ya Xad XcY)) (Yb Xa (Ya XcY XO))))))))))))
  (.d 34 (.d 31 (.d 36 (.d 37 (.d 39 0x24274c0c381d3041a10904a5090d049a1d1c04985b901878c (.d 33 0x26741d5eb211167503120081d1734103aee108838128d1481062a4125eb21204cf078c54874133842181213001f11920080917342d55161e45cc138c93 0x4ce83abd64222cea0604ce11120081d1734103aee108838128d1481062a4125eb21204cf078c54874133842181213001f11920080917342d55161e45cc138c94)) (.d 40 (.d 33 (.d 41 (.d 42 0x26741d2f5908b0b4054a0c9040133c2104ce108ff20482f58140133c1e2a8b0f0bd64240c09098007c462a8b0ba83242d15d30c0d10 (.d 25 (.d 43 0x8830f1f4b08ad910756c90788830bb5fb0416c90856c810957c159f4a141f4b09026909800711b5fb0b55d305340f030c10 (.d 44 0x1ed074979089a88161c5d041b7f0848d81488830f22080ca4001400f70789790900f6108269098007119c5d0b5a890a511c151e55000c12 (.d 45 0x1ed074979088c001589790a09781608830f22080c80f70789790907a41680f61087a50b026909800711888308032812911c151e55000c12 0x3875c21424214b0b5850e14f0b4688))) 0x3875832e10a149091850e16f0a4688)) (.d 25 (.d 46 0x9503125108939d0749cf07a2080c93850408d90509ce1092501712510902690980071193850b48830f09cf08557d000c10 0x8830f3a8d0a25d508baa5075d5307a2080c94b8173a8d0e1d52109384149d3b0825d509026909800711a79d031c5d0501f9000c11) 0x8830f1f4b0a1f4b08ad910756c90788830b96b00c9f4b0e16c8108a6e148883081f4b0902690980071196b10b740f0315d3050b0e120c12)) (.d 41 (.d 42 0x99d074bd6422c2d0150133844a0c9040133c2104ce108ff20482f58140133c1e2a8b0f0bd64240c09098007c462a8b0ba83242d15d30c0d11 (.d 25 (.d 43 0x8830f1f4b08ad910756c90796c81108830bb5fb0416c90856c810957c159f4a141f4b09026909800711b5fb0b55d305340f030c11 (.d 44 0x1ed0749790880f6111a88161c5d041b7f0848d81488830f22080ca4001400f70789790900f6108269098007119c5d0b5a890a511c151e55000c13 (.d 45 0x1ed0749790880f6110c001589790a09781608830f22080c80f70789790907a41680f61087a50b026909800711888308032812911c151e55000c13 0x3875c21424214b0b5850e14f0b4688))) 0x3875832e10a149091850e16f0a4688)) (.d 25 (.d 46 0x9503125108939d0749cf0789ce1122080c93850408d90509ce1092501712510902690980071193850b48830f09cf08557d000c11 0x8830f3a8d0a25d508baa5075d53079d521122080c94b8173a8d0e1d52109384149d3b0825d509026909800711a79d031c5d0501f9000c12) 0x8830f1f4b0a1f4b08ad910756c90796c81108830b96b00c9f4b0e16c8108a6e148883081f4b0902690980071196b10b740f0315d3050b0e120c13))) (.d 33 0x1ed074f342897908b4e40ca1d03a0941097909220c3ce8c140f34380f7078b5c200f61089a42600711a874048250b45104a669018b13 0x7b41d3cd0a25e422d390303d844a1d03a0941097909220c3ce8c140f34380f7078b5c200f61089a42600711a874048250b45104a669018b14))) (.d 25 (.d 38 (.d 37 (.d 33 0x5c5075c6908a1a80c911d039c690408b308477c1201f01285d1049c690902e30785d10e82e210873909801311911d011c690b59870f27a9000c13 0x5c5075c6908a1a80c82e211111d039c690408b308477c1201f01285d1049c690902e30785d10e82e210873909801311911d011c690b59870f27a9000c14) (.d 47 (.d 48 0x618385184c4253098685 (.d 49 0xe1b70a38718624253098686 0x1b90113401896b10893410e02910b16b10f0fa41213401805201796b10902910780030c17280c8291068011119341080f2f0b81b903bc81000c13)) (.d 33 0x17183c6d5428553a112a9d090daa8701e940e0f4a0211161086e609024704a1c6a0c1c6817a3c406488b41d0e7213001311851f84038d42d330e1e4411000c94 0x2e3078daa850aa7422553a121b550e088b0881e940e0f4a0211161086e609024704a1c6a0c1c6817a3c406488b41d0e7213001311851f84038d42d330e1e4411000c95))) 0x4790b51050896700c85230386c10806c013092c1206c00f86650411050901ed0786470b87b10581ed06800d1185230103d90751050f26fd000c13) (.d 33 0x1ed0765e42286b0312f40ea560c83dc210561225e4240f7078f1c2e0f61089a4260071192f404a570b620c3cc5b000b11 0x7b41d97908a1ac0c0f61112f40ea560c83dc210561225e4240f7078f1c2e0f61089a4260071192f404a570b620c3cc5b000b12))) (.d 33 0x5c5075c69089b99030e3503a0b10402e30840570c1c690902e3078b530b82e2108739098013118e350120b10b59860fa361000c11 0x5c5075c69089b990302e2110e3503a0b10402e30840570c1c690902e3078b530b82e2108739098013118e350120b10b59860fa361000c12)) (.d 31 (.d 41 (.d 38 (.d 36 (.d 43 (.d 44 0xc161303070393040d08441493020a158d048701130b6b01880c (.d 37 0xd0e9303070393040d08441293020a158d048701130b6b01880c (.d 40 0x3875c10e10a1490adc29c2870b4688 0x38113030c281c28385c616082b084a3841f01878a))) (.d 37 (.d 44 (.d 33 0x17141d38d21127a903017183c79540e88220823230845600943a3048330e1e2041048e348480b88420e72130013118f2a80910442d40802c1339018c93 (.d 48 0x1718347f9f08839aa0eaeb040c073583c97a503aa8a2082beac2101ec094a42213091782402e24403fcf878a422180ff3e1202e2042298f84c005b1192f4a02545bc2d57d50b06019018d96 (.d 49 0x2e3068ff3e11073541d5d608180e6b0792f4a07551441057d5842afaa18891782402e24283fcf8780b89100ff3e1202e20422b7b84c005b1192f4a02545bc2d57d586c6019018d95 0x1718347f9f08839aa0eaeb040c073583c97a503aa8a2082beac212b7b094553818091782402e24403fcf878f95b048ff3e1202e20422a9c0c4005b1192f4a02545bc2d57d50b06019018d96))) (.d 39 0x1a1d4c0c381d3041a10c84e2094a121a091c04985b901878c (.d 42 0x30218543042c062120c2d30b8707 (.d 33 0x1ed0752f2113c640825e81c6910401ee10907056f9c09c8830f01ee0f25e42407b08426909800e2312f40434885a2e8150b91 (.d 50 0x13020a120d0e870393040d08530304192b018701130b4d04880c (.d 45 0x2983438bc22066a0eb8b90207bb85038bc2009743214001587170b1ad104e0292200e2f0f00cd83c38bc240290210d0f0b019484c002c4619782d1dcc150c94 0x2941a38ba110669075c5c8100a44281c5e07106f0b482f0adcd184e0522201c5d0f019a83c717424052021111216832884c0054461c5e02110e150c93)))))) (.d 39 (.d 40 (.d 42 0xc306122c10e15284eb0b4706 (.d 44 0x1091c10e10e1410a5c12e16e160688 (.d 51 0xe1d1c2190a0214a42a1c2930cc4158788 (.d 45 (.d 46 0x1091c10e10e1710a5c29e16f0e8688 0x30b9c28e16616b0b084ae102158688) 0xd0e9a10c85a30cca121a14cc0c985a4148789)))) 0x41408483038c10703184e3010c2d9018709) (.d 33 0x1ed0749790883281280f70789790a05d01589790e28b01388830f04030b89790900f61092010202690980071188830800bb0c0c11 (.d 42 0xa60d38bc22f1a0a84ba1283360f0cd41d7bb851749019c5e1c7a304e0a4880e2f0f28021738bc240a408474504065213002c467178406f30b4b94 0x2e30687f9f088263501011121280e6b07802e30b01cd50743ebf0a0745415833370e2b9f81380b891007f9f0f099901507f9f0900b8810965a90201c69098005b11833370802635038e15))))) (.d 50 (.d 52 (.d 39 0x1a1d4c0c381d3041a109064909ca1a1a091c04985b901878c (.d 33 0x17141d38d21121a902017183c44740e38d20808b30840f80c925404e330e1e05d1048e348480b88420e7213001311888e80871a42d0ba21d077c120c93 0x2e3068ff3e11073541d4c748100e6b078b2ca0726644101995842110e192a7502702e24403fcf87827a3048ff3e1202e20420e3484c005b118b2ca0225abc2d19958741f04120d95)) (.d 25 (.d 33 0x5c5075c6908a1a80c82e307911d039c690408b30841f01927a90019870f05d1049c690902e210873909801311911d011c690b45d10e877c1a0c13 (.d 53 (.d 54 (.d 42 (.d 56 (.d 39 0x6138c0e21c24063010705 0x2941ae2e8442910a066a0f71740e889820e2e1c05222071743c33483b0041385202119442600a88dc5d0120de16c43c0ae2e84905e1a0b93) (.d 55 (.d 57 (.d 58 0x21d21c8602 (.d 58 0xd0e898301c2826200419098203421143712108984c942db43a061c088d (.d 58 0x21d309a1c8603 (.d 59 (.d 60 0x121e2d0ec10642422130406843244014371f0a468744c1a482a061c088d 0x1ed06954542207b10e80a4064099d078b98c0e65710401ec42104001a154543c4c741504ce41d7d710081ec04212f01e000f446abd30118e142d26b30b81ec4405515090d15) 0x6690741c5d08aa4d81d0ac6b0a0a937060762b0401c5d0f037a21b8ac6a1080e8d0c00335078b02b09800151181c5d0b91f610b41c5d09351421d80e2e1c0e12)))) 0xa50756b8441806c1e4320601116b81d7dc105ae10ad70f1640e466c0266e095450b42983cb5c3a00623471010598342e86e65c2a2d7090a95) 0x2941a38ba1102910a019a83c38bc0e2226083a8f00814888071743c0cd20e9c5d090148084194426002a2348bd01083785a443c0a717019105e1b8c93)) (.d 49 0x2e3069fe7c221cd50742e2428596503a664410332b084ccac36332a18aeb04000b89101fe7c3c0e6b079fe7c240b88108b5dc26005b11965940496af0b663a0321f041a0d15 (.d 45 0x4b7010e2e84419a41d05221404b70389788404bc0625aec2a12f00fab7b8000a444038ba1e0335078e2e8480a404217f61600a506800a88c2d585abd301920261a0c95 0xa5069c5d0886690742910a0e2f03906f0b510e153a8f000291101c5d0f0335079c5d090290109112168651098015118e2f0138b80c905e1a0c13))) 0x21b21a8602) 0x3d86a8830887b41d9f00c83dc1e60703a9bc1038b0844b864c4300220c3c29504a20c240f610885c2600711981c04a6f0b4e2c3a1f61a0b14)) (.d 33 0x26741d5eb211167503026783c90040e8b98191d7708441c0c917340055161e18a90497ac848133842181213001f11920080917342d34520418a90e8c93 (.d 61 (.d 21 0xf706954584426741d3e083d04cf078ee681d48d0326026109006191f208000f644055161e2c3b0495458480f604212f213001f118ee680944fc2d65f01530130e8c95 0x2983438bc22066a0ebc001e80cd83cbd10325ba6108f461935a28000524401c5e1e2c8b048717848052042065213000b118ee6054bbcc2d7172042dd30e8c94) 0x53069c5e110cd41d65f81819b079c5e074ba0321a484211819100600052440717878201049c5e1205204219484c00b119c5e024a5c2d5730f43490e8b95)))) (.d 42 (.d 37 (.d 52 (.d 44 (.d 33 0x17141d38d21127a815017183c79540e88220823230845600943a3068330e1e2041048e348480b88420e72130013118f2a80910442d40802c1339018c93 (.d 39 0x24274854381d3041a10904a50d0d048e024c2d60b1901878c 0x2e3068ff3e11073541d0f820900e6b078b2ca0726644101995842110e12931d20402e24403fcf87827a3048ff3e1202e20420e3484c005b118b2ca0225abc2d19950b153a8138d95)) (.d 40 0x3875c10e10a12b0a0868e0970b4688 (.d 33 0xb8a0e9c690893d40a80b8c1e3caa0708241211e88508f405888202819870f05f80c871a42405c421073909800988c79540441de101339018c92 0x2e3068ff3e11073541d5d600a80e6b0792f4a070a2d0485817850a4a6162a8a02802e24403fcf87836e2190ff3e1202e204201718581c6909800b62325e940452538406019018d95))) (.d 21 (.d 33 0xb8a0e9c690882300c80b8c1e0f4a0747880a851f84071a40a2e88340d210e2208804661c3c38d21202e210839c84c004c46976a020d210a0c92 (.d 45 (.d 40 0xf7068aa2c22099d07405c86404cf07898d050aa280a8115c205965028bd106804570e25e940203d9100aa2c3c2a8b0900f604200f70b025e426001f11a5e9404082f0a0d15 0x30a0864c2d70810d1c38e1670a0688) (.d 40 0xf706954584426741d58760904cf078ee681d44fc2d55161e301308580987440184a7c820103d9100f820a0cbe02a07b02152341684bc84c007c46b81a022a8b090c95 0x53069c5e110cd41d10082419b079c5e074a5c2d7178783490846921d04604a40180414910197c2a2b98500a40852e816865213002c46b18808e2f090b95))) 0x21520a8602)) (.d 48 0x618109584ce143098685 (.d 49 0xe14212b871862e1b3098686 (.d 60 0x21e3853862c302148685 0xe14212b87184ce1b21e0686)))) (.d 25 (.d 45 (.d 51 0x6198832485a6840a121a1c4c2c68512150789 (.d 37 (.d 52 (.d 44 0xc1626061866982041294344c2d6842d048789 (.d 33 0x1ed0749790883281900f70787a41688830822080c8c00120978161e550008830f09790900f61082690980071187a50b09790a111c150c12 (.d 40 0x3dc1a2a8b08826741d0172190133c1e2634140115c20aa280c8bd104804561625e940003d9100aa2c3c2a8b0900f60420979098007c4600f70b020bc285964150d14 0x30a0864c2d7081091858e1670a0688))) (.d 33 0x1ed074328190979088c001a00f70787a41689790a22080c9e550008830f09790900f61088830802690980071187a50b111c1509790e0c12 0x530684ba190e2f0883350754001a019b078cbc168f770a38b80cb28d000149100e2f0f0e2f090148108e2f08032909800b118d0f0b1dcc150e2f0e0c14)) (.d 33 0x1ed0749790883281280f70787a41688830822080c8c001209790e1e550008830f09790900f61082690980071187a50b09790a111c150c12 0x53068e2f0883350744ba12819b078cbc168e2f0838b80c9400120e2f0e328d000149100e2f0f0e2f09014810832909800b118d0f0b0f770a1dcc150c14))) (.d 33 0x1ed0752f21103dc1e25e81c6910b41ee1090704878c0650210011061e25e42407b0846901684d213001c4625e8082e8150b91 (.d 37 (.d 52 (.d 56 (.d 39 0x6138c0e9018c0421c0705 0x2941ae2e844669074522200cd41ee2e81d06f0b621c2a717424148851c5d0f20bc2440104e148085112168ca213005446e2e808e2e1c0b93) 0x61c1a094c2d6842d0e88254c0c90b4a1a0789) 0x2941a38ba1106690741488800cd41e1c5e07106f0b48870a87174240522141c5d0f082f0d0ea3c02052021111216832884c005446917a0238b80c8c93) (.d 48 0x70a30c184c4253098685 (.d 49 0xe1470db0c484ae1c3098686 0xa5068e2e84419a41d20c209033507871781c41bc2d717019105e121d478041940520522201c5d0f09780c071742405202111121689780c4005446917a02110e150c95))))) (.d 51 (.d 33 0x1ed0765e4220f707a20c0e6900c83dc2141c120f18664cf00220c3c9790903d84226909801c46883011a442d2e8150b11 (.d 37 (.d 52 (.d 56 (.d 39 0x6138c0e21c24063010705 0x2941ae2e844669074522200cd41ee2e81d1120cb8ba1238b870148851c5d0f20bc2440104e14808465109802a2371740483785b10e150b93) 0x61c1a094832684241294344c0c985ad0e8789) 0x7b41aaa2a1113390743d888026741eca320733360caa8a848ea38660f621455150f188d0d10044060f602112f109801e88d946404629616b32a150c93) (.d 48 0x70a30c184c4253098685 (.d 49 0xe1470db0c484ae1c3098686 0x1ed06aa8a8444ce41d624209099d07b28c81cccd83262342455150909780a4ea38660f622055150f1c680c10044060f602138d018801e88d946404629616b32a150c95)))) (.d 52 (.d 40 (.d 62 (.d 33 0x1ed0749790880f70781d40c80f708511c1508d8121e550008830f09790900f610826909800711a2081f01d50b4978140c10 0x53068e2f0881490a033507419b0781720c9dcc150f4612328d000149100e2f0f0e2f09014810832909800b11b8b81f01210b4e2e140c12) 0x3020832a1f1c0c21a0c2e30b4707) 0x82820c90cdc0c616a1a0686) (.d 37 (.d 62 (.d 33 0x1ed0749790880f70786900c80f7085e550008830f09790900f61082690980071184bc1986910b42e81522081f041c1a0c10 0x14a0d1c5d08814885019a41d066a0f11120cb28c8000a444038ba1e1c5d090148084194426002a230e2e19883785a443854e2e03e105e1a0c92) (.d 44 (.d 33 0x26741d5eb21118a904826783c90040e8b98191d7708441c09517340055161e2f59090267084302426003e2324010122e685a68a4082cea0618a8160c93 (.d 48 0x1ee0d2a8b0884ce83a667860099e0f240103a2e606475dc21029025199e1322e68000f644055161e2a8b0901ec084480c26003e23240101226b85a68a408253a061d76160c96 (.d 49 0x53069c5e110cd41d0a488019b079802075d10324e98429d218ae8a00052428717878e2f0902902119bc2600588cc01012de616a2e40831a8189d30d8b95 0x29834e2f08866a0ec80c120cd83cc0103ae8819274c21337094978182e8a00052440717878e2f0902902125e06200588cc01012de616a2e40831a8189d2160b96))) (.d 40 (.d 33 0x3da0e8979088d4482403dc1e38b8191b7f08446c09490005080ba0008830f04bc84803d84204d213000711910481071742d35121d111c150c92 0x2983438bc22066a0eac8b0480cd83cbd10325ba6108f46129e000a1ad14000292200e2f0f0717848052042065213000b119c5c810bbcc2d5ba61d1dcc150c94) (.d 33 0x1ed074979088556190f0d080e2f0380f70790021622e61408830f09790900f6108269098007118e2f010c370210030a196f0322e61f0c12 0x53068e2f08833507485c1919150817a30380530b019b079914163a2a140149100e2f0f0e2f09014810832909800b1197a301145b021a5d0a291b033a2a1f0c15)))) (.d 40 (.d 44 (.d 33 0x3da0e8979088d4485203dc1e38b8191b7f08488e0a890005080ba0008830f04bc84803d84204d213000711910481071742d11b0291a88160c92 (.d 55 0x10ddc29c1970870a1c2d4296160688 0xa60d0e2f08819a83a05244003360f01720c8ee60a838b850d68a0001490a071787838bc24029021032909800588ce2e4080242168f461b8c92)) (.d 26 (.d 33 0x1ed07497908809c1280f707a2080d111c1501d50a1e550008830f09790900f61082690980071180df0807a41401d41609741a0c11 0x3dc1a2a8b08826741d0172128133c1e00f70b2a8a034596415020bc2897a50000f64402a8b0f0aa2c2403d810825e426001f118115c2026341401158582f441a0d14) (.d 46 (.d 33 0x3da0e8979088d4485203dc1e48002e1c5c0c888e0a86dfc2180ba0008830f04bc84803d84204d2130007118e2e85a88240811b0291a890e8c92 0x2983438bc22066a0eac8b0a40cd83cf0005c5e88191dcc1516e9843ad14000292200e2f0f0717848052042065213000b11977985ae2e4081e8c292dd30e8c94) 0x30b884ac1a70b3851c20c2c21a0688))) (.d 33 0xf683aa570a12f2110dc84a07b83c88303a3c428295c382678008830f12f21203d84213484c007119106022584204358183c81a0b92 0xf706995c850aa2c22133a0e8fa012826783caa2c0e01ee16596a141770870601c0007b2202a8b0f15458480f604212f213001f119545808bb84204c760612e81a0c95))))))))) (.d 33 0xc20232908a7881814c1e0c207291040278609a03e4ee1750100134098ca4240a4210a50740188c85c2052216ad70f0a92 0x2e2834ff3d08873520ee17b40c0e6a83c35ef039f1220805bc43003d80a4aa700f9929e176c044001af7808aa701302e22203fcf4240b8808417110e8016a2324d8420796685aff3d0f0d96)) (.d 38 (.d 43 (.d 33 0x3da0e88830804bc84527840c01ee0f16b10404bc85079542e24a82b032814aba480c25e42401ec21026909800388c25e4382d621688830f0c92 (.d 63 (.d 64 (.d 57 0x530682d70802d708864d0300530787910402d70a0a1d0ba3601c92542000f2149d190182d70911b1070c990980031182d70e073f0b42d70f0c13 0xa50785ad0805ad088e7c1fab23030e7c110f210405ad0f14390b855a15934c1c81e414ba3101949a2013530705ad0900051185ad0e0f210688d1048c14) (.d 58 0x14c1a16b8402d708826a0ee4c40c0481007910405ae1428742e3260ac0530781e42974640616b8482681d0006230b5c3839f85a2d70f0b93 (.d 58 0x5283a0b5c2005ae1179d81d0c5008462844000a60f0791040dbb85028742e0c382b00f2148e8c80c0b5c24309e0c190109800188c0b5c383fbe1682d70f0c94 (.d 58 0x30747075c0c62008569098706 (.d 59 (.d 60 0x878a1da40c2110c1030b88569102c063020c1a304870c 0x2e306aa2de169fe7c2205c4850bac10301cd60f2beac21aa2882048bc1595f54262beac3605c48807f9f0f0c0320302e20420e6a83a97a503800b6231fe7c244bd280856f61e0d95) 0x5283a0b5c2005ae1161381d0c50084613c18f3b03b0791040dbb85028742e0c382b00f2148e8c80c0b5c2400a60f190109800188c0b5c383fbe1682d70f0c94))))) 0x1487e16b8402d708814a0ee13c0c02983c7910406521428742e30e0ac0f214ba32030b5c240290840b3098006230b5c383c885a2d70f0b93)) (.d 42 (.d 33 0xf683a8830812f2114b905407b83c45d0412f21430042e92a800328149bf20325e42407b08426909800e2325e43822e85a8830f0b92 (.d 65 0x53068e2e208e2f08833507500615019b0790b9040f470ba3470001491001481084610181490a032909800b118e2f0910670b4e2f0f0c12 (.d 52 0x1ee0d26fec201545844099d076db102a0133c1e38b81049fd30a055161225e942e007b85803d910067fc296d1a4061aea0d003d810855161e025e426000f88c9bfb0e0d94 0xf7069770840aa2c22133a0ea63a15026783db46c0208ac4132b90a1545848aa2c2e01ee1603d91007d00a44ba068da360203d810954587825e426003e232ee10e0c95))) (.d 25 (.d 51 (.d 45 0x12169a104c2c50acd0a0c33105290a8d0e0789 (.d 36 (.d 33 0x26741d2a8b080bd64227170168133c1e7ec1030bd6428aa280c87bf0480fc8149c5c42d2f590901338420c09098007c462f590e07954302a8b0f0d12 (.d 39 0x284ea16bc0c6122c2d30c0706 0x47e0d18d0c2031a1844166d07477b02d02cdc1e194e0ac6c3b0a31a1019333604e047c880211614873361698d0c24047c0841619098008e2318d0c380ee686063430f0d94)) (.d 33 0xf683b3330812f21103d84207b83c6b41228521464a0323c80cc6b81484720225e42411c81c26909800e2350a43825e8608830f0b92 0x2e306a664e101fe7c220bd68080b881081cd60f073541d31a20913eaf0a33f90191c5c06605c48806662148ff3e1205eb40e0e3484c005b11a664e1c00b8c2c26648607f9f0f0d95))) (.d 45 (.d 46 (.d 66 (.d 44 (.d 33 0x1ed074979089b7f0840f7079a881608d82122080c9e55001a8904911c1509790900f6108269098007119c5d041c5d0b64001708830f0c12 0x53068e2f088335076dd308419b07add2160f462138b80cb28d000149102c8b049dcc150e2f09014810832909800b11af45042ef30b7c00170e2f0f0c14) (.d 33 0x1ed0748830809790887a50b00f7078c001589781622080c9e5500032814911c1509790900f61082690980071189790a07a41688830f0c12 (.d 65 0x5306af45040e2f08833507419b07add30eac8b04b8b80cb28d000149102dd3085dcc150e2f09014810832909800b118f46212ef30b7c00208e2f0f0c14 0x3105c20e16215b0b0852e146168688))) (.d 67 0x621b85184c4423098685 0x30da21b0e0603)) 0x30b9c20e16215b850852e1c6168688) (.d 36 (.d 33 0x26741db8750b4bd6422b874168795430aa280c919c048c5c5030133c1e2f590901338420c09098007c4604cf0845eb0662a8b0f0d10 (.d 46 0x5306b3ad0b4e2f0883350773fe1681490a0a1d0c38b80c8f0e1201491028f903019b078e2f09014810832909800b118e2e170e2f0f0c12 0x82e30b50b4848e062198686)) (.d 33 0x5c507451f84071a4221a421417441202300a5986032b5fa0002e3078e348480b88420e7213001311869087071a0540f483319870f0c91 0x5c60d0ccdc203fcf8441cd507405c6160fafc283a2a090111214bfcf01971bb40005c48800e6b078ff3e1202e20420e3484c005b118666e1c2664054131a0cc7f9f0f0d94)))) (.d 36 (.d 39 0x284eb0b7c0c612283230c0706 (.d 33 0x99d0745516100bd6422026783c25141580f4a180bd642810080a91b981381f90292a8a40817ac84804ce1081812130007c4617ac8702a8b0f0d91 0x2983438bc201c5e1103350740cd83c317056051a180f770a05fc0a97a204e02922004ba149c5c81038bc24029021032909800588c38bc3800a6160e2f0f0c94)) (.d 26 (.d 33 0x99d074aa2c202f59088133c1e2514120bd6428aa280d1c5c4000fc8148bd642404ce108302426001f118bd643807a50c08040542a8b0f0d11 (.d 40 0x3dc1a0457080aa2c22099d074133c1e2f4412020bc28aa280d25e940003d910005c85200f70b0aa2c2403d810825e426001f118115c3826341416590542a8b0f0d14 0x35d8347753c202538e110434507410d183c34eb0483f06e144a7180d1334480006ba44013e3429006bb0b094e384806ba0420849213000d3118eea787016594301671028129c70f0e94)) (.d 62 (.d 33 0x1ed0748830809790887a40d00f7078c001209790a22081f1e550003281487a50b09790900f61082690980071189790e111c1508830f0c12 0x53068e2f080e2f088335074cbc0d019b079400120f770a38b81f328d0001491004ba148d0f0b0e2f09014810832909800b118e2f0e1dcc150e2f0f0c14) (.d 33 0xf683a8830812f21137e07c07b83c45d0b52f21430042e92a80032814a5ca0625e42407b08426909800e2325e43822e0648830f0b92 (.d 63 (.d 57 (.d 58 0x21d21c8602 (.d 58 0x14a0e8b5c2016b8445fb060c982112a07cf1a0e876f0b52461410042e30e8000f2148c9a200b5c2402983c6ad098006230b5c380ba0642d70f0b94 (.d 58 0x21d21cb098603 (.d 59 (.d 60 0x878a1d88443068c2c9100c0c3048708 0xe1461310a5c3643c70e0686) 0x14a0e8b5c2016b8457e81d0c982112a07cf1a0ec76f0b52461410042e30e8000f2148bf60c0b5c2402983c6ad098006230b5c380ba0642d70f0b94)))) 0x6185ab5c205ae110601fa540f8180441660d0a50760085d87400590390f214b568189dc280a60f2d70900188cb5c382e8192d70f0a94) 0x1487e5ae102d70885283b2a07c0a60f1750b5948510042ec3a000f214afd818b5c240a4210b30980188cb5c382e8192d70f0a93)))))))) (.d 33 0xc202217081948453c40c0c2072910413407c9dc2ea02000a507427860ca4240a60f0521080188c9a04c52216ad70f0a92 0xe23010e3442055150881ec04287f50301ec42801ed0693dc41038d00f91bcc2e9371000388c0e1339074220430551509026741e07b110000f44638d013136142d55150f0d15))) (.d 33 0x5c5075c69089b99030e3503a0b10402e3084b530ba3610019860f82e3079c690902e2108739098013118e350120b10b40570c0c11 0x7b41aaa2a111339076de28181ec42855160768b104154585de8c4000f622055140f84ce83d5454240f602112f109801e88caa2c04cd8a1682310c0c93)))
  ⟨⟨⟨⟨⟨⟨q0,q1⟩,⟨q2,q3⟩⟩,⟨⟨q4,q5⟩,⟨q6,q9⟩⟩⟩,⟨⟨⟨q10,q11⟩,⟨q12,q14⟩⟩,⟨⟨q15,q16⟩,⟨q17,⟨q18,q19⟩⟩⟩⟩⟩,⟨⟨⟨⟨q20,q22⟩,⟨q25,q26⟩⟩,⟨⟨q27,q28⟩,⟨q29,q30⟩⟩⟩,⟨⟨⟨q31,q32⟩,⟨q34,q39⟩⟩,⟨⟨q40,q41⟩,⟨q42,⟨q45,q47⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨q48,q49⟩,⟨extra50,extra51⟩⟩,⟨⟨extra52,extra53⟩,⟨extra54,extra55⟩⟩⟩,⟨⟨⟨extra56,extra57⟩,⟨extra58,extra59⟩⟩,⟨⟨extra60,extra62⟩,⟨extra63,⟨extra64,extra67⟩⟩⟩⟩⟩,⟨⟨⟨⟨extra68,extra69⟩,⟨extra70,extra71⟩⟩,⟨⟨extra72,extra73⟩,⟨extra74,extra75⟩⟩⟩,⟨⟨⟨extra76,extra77⟩,⟨extra78,extra81⟩⟩,⟨⟨extra82,extra83⟩,⟨extra84,⟨extra85,extra86⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

theorem Z5PayYes73 {i b v k r e w g a z u n D m t xx0 yn H feeY:ℤ}
 (ft:Frame 5 0 i b v k r e w g a z u n D)
 (mid:Middle69 i v k r e w g a)
 (ml: -i≤m) (tl: -i≤t) (rt:t+2*xx0=r) (xx:0≤xx0)
 (yn₀:0≤yn) (yn₁:yn≤1) (factor:a+m=2*t+yn)
 (special:0<g → e=0 → a=0 → r<2*g → k<r → (r-k)%2=1 → 2≤m)
 (par:(m-w)%2=0)
 (pay:FlatExactF373 i r e w g a z u D H xx0 yn)
 (tw:(e+u)%4≤1) (yl:(if 8 ≤ (e+u)%16 then (-8:ℤ) else if 4 ≤ (e+u)%16 then -4 else 0) ≤ feeY)
 (odd:u=0 → n%2=1 → D=n-1) (nder:u=0 → n-n%2≤D)
 (ny:u=0 → 0<n → 0<g → (D+2*e)%16=0 ∧ max (n+e-(n+e)%16) (n+e+2-(n+e+2)%16-4) ≤ feeY) :
 0≤1294*i-1452*v+363*k+888*r-443*e-4*w-726*g+363*D-41*m+363*feeY:=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ms,mt,mz,ma⟩:=mid
 norm_num at gd zd ord cs
 unfold FlatExactF373 at pay
 obtain ⟨_,_,_,_,qh,qlo,qodd,qrel⟩:=pay
 dsimp only at qrel
 by_contra! bd73
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·refine treeZ5PayYes730 (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) (H:=H) (feeY:=feeY) (remY:=((e+u)%16)) (remN:=((n+e)%16)) (remT:=((e+u)%4)) (remO:=(n%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
 ·refine treeZ5PayYes731 (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) (H:=H) (feeY:=feeY) (remY:=((e+u)%16)) (remN:=((n+e)%16)) (remT:=((e+u)%4)) (remO:=(n%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
 ·refine treeZ5PayYes732 (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) (H:=H) (feeY:=feeY) (remY:=((e+u)%16)) (remN:=((n+e)%16)) (remT:=((e+u)%4)) (remO:=(n%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
 ·refine treeZ5PayYes733 (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) (H:=H) (feeY:=feeY) (remY:=((e+u)%16)) (remN:=((n+e)%16)) (remT:=((e+u)%4)) (remO:=(n%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
