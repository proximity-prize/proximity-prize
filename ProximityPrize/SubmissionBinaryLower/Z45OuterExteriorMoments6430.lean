import ProximityPrize.SubmissionBinaryLower.GroupOfCrossCompanionPayer6432
namespace ProximityPrize.SubmissionBinaryLower.B6445Outer
open B6407GradedShear B6407HomogeneousShear
open B6407TotalDegree (diagonalTop)
set_option maxHeartbeats 1500000
def sourceMoments6430:Fin 8→ℕ:= ![17095852,86928134994,1598155656,91150650999811152,566954326369453151994,15263476786529153481,14556402100176,1697641692000]
private theorem srcPrefix1759:
  affineMoments 1048575 2124 8046 2125 = ![2258875,3198567000,0,3353935792741500,5343658201785394875,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem srcPrefix6445:
  affineMoments 1048575 2124 8046 8047 = ![14840164,67180713690,0,70444001900023914,385085150926035881565,0,0,0]:=by
 apply extendPairReceipt 1048575 2124 8046 2125 2961 0 2124 0 2125 0 0 (by decide) _ _ srcPrefix1759
 ·intro j hj
  constructor<;>simp only [diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only [diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem source6430_receipt:
  affineMoments 1048575 2124 8046 10171=sourceMoments6430:=by
 apply extendPairReceipt 1048575 2124 8046 8047 1062 1 2123 2 2123 2 (-2) (by decide) _ _ srcPrefix6445
 ·intro j hj
  constructor<;>simp only [diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only [diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
def cofactorMoments6430:Fin 8→ℕ:= ![17079311,86801329866,1595899968,91017686338820615,565848181026899402742,15234403034980538211,14528675179032,1694447636376]
private theorem cofPrefix1758:
  affineMoments 1048575 2123 8042 2124 = ![2256750,3194053500,0,3349203051735750,5333605859889181875,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem cofPrefix6440:
  affineMoments 1048575 2123 8042 8042 = ![14823623,67065187002,0,70322863527000689,384186012939263019639,0,0,0]:=by
 apply extendPairReceipt 1048575 2123 8042 2124 2959 0 2123 0 2124 0 0 (by decide) _ _ cofPrefix1758
 ·intro j hj
  constructor<;>simp only [diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only [diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cofPrefix6441:
  affineMoments 1048575 2123 8042 8043 = ![14825746,67082260168,0,70340766019786636,384329984786247605413,0,0,0]:=by
 rw [show (8043:ℕ)=8042+1 by decide,momentsNext,cofPrefix6440]
 decide +kernel
private theorem cofPrefix8197:
  affineMoments 1048575 2123 8042 10165 = ![17079310,86801319701,1595897845,91017675680057863,565848072680576028662,15234380406427215715,14528653598737,1694443129247]:=by
 apply extendPairReceipt 1048575 2123 8042 8043 1061 1 2123 2 2121 2 (-2) (by decide) _ _ cofPrefix6441
 ·intro j hj
  constructor<;>simp only [diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only [diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem cofactor6430_receipt:
  affineMoments 1048575 2123 8042 10166=cofactorMoments6430:=by
 rw [show (10166:ℕ)=10165+1 by decide,momentsNext,cofPrefix8197]
 decide +kernel
/-- Each exterior corner uses the same number of discarded roots in both inequalities. -/
theorem exterior_corners6430 (t n₀ n₁ v E z r B:ℤ)
  (h₀:0≤n₀) (h₁:0≤n₁) (hv:0≤v) (hE:0≤E) (hr:0≤r) (hb:0≤B)
  (upper:t≤379626) (hzt:z≤t) (supply:z≤r+n₀+v+E+n₁+B)
  (band:16777120+(48*E+1668*v)≤214*(8*(t)+12*n₀+7*n₁-2097176)+150*n₁+1150*n₀)
  (cost:2097176+16*v+E+4*B≤8*t+12*n₀+7*n₁):
  0 < -1937296653585468177854+7197459292661890*t+15417936060236428*n₀+7707235751462992*n₁ - 7944940073509658*v+568645240540888*E - 950570036106384*z+949257557258112*r ∧
  0 < -1937639874943625765630+7197458660727383*t+15418081557534302*n₀+7707381925754972*n₁ - 7944397404536362*v+568283266685524*E - 950629084405200*z+948015850433220*r ∧
  0 < -1937844104659797471824+7197399612428567*t+15418228281015950*n₀+7707528649236620*n₁ - 7944397404536362*v+568373737819828*E - 950510904347112*z+947838580424676*r ∧
  0 < -3874593302574530899396+14394918568244469*t+30835872083887074*n₀+15414471484637340*n₁ - 15889880128166058*v+1137290479732428*E - 1901140069957080*z+1898515112262660*r ∧
  0 < -3875279745290846074948+14394917304375455*t+30836163078482822*n₀+15414763833221300*n₁ - 15888794790219466*v+1136566532021700*E - 1901258166554712*z+1896031698612876*r ∧
  0 < -3875688204723189487336+14394799207777823*t+30836456525446118*n₀+15415057280184596*n₁ - 15888794790219466*v+1136747474290308*E - 1901021806438536*z+1895677158595788*r:=by
 refine ⟨?_,?_,?_,?_,?_,?_⟩<;>linarith
