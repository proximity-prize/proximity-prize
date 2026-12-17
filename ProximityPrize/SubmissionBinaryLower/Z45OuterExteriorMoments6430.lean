import ProximityPrize.SubmissionBinaryLower.GroupOfCrossCompanionPayer6432

namespace ProximityPrize.SubmissionBinaryLower.B6445Outer
open B6407GradedShear B6407HomogeneousShear
open B6407TotalDegree (diagonalTop)
set_option autoImplicit false
set_option maxHeartbeats 1500000

def sourceMoments6430:Fin 8→ℕ:= ![13915110,63644235747,1191669807,66735741101636988,373182002977420682931,10227920446447241793,9754115983755,1147876637601]

private theorem srcPrefix1759:
    affineMoments 1048575 1926 7222 1927 = ![1857628,2385194352,0,2501053975051224,3613397730455255874,0,0,0]:=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem srcPrefix6445:
    affineMoments 1048575 1926 7222 7223 = ![12060372,49057648104,0,51440612345362176,252492662653156748874,0,0,0]:=by
  apply extendPairReceipt 1048575 1926 7222 1927 2648 0 1926 0 1927 0 0 (by decide) _ _ srcPrefix1759
  · intro j hj
    constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem source6430_receipt:
    affineMoments 1048575 1926 7222 9149=sourceMoments6430:=by
  apply extendPairReceipt 1048575 1926 7222 7223 963 1 1925 2 1925 2 (-2) (by decide) _ _ srcPrefix6445
  · intro j hj
    constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
  · decide +kernel

def cofactorMoments6430:Fin 8→ℕ:= ![13900185,63541222065,1189815069,66627723551352975,372373662952846179075,10206387267200898675,9733580320767,1145495152725]

private theorem cofPrefix1758:
    affineMoments 1048575 1925 7218 1926 = ![1855701,2381482950,0,2497162293554775,3605902351893095100,0,0,0]:=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem cofPrefix6440:
    affineMoments 1048575 1925 7218 7218 = ![12045447,48963908112,0,51342318952715175,251837225292677640000,0,0,0]:=by
  apply extendPairReceipt 1048575 1925 7218 1926 2646 0 1925 0 1926 0 0 (by decide) _ _ cofPrefix1758
  · intro j hj
    constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofPrefix6441:
    affineMoments 1048575 1925 7218 7219 = ![12047372,48977802762,0,51356888533487075,251942388526689214200,0,0,0]:=by
  rw [show (7219:ℕ)=7218+1 by decide,momentsNext,cofPrefix6440]
  decide +kernel

private theorem cofPrefix8197:
    affineMoments 1048575 1925 7218 9143 = ![13900184,63541212922,1189813144,66627713964233675,372373575297814419175,10206368811996246175,9733562720492,1145491447100]:=by
  apply extendPairReceipt 1048575 1925 7218 7219 962 1 1925 2 1923 2 (-2) (by decide) _ _ cofPrefix6441
  · intro j hj
    constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem cofactor6430_receipt:
    affineMoments 1048575 1925 7218 9144=cofactorMoments6430:=by
  rw [show (9144:ℕ)=9143+1 by decide,momentsNext,cofPrefix8197]
  decide +kernel

/-- Each exterior corner uses the same number of discarded roots in both inequalities. -/
theorem exterior_corners6430 (t n₀ n₁ v E z r B:ℤ)
    (h₀:0≤n₀) (h₁:0≤n₁) (hv:0≤v) (hE:0≤E) (hr:0≤r) (hb:0≤B)
    (upper:t≤375126) (hzt:z≤t) (supply:z≤r+n₀+v+E+n₁+B)
    (band:10485688+(32*E+1024*v)≤143*(8*(t)+12*n₀+7*n₁-2097176)+95*n₁+800*n₀)
    (cost:2097176+16*v+E+4*B≤8*t+12*n₀+7*n₁):
    0 < -1853788684807747000709+6915278440677195*t+14737845350368566*n₀+7367049343376396*n₁ - 7609980825770802*v+522354947947512*E - 922717570267095*z+921450449215890*r ∧
    0 < -1854047788064039677787+6915277926370350*t+14737953884768190*n₀+7367158425959140*n₁ - 7609577431850298*v+522121989916512*E - 922761593424648*z+920524573904004*r ∧
    0 < -1854199675149520035602+6915233903212797*t+14738063410756566*n₀+7367267951947516*n₁ - 7609577431850298*v+522192399480468*E - 922673478484236*z+920392401564648*r ∧
    0 < -3707577365889706081624+13830556867454205*t+29475690671113314*n₀+14734098671944734*n₁ - 15219961636244892*v+1044709894845084*E - 1845435138679452*z+1842900896578968*r ∧
    0 < -3708095572402291435780+13830555838840515*t+29475907739912562*n₀+14734316837110222*n₁ - 15219154848403884*v+1044243978783084*E - 1845523184994558*z+1841049145955196*r ∧
    0 < -3708399346573252151410+13830467792525409*t+29476126791889314*n₀+14734535889086974*n₁ - 15219154848403884*v+1044384797910996*E - 1845346955113734*z+1840784801276484*r:=by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> omega

end ProximityPrize.SubmissionBinaryLower.B6445Outer
