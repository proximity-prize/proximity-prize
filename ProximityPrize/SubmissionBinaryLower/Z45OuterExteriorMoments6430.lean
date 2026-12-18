import ProximityPrize.SubmissionBinaryLower.GroupOfCrossCompanionPayer6432
namespace ProximityPrize.SubmissionBinaryLower.B6445Outer
open B6407GradedShear B6407HomogeneousShear
open B6407TotalDegree (diagonalTop)
set_option maxHeartbeats 1500000
def sourceMoments6430:Fin 8→ℕ:= ![13308260,59444671708,1122534944,62332184076544372,340319145949737311000,9405019387911482968,8969335505120,1059954289696]
private theorem srcPrefix1759:
  affineMoments 1048575 1888 7046 1889 = ![1785105,2246852160,0,2355991880245920,3336673500398284200,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem srcPrefix6445:
  affineMoments 1048575 1888 7046 7047 = ![11525988,45764248252,0,47987236294455844,229839624489230059744,0,0,0]:=by
 apply extendPairReceipt 1048575 1888 7046 1889 2579 0 1888 0 1889 0 0 (by decide) _ _ srcPrefix1759
 ·intro j hj
  constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
 ·intro j hj
  constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
 ·decide +kernel
theorem source6430_receipt:
  affineMoments 1048575 1888 7046 8935=sourceMoments6430:=by
 apply extendPairReceipt 1048575 1888 7046 7047 944 1 1887 2 1887 2 (-2) (by decide) _ _ srcPrefix6445
 ·intro j hj
  constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
 ·intro j hj
  constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
 ·decide +kernel
def cofactorMoments6430:Fin 8→ℕ:= ![13293663,59346236400,1120752672,62228967293881023,339564784171613361232,9384798475084935112,8950051318304,1057711002080]
private theorem cofPrefix1758:
  affineMoments 1048575 1887 7042 1888 = ![1783216,2243285728,0,2352252210594736,3329613004096848808,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem cofPrefix6440:
  affineMoments 1048575 1887 7042 7042 = ![11511391,45674724304,0,47893363739322223,229228665465325356520,0,0,0]:=by
 apply extendPairReceipt 1048575 1887 7042 1888 2577 0 1887 0 1888 0 0 (by decide) _ _ cofPrefix1758
 ·intro j hj
  constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
 ·intro j hj
  constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
 ·decide +kernel
private theorem cofPrefix6441:
  affineMoments 1048575 1887 7042 7043 = ![11513278,45688012558,0,47907297468480832,229326786786060281098,0,0,0]:=by
 rw [show (7043:ℕ)=7042+1 by decide,momentsNext,cofPrefix6440]
 decide +kernel
private theorem cofPrefix8197:
  affineMoments 1048575 1887 7042 8929 = ![13293662,59346227471,1120750785,62228957931156735,339564700571848193680,9384780807624203656,8950034469281,1057707441311]:=by
 apply extendPairReceipt 1048575 1887 7042 7043 943 1 1887 2 1885 2 (-2) (by decide) _ _ cofPrefix6441
 ·intro j hj
  constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
 ·intro j hj
  constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
 ·decide +kernel
theorem cofactor6430_receipt:
  affineMoments 1048575 1887 7042 8930=cofactorMoments6430:=by
 rw [show (8930:ℕ)=8929+1 by decide,momentsNext,cofPrefix8197]
 decide +kernel
/-- Each exterior corner uses the same number of discarded roots in both inequalities. -/
theorem exterior_corners6430 (t n₀ n₁ v E z r B:ℤ)
  (h₀:0≤n₀) (h₁:0≤n₁) (hv:0≤v) (hE:0≤E) (hr:0≤r) (hb:0≤B)
  (upper:t≤378126) (hzt:z≤t) (supply:z≤r+n₀+v+E+n₁+B)
  (band:10485688+(32*E+1112*v)≤143*(8*(t)+12*n₀+7*n₁-2097176)+95*n₁+800*n₀)
  (cost:2097176+16*v+E+4*B≤8*t+12*n₀+7*n₁):
  0 < -1714077453762089995604+6382002214617948*t+13640371963931656*n₀+6818413289845588*n₁ - 7061024225318808*v+502810033214886*E - 855624809934816*z+854428388550720*r ∧
  0 < -1714319002304753877910+6382001722752417*t+13640473884830290*n₀+6818515736515850*n₁ - 7060647953122320*v+502555165972140*E - 855666277783680*z+853556230173536*r ∧
  0 < -1714463050942180664422+6381960254903553*t+13640576757570130*n₀+6818618609255690*n₁ - 7060647953122320*v+502618208497324*E - 855583276141888*z+853431727780704*r ∧
  0 < -3428154903954209026334+12764004415942233*t+27280743899450774*n₀+13636826565488682*n₁ - 14122048435929432*v+1005620065382436*E - 1711249618087360*z+1708856775321056*r ∧
  0 < -3428638001039536790946+12764003432211171*t+27280947741248042*n₀+13637031458829206*n₁ - 14121295891536456*v+1005110330896944*E - 1711332553785088*z+1707112458566688*r ∧
  0 < -3428926098314390363970+12763920496513443*t+27281153486727722*n₀+13637237204308886*n₁ - 14121295891536456*v+1005236415947312*E - 1711166550501504*z+1706863453781024*r:=by
 refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith
end ProximityPrize.SubmissionBinaryLower.B6445Outer
