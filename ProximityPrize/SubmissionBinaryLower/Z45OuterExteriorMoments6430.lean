import ProximityPrize.SubmissionBinaryLower.GroupOfCrossCompanionPayer6432
namespace ProximityPrize.SubmissionBinaryLower.B6445Outer
open B6407GradedShear B6407HomogeneousShear
open B6407TotalDegree (diagonalTop)
set_option autoImplicit false
set_option maxHeartbeats 1500000
def sourceMoments6430:Fin 8→ℕ:= ![11305397,46270164815,906308479,48517728136269768,242456865239726224632,6944315940814068353,6622623213093,796872310081]
private theorem srcPrefix1759:
    affineMoments 1048575 1758 6428 1759 = ![1547920,1814162240,0,1902284263726880,2508637372789823000,0,0,0]:=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem srcPrefix6429:
    affineMoments 1048575 1758 6428 6429 = ![9760115,35430783640,0,37151825831764940,162452529285555121895,0,0,0]:=by
  apply extendPairReceipt 1048575 1758 6428 1759 2335 0 1758 0 1759 0 0 (by decide) _ _ srcPrefix1759
  · intro j hj
    constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
  · decide +kernel
theorem source6430_receipt:
    affineMoments 1048575 1758 6428 8187=sourceMoments6430:=by
  apply extendPairReceipt 1048575 1758 6428 6429 879 1 1757 2 1757 2 (-2) (by decide) _ _ srcPrefix6429
  · intro j hj
    constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
  · decide +kernel
def cofactorMoments6430:Fin 8→ℕ:= ![11291938,46186850647,904763197,48430367000032234,241871794517503093146,6928206479067855347,6607260015933,795061238405]
private theorem cofPrefix1758:
    affineMoments 1048575 1757 6424 1758 = ![1546161,1811069918,0,1899041733731891,2502937005058632338,0,0,0]:=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem cofPrefix6424:
    affineMoments 1048575 1757 6424 6424 = ![9746656,35355195882,0,37072566414347874,161981077075998909159,0,0,0]:=by
  apply extendPairReceipt 1048575 1757 6424 1758 2333 0 1757 0 1758 0 0 (by decide) _ _ cofPrefix1758
  · intro j hj
    constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
  · decide +kernel
private theorem cofPrefix6425:
    affineMoments 1048575 1757 6424 6425 = ![9748413,35366482850,0,37084401645275828,162057106599480085655,0,0,0]:=by
  rw [show (6425:ℕ)=6424+1 by decide,momentsNext,cofPrefix6424]
  decide +kernel
private theorem cofPrefix8181:
    affineMoments 1048575 1757 6424 8181 = ![11291937,46186842466,904761440,48430358421641916,241871724337691901588,6928191406836066621,6607245641916,795058151356]:=by
  apply extendPairReceipt 1048575 1757 6424 6425 878 1 1757 2 1755 2 (-2) (by decide) _ _ cofPrefix6425
  · intro j hj
    constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
  · decide +kernel
theorem cofactor6430_receipt:
    affineMoments 1048575 1757 6424 8182=cofactorMoments6430:=by
  rw [show (8182:ℕ)=8181+1 by decide,momentsNext,cofPrefix8181]
  decide +kernel
theorem exterior_corners6430 (t n₀ n₁ v E z r B:ℤ)
    (h₀:0≤n₀) (h₁:0≤n₁) (hv:0≤v) (hE:0≤E) (hr:0≤r) (hb:0≤B)
    (upper:t≤373126) (hzt:z≤t) (supply:z≤r+n₀+v+E+n₁+B)
    (band:10485688+(24*E+800*v)≤143*(8*(t)+12*n₀+7*n₁-2097176)+95*n₁+800*n₀)
    (cost:2097176+16*v+E+4*B≤8*t+12*n₀+7*n₁):
    0 < -1366502044307378001693+5112265778101601*t+10834917647427332*n₀+5415899334168614*n₁ - 5650105576318116*v+379323213137458*E - 699600134844107*z+698573435202780*r ∧
    0 < -1366704186679194964049+5112265360299895*t+10835001582578754*n₀+5415983712189834*n₁ - 5649800226605336*v+379156053503160*E - 699633611082396*z+697869282331620*r ∧
    0 < -1366823570087692764876+5112231884061606*t+10835086316571942*n₀+5416068446183022*n₁ - 5649800226605336*v+379211399323272*E - 699566601430384*z+697768767918648*r ∧
    0 < -2733004085596806130354+10224531544911264*t+21669835270922786*n₀+10831798656374804*n₁ - 11300211140156210*v+758646425437096*E - 1399200268142932*z+1397146868862036*r ∧
    0 < -2733408370340440055066+10224530709307852*t+21670003141225630*n₀+10831967412417244*n₁ - 11299600440730650*v+758312106168500*E - 1399267220619510*z+1395738563119716*r ∧
    0 < -2733647137157435656720+10224463756831274*t+21670172609212006*n₀+10832136880403620*n₁ - 11299600440730650*v+758422797808724*E - 1399133201315486*z+1395537534293772*r:=by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> omega
end ProximityPrize.SubmissionBinaryLower.B6445Outer
