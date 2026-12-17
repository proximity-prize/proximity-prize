import ProximityPrize.SubmissionBinaryLower.GroupOfCrossCompanionPayer6432

namespace ProximityPrize.SubmissionBinaryLower.B6445Outer
open B6407GradedShear B6407HomogeneousShear
open B6407TotalDegree (diagonalTop)
set_option autoImplicit false
set_option maxHeartbeats 1500000

def sourceMoments6430:Fin 8→ℕ:= ![11333533,46475986695,906308479,48733547789366256,244043243287585615360,6959521259427947153,6637124148757,796872310081]

private theorem srcPrefix1759:
    affineMoments 1048575 1758 6444 1759 = ![1547920,1814162240,0,1902284263726880,2508637372789823000,0,0,0]:=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem srcPrefix6445:
    affineMoments 1048575 1758 6444 6445 = ![9788251,35611881008,0,37341719979691028,163674783622610498975,0,0,0]:=by
  apply extendPairReceipt 1048575 1758 6444 1759 2343 0 1758 0 1759 0 0 (by decide) _ _ srcPrefix1759
  · intro j hj
    constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem source6430_receipt:
    affineMoments 1048575 1758 6444 8203=sourceMoments6430:=by
  apply extendPairReceipt 1048575 1758 6444 6445 879 1 1757 2 1757 2 (-2) (by decide) _ _ srcPrefix6445
  · intro j hj
    constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
  · decide +kernel

def cofactorMoments6430:Fin 8→ℕ:= ![11320058,46392428943,904763197,48645931237064042,243455321130798397530,6943385872176563747,6621736227085,795061238405]

private theorem cofPrefix1758:
    affineMoments 1048575 1757 6440 1758 = ![1546161,1811069918,0,1899041733731891,2502937005058632338,0,0,0]:=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem cofPrefix6440:
    affineMoments 1048575 1757 6440 6440 = ![9774776,35536049666,0,37262205146209282,163200739233517179383,0,0,0]:=by
  apply extendPairReceipt 1048575 1757 6440 1758 2341 0 1757 0 1758 0 0 (by decide) _ _ cofPrefix1758
  · intro j hj
    constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofPrefix6441:
    affineMoments 1048575 1757 6440 6441 = ![9776533,35547364746,0,37274069854677636,163277147956053379143,0,0,0]:=by
  rw [show (6441:ℕ)=6440+1 by decide,momentsNext,cofPrefix6440]
  decide +kernel

private theorem cofPrefix8197:
    affineMoments 1048575 1757 6440 8197 = ![11320057,46392420746,904761440,48645922641896524,243455250676210252484,6943370770467234621,6621721824956,795058151356]:=by
  apply extendPairReceipt 1048575 1757 6440 6441 878 1 1757 2 1755 2 (-2) (by decide) _ _ cofPrefix6441
  · intro j hj
    constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem cofactor6430_receipt:
    affineMoments 1048575 1757 6440 8198=cofactorMoments6430:=by
  rw [show (8198:ℕ)=8197+1 by decide,momentsNext,cofPrefix8197]
  decide +kernel

/-- Each exterior corner uses the same number of discarded roots in both inequalities. -/
theorem exterior_corners6430 (t n₀ n₁ v E z r B:ℤ)
    (h₀:0≤n₀) (h₁:0≤n₁) (hv:0≤v) (hE:0≤E) (hr:0≤r) (hb:0≤B)
    (upper:t≤373126) (hzt:z≤t) (supply:z≤r+n₀+v+E+n₁+B)
    (band:10485688+(24*E+900*v)≤143*(8*(t)+12*n₀+7*n₁-2097176)+95*n₁+800*n₀)
    (cost:2097176+16*v+E+4*B≤8*t+12*n₀+7*n₁):
    0 < -1370324932763655330535+5124996621210825*t+10879476006446794*n₀+5438178569095816*n₁ - 5671042680261472*v+379788624884870*E - 699600110119595*z+698573006911788*r ∧
    0 < -1370526302612668037543+5124996202368679*t+10879559938011510*n₀+5438262945351100*n₁ - 5670737135931578*v+379620919013356*E - 699633586357884*z+697868853520260*r ∧
    0 < -1370645910508729299966+5124962726130390*t+10879644672004698*n₀+5438347679344288*n₁ - 5670737135931578*v+379676264833468*E - 699566576705872*z+697768339107288*r ∧
    0 < -2740649862500917936200+10249993231101592*t+21758951988863290*n₀+10876357126179998*n₁ - 11342085347996676*v+759577248930892*E - 1399200218693908*z+1397146012280052*r ∧
    0 < -2741052602198943350216+10249992393417300*t+21759119851992722*n₀+10876525878690566*n₁ - 11341474259336888*v+759241837187864*E - 1399267171170486*z+1395737705496996*r ∧
    0 < -2741291817991065875062+10249925440940722*t+21759289319979098*n₀+10876695346676942*n₁ - 11341474259336888*v+759352528828088*E - 1399133151866462*z+1395536676671052*r:=by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> omega

end ProximityPrize.SubmissionBinaryLower.B6445Outer
