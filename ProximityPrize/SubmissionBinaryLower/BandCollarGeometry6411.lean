import ProximityPrize.SubmissionBinaryLower.NativePlacePureSquareLow6407
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6411BandCollar
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params B6407Table4Common B6407NativePlace B6407ScaledShearPullback B6407ExteriorNative B6407NativeLabelAssembly
open B6401FactorBound (G_val)
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

def mid0 (wf n₀ n₁ n₃ e : ℤ) : ℤ := 78575885762515509258-14457993095952*wf+261691949377296*n₀+39301115663676*n₁+143812768436924*n₃+6914234700*e
def upper0 (wf n₀ n₁ n₃ e : ℤ) : ℤ := -3213493685048193371142+582429909810408*wf+1580616719600096*n₀+790171925314196*n₁-594383986949546*n₃+6914234700*e
def mid1 (wf n₀ n₁ n₃ e : ℤ) : ℤ := 80313570963463471462-14764487372954*wf+260716998391034*n₀+38856960071354*n₁+144200077581328*n₃+16845352600*e
def upper1 (wf n₀ n₁ n₃ e : ℤ) : ℤ := -3213443190719847542538+582429321529646*wf+1580625054251194*n₀+790181058339994*n₁-594131202184692*n₃+16845352600*e
def mid2 (wf n₀ n₁ n₃ e : ℤ) : ℤ := 157151770738886500370-28915986047386*wf+523383896137270*n₀+78602230934250*n₁+287625535435832*n₃+13828469400*e
def upper2 (wf n₀ n₁ n₃ e : ℤ) : ℤ := -6426987337960727119230+1164859813796254*wf+3161233423393590*n₀+1580343842726490*n₁-1188767967955088*n₃+13828469400*e
def mid3 (wf n₀ n₁ n₃ e : ℤ) : ℤ := 160627141140782424778-29528974601390*wf+521433994164746*n₀+77713919749606*n₁+288400153724640*n₃+33690705200*e
def upper3 (wf n₀ n₁ n₃ e : ℤ) : ℤ := -6426886349304035462022+1164858637234730*wf+3161250092695786*n₀+1580362108778086*n₁-1188262398425380*n₃+33690705200*e

theorem tax_from_profile {D : KerD45Data} (S : KerD45Syzygy D)
    (p0 : S.P0=0) (gate : 7*D.W_F+2097152+8<8*(D.n2+D.n3)+23*wY)
    (cap : ∀ i,D.k i≤3) :
    15*((denominator (D.gj 2)).natDegree:ℤ) ≤ 14*(D.W_F:ℤ)-52428740-11*2097152+
        21*D.n0+20*D.n1-8*D.n3+10*(nativeExceptionalTwoSites D).card+
        5*G_val D.W_F D.k D.Az := by
  have raw := native_pure_square_tax S p0 gate cap
  have counts := S.U_counts_ineqs
  have sum := D.n_sum_eq_N
  change D.n0+D.n1+D.n2+D.n3=2097152 at sum
  rcases counts with ⟨h1,h2,h3,_⟩
  have hn : 0≤(D.a0:ℤ) := by positivity
  zify at *
  linarith

end ProximityPrize.SubmissionBinaryLower.B6411BandCollar
