import ProximityPrize.SubmissionBinaryLower.NativePlacePureSquareLow6407
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6411BandCollar
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params B6407Table4Common B6407NativePlace B6407ScaledShearPullback B6407ExteriorNative B6407NativeLabelAssembly
open B6401FactorBound (G_val)
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

def mid0 (wf n₀ n₁ n₃ e : ℤ) : ℤ := 73698238949808308378-14457993095952*wf+261692285705006*n₀+39301451991386*n₁+143813104764634*n₃+7250562410*e
def upper0 (wf n₀ n₁ n₃ e : ℤ) : ℤ := -2549367541336327291092+461325858773530*wf+1258156773196796*n₀+628971574072946*n₁-403007444892896*n₃+6161756700*e
def mid1 (wf n₀ n₁ n₃ e : ℤ) : ℤ := 75432383468530319702-14764487372954*wf+260717831221614*n₀+38857792901934*n₁+144200910411908*n₃+17678183180*e
def upper1 (wf n₀ n₁ n₃ e : ℤ) : ℤ := -2549335781358326868738+461325392813565*wf+1258161644466994*n₀+628977080840194*n₁-402811217426292*n₃+12303799000*e
def mid2 (wf n₀ n₁ n₃ e : ℤ) : ℤ := 147396477162243155490-28915986047386*wf+523384568792690*n₀+78602903589670*n₁+287626208091252*n₃+14501124820*e
def upper2 (wf n₀ n₁ n₃ e : ℤ) : ℤ := -5098735057178502165480+922651712933595*wf+2516313533811690*n₀+1257943141856040*n₁-806014885755638*n₃+12323513400*e
def mid3 (wf n₀ n₁ n₃ e : ℤ) : ℤ := 150864766199687178138-29528974601390*wf+521435659825906*n₀+77715585410766*n₁+288401819385800*n₃+35356366360*e
def upper3 (wf n₀ n₁ n₃ e : ℤ) : ℤ := -5098671537222501320772+922650781013665*wf+2516323276352086*n₀+1257954155390536*n₁-805622430822430*n₃+24607598000*e

theorem tax_from_profile {D : KerD45Data} (S : KerD45Syzygy D)
    (p0 : S.P0=0) (gate : 7*D.W_F+2097152+8<8*(D.n2+2*D.n3)+23*wY)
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
