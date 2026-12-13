import ProximityPrize.SubmissionBinaryLower.NativePlacePureSquareLow6407
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6411BandCollar
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params B6407Table4Common B6407NativePlace B6407ScaledShearPullback B6407ExteriorNative B6407NativeLabelAssembly
open B6401FactorBound (G_val)
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

def mid0 (wf n₀ n₁ n₃ e : ℤ) : ℤ := 73698238949808308378-14457993095952*wf+261692285705006*n₀+39301451991386*n₁+143813104764634*n₃+7250562410*e
def upper0 (wf n₀ n₁ n₃ e : ℤ) : ℤ := -2549058502869569831892+461270863543680*wf+1258156770911996*n₀+628971571788146*n₁-403217428964396*n₃+6159471900*e
def mid1 (wf n₀ n₁ n₃ e : ℤ) : ℤ := 75432383468530319702-14764487372954*wf+260717831221614*n₀+38857792901934*n₁+144200910411908*n₃+17678183180*e
def upper1 (wf n₀ n₁ n₃ e : ℤ) : ℤ := -2549026731682668217313+461270397639265*wf+1258161642182194*n₀+628977078555394*n₁-403021318152792*n₃+12301514200*e
def mid2 (wf n₀ n₁ n₃ e : ℤ) : ℤ := 147396477162243155490-28915986047386*wf+523384568792690*n₀+78602903589670*n₁+287626208091252*n₃+14501124820*e
def upper2 (wf n₀ n₁ n₃ e : ℤ) : ℤ := -5098116980248077851880+922541722474445*wf+2516313529242090*n₀+1257943137286440*n₁-806434853896538*n₃+12318943800*e
def mid3 (wf n₀ n₁ n₃ e : ℤ) : ℤ := 150864766199687178138-29528974601390*wf+521435659825906*n₀+77715585410766*n₁+288401819385800*n₃+35356366360*e
def upper3 (wf n₀ n₁ n₃ e : ℤ) : ℤ := -5098053437874274622722+922540790665615*wf+2516323271782486*n₀+1257954150820936*n₁-806042632273330*n₃+24603028400*e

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
