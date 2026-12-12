import ProximityPrize.SubmissionBinaryLower.NativePlacePureSquareLow6407
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6411BandCollar
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params B6407Table4Common B6407NativePlace B6407ScaledShearPullback B6407ExteriorNative B6407NativeLabelAssembly
open B6401FactorBound (G_val)
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

def mid0 (wf n₀ n₁ n₃ e : ℤ) : ℤ := 75790301748559666578-14457993095952*wf+261691949377296*n₀+39301115663676*n₁+143812768436924*n₃+6914234700*e
def upper0 (wf n₀ n₁ n₃ e : ℤ) : ℤ := -3215705171341980071062+582429909810408*wf+1580617055927806*n₀+790172261641906*n₁-594383650621836*n₃+7250562410*e
def mid1 (wf n₀ n₁ n₃ e : ℤ) : ℤ := 77526559333285637662-14764487372954*wf+260716998391034*n₀+38856960071354*n₁+144200077581328*n₃+16845352600*e
def upper1 (wf n₀ n₁ n₃ e : ℤ) : ℤ := -3215656851284368680698+582429321529646*wf+1580625887081774*n₀+790181891170574*n₁-594130369354112*n₃+17678183180*e
def mid2 (wf n₀ n₁ n₃ e : ℤ) : ℤ := 151580602738831593050-28915986047386*wf+523383896137270*n₀+78602230934250*n₁+287625535435832*n₃+13828469400*e
def upper2 (wf n₀ n₁ n₃ e : ℤ) : ℤ := -6431410310526191965070+1164859813796254*wf+3161234096049010*n₀+1580344515381910*n₁-1188767295299668*n₃+14501124820*e
def mid3 (wf n₀ n₁ n₃ e : ℤ) : ℤ := 155053117908283535218-29528974601390*wf+521433994164746*n₀+77713919749606*n₁+288400153724640*n₃+33690705200*e
def upper3 (wf n₀ n₁ n₃ e : ℤ) : ℤ := -6431313670410969184342+1164858637234730*wf+3161251758356946*n₀+1580363774439246*n₁-1188260732764220*n₃+35356366360*e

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
