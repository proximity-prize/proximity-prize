import ProximityPrize.SubmissionBinaryLower.NativePlacePureSquareLow6407
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6411BandCollar
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params B6407Table4Common B6407NativePlace B6407ScaledShearPullback B6407ExteriorNative B6407NativeLabelAssembly
open B6401FactorBound (G_val)
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

def mid0 (wf n₀ n₁ n₃ e : ℤ) : ℤ := 75087397371206323098-14457993095952*wf+261691949377296*n₀+39301115663676*n₁+143812768436924*n₃+6914234700*e
def upper0 (wf n₀ n₁ n₃ e : ℤ) : ℤ := -3216258423576627258298+582429909810408*wf+1581176282446708*n₀+790451704960000*n₁-595083741174246*n₃+6910674100*e
def mid1 (wf n₀ n₁ n₃ e : ℤ) : ℤ := 76823294716324875862-14764487372954*wf+260716998391034*n₀+38856960071354*n₁+144200077581328*n₃+16845352600*e
def upper1 (wf n₀ n₁ n₃ e : ℤ) : ℤ := -3216209278729545160694+582429321529646*wf+1581184616512410*n₀+790460837683000*n₁-594831252874894*n₃+16841771800*e
def mid2 (wf n₀ n₁ n₃ e : ℤ) : ℤ := 150174793991154186530-28915986047386*wf+523383896137270*n₀+78602230934250*n₁+287625535435832*n₃+13828469400*e
def upper2 (wf n₀ n₁ n₃ e : ℤ) : ℤ := -6432516814989947016210+1164859813796254*wf+3162352549081218*n₀+1580903402015300*n₁-1190167476397490*n₃+13821348200*e
def mid3 (wf n₀ n₁ n₃ e : ℤ) : ℤ := 153646588681391292058-29528974601390*wf+521433994164746*n₀+77713919749606*n₁+288400153724640*n₃+33690705200*e
def upper3 (wf n₀ n₁ n₃ e : ℤ) : ℤ := -6432418525295782821002+1164858637234730*wf+3162369217212622*n₀+1580921667461300*n₁-1189662499798786*n₃+33683543600*e

theorem tax_from_profile {D : KerD45Data} (S : KerD45Syzygy D)
    (p0 : S.P0=0) (gate : 7*D.W_F+2097152+8<8*(D.n2+D.n3)+23*wY + min (8*D.n3) (D.W_F-5242874))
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
