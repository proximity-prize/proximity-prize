import ProximityPrize.SubmissionBinaryLower.NativePlacePureSquareLow6407
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6411BandCollar
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params B6407Table4Common B6407NativePlace B6407ScaledShearPullback B6407ExteriorNative B6407NativeLabelAssembly
open B6401FactorBound (G_val)
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

def mid0 (wf n₀ n₁ n₃ e : ℤ) : ℤ := 79270112308049675658-14457993095952*wf+261691949377296*n₀+39301115663676*n₁+143812768436924*n₃+6914234700*e
def upper0 (wf n₀ n₁ n₃ e : ℤ) : ℤ := -3212942711599356731142+582429909810408*wf+1580616719600096*n₀+790171925314196*n₁-594383986949546*n₃+6914234700*e
def mid1 (wf n₀ n₁ n₃ e : ℤ) : ℤ := 81008153301202495462-14764487372954*wf+260716998391034*n₀+38856960071354*n₁+144200077581328*n₃+16845352600*e
def upper1 (wf n₀ n₁ n₃ e : ℤ) : ℤ := -3212891934896245142538+582429321529646*wf+1580625054251194*n₀+790181058339994*n₁-594131202184692*n₃+16845352600*e
def mid2 (wf n₀ n₁ n₃ e : ℤ) : ℤ := 158540223823012333970-28915986047386*wf+523383896137270*n₀+78602230934250*n₁+287625535435832*n₃+13828469400*e
def upper2 (wf n₀ n₁ n₃ e : ℤ) : ℤ := -6425885391068563759230+1164859813796254*wf+3161233423393590*n₀+1580343842726490*n₁-1188767967955088*n₃+13828469400*e
def mid3 (wf n₀ n₁ n₃ e : ℤ) : ℤ := 162016305809317973578-29528974601390*wf+521433994164746*n₀+77713919749606*n₁+288400153724640*n₃+33690705200*e
def upper3 (wf n₀ n₁ n₃ e : ℤ) : ℤ := -6425783837662340582022+1164858637234730*wf+3161250092695786*n₀+1580362108778086*n₁-1188262398425380*n₃+33690705200*e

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

theorem bounds_of_failed {wf n₀ n₁ n₃ e tau g : ℤ}
    (wflo : 5454043≤wf) (wfhi : wf≤5516446)
    (z0 : 0≤n₀) (z1 : 0≤n₁) (z3 : 0≤n₃) (ze : 0≤e) (zt : 0≤tau)
    (gl : 20972≤g) (gu : g≤21789) (charge : e+3*n₃≤40659)
    (fit : 3*1482028+1048574+g-wf≤4*n₀+2*n₁-2*n₃)
    (mid : mid0 wf n₀ n₁ n₃ e≤0 ∨ mid1 wf n₀ n₁ n₃ e≤0 ∨ mid2 wf n₀ n₁ n₃ e≤0 ∨ mid3 wf n₀ n₁ n₃ e≤0)
    (upper : upper0 wf n₀ n₁ n₃ e≤0 ∨ upper1 wf n₀ n₁ n₃ e≤0 ∨ upper2 wf n₀ n₁ n₃ e≤0 ∨ upper3 wf n₀ n₁ n₃ e≤0)
    (tax : 15*tau≤14*wf-52428740-11*2097152+21*n₀+20*n₁-8*n₃+10*e+5*g) :
    tau≤151000 ∧ 7*wf+2097152+8<8*(2097152-n₀-n₁)+23*1048575 := by
  rcases mid with h|h|h|h <;> rcases upper with k|k|k|k
  all_goals simp only [mid0,mid1,mid2,mid3,upper0,upper1,upper2,upper3] at h k
  all_goals constructor <;> linarith only [wflo,wfhi,z0,z1,z3,ze,zt,gl,gu,charge,fit,h,k,tax]
end ProximityPrize.SubmissionBinaryLower.B6411BandCollar
