import ProximityPrize.SubmissionBinaryLower.GroupOfFourthCloseCost47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthExpMiss47
import ProximityPrize.SubmissionBinaryLower.G48Bridge
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthMoveGlobal47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D:KerD45Data}

attribute [local irreducible] Ndom
set_option maxHeartbeats 900000
open B6407Prefix.Sphere47 (Tloss47 Tloss47_t)

namespace Family47
open Matrix
variable {S:Finset K} {q:ℕ} (f:Family47 S q)

noncomputable section
namespace LinearJet
variable {f} (j:f.LinearJet)

namespace Pencil
variable {j} (p:j.Pencil)

open AlphaTerminalLog6430 AlphaTerminalLog6430.Motion47

local notation "L₀" => AlgebraicClosure K
open B6430Wall1R
variable {p} {z y:K} {m n:K[X]}

private theorem step48 (a b w i:ℕ)
    (ha:a+4*i+5242874≤ w) (hb:b+2*i+2+5242874≤2097152+w):
    let sl:=min i (min (w-(a+4*i+5242874)) (2097152+w-(b+2*i+2+5242874)))
    a+4*i+sl+5242874≤ w∧b+2*i+sl+2+5242874≤2097152+w:=by
  dsimp only
  omega

open Reduced.Roof47
theorem Spec47.ledger48 {s:KerD45Syzygy D} {wR:f.Rich}
    (prices:AlphaTerminalLog6430.RateLaw51) (b:Reduced.Equiv.Agree wR y s) (h:GInput47 s) (g:p.Good y)
    (a:p.Spec47 z m) (flat:p.d z y=0) (c:IsCoprime (p.r y) (p.wj47 z m))
    {T₀ U V:K[X]} (tp:TInput47 D T₀) (cp:IsCoprime (p.r y) T₀)
    (hu:j.h y=U*V) (cv:IsCoprime (p.r y) V) (du:U∣p.r y^84573)
    (ix:ℕ) (e:JetRoof48 D ix)
    (ha:(D.gj 2).natDegree+4*ix+5242874≤ D.W_F)
    (hb:(D.gj 1).natDegree+2*ix+2+5242874≤2097152+D.W_F)
    (tail:1000000*((D.W_F:ℤ)-5242874)+2417031*(D.n0:ℤ)+1208394*(D.n1:ℤ)-
     1109437*(D.n3:ℤ)-74473*((denominator (D.gj 2)).natDegree:ℤ)+
     23848*(B6407H16Total.nativeExceptional D:ℤ) < 280020000000)
    :GLedger51 D T₀ (p.r y).natDegree U.natDegree ix (p.r y) U:=by
  obtain ⟨u,v,w,R,T,A,B,input,sh,tg,bad,zero,⟨data⟩⟩:=move_fit47 h
  have un:U≠0:=left_ne_zero_of_mul (show U*V≠0 from hu ▸ j.hn y g.mem)
  have moved (d:A.TerminalData B w):ChargeSupport47 d (p.r y) (T₀^2*U):=by
    apply a.support47 b input d g flat c tp.tn cp hu cv du
    intro x h kind site pr hx
    exact tp.price d input.p0 input.bn input.qn input.p2 input.q2 input.r2 x h kind site pr
  obtain ⟨_,_,a0,b0,e0,_⟩:=tp.charges
  have ht:=move_core47 (D:=D) (T₀:=T₀) ⟨a0,e0⟩
  let sl:=HeightSlack47 D ix
  obtain ⟨la,lb⟩:=step48 _ _ _ _ ha hb
  have det:=det_cap input data ix sl la lb
  exact move_core_cap48 prices _ _ _ g.rn tp.tn un input sh tg bad zero moved
    ix sl e (min_le_left _ _) rfl ht la lb det tail
end Pencil

end LinearJet
end

end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
