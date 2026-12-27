import ProximityPrize.SubmissionBinaryLower.GridWitness72
import ProximityPrize.SubmissionBinaryLower.MotionGrid72
set_option linter.all false
set_option maxHeartbeats 6500000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet
open B6444Field
open Polynomial
open scoped Classical BigOperators
noncomputable section
open B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace B6430Wall1R
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] Ndom
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q:K[X]} {R T:E}
theorem jointGrid72 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.secondG B=J^(2^6)) (ed:B.den=e^(2^6))
  (num:2^6*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L):
  let U:=alphaY (C A.eta) B.num B.den
  Point39.FrameBand72 ((B.den.natDegree:ℤ):ℚ) ((U.natDegree:ℤ):ℚ) (Mass (A.secondG B) U sites):=by
 intro U
 obtain ⟨S,a,f,dy,sep,dz,bound⟩:=prepareFresh64 A B 6 J e jn en gd ed num sites low6 high6 8192
  (by decide) (linear_degree emb low6 7 degreeCheck67low6.1 degreeCheck67low6.2) split6
 change S.U.natDegree=U.natDegree at dy
 change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
 have t:S.U.natDegree=max (256*S.e.natDegree+128) (256*a.natDegree):=f.top
 change B.den.natDegree=64*S.e.natDegree at dz
 have hd:(linear emb high6).natDegree=8192:=linear_degree emb high6 13 degreeCheck67high6.1 degreeCheck67high6.2
 unfold Point39.FrameBand72
 by_cases sm:S.U.natDegree≤9344
 ·left;norm_cast;omega
 right
 by_cases far:13568≤S.U.natDegree
 ·left;norm_cast;omega
 right
 by_cases big:256*S.e.natDegree+8192≤S.U.natDegree
 ·left;norm_cast;omega
 right
 have lo:9472≤S.U.natDegree:=by omega
 by_cases odd:S.U.natDegree=256*S.e.natDegree+128
 ·right;right;right;right
  by_cases sm11136:S.U.natDegree≤11136
  ·have hc:=f.plainGrid72 hd 11 43 127 62 161 ((S.U.natDegree-850)/2)
    (by omega) odd (by decide) (by decide) (by decide) (by omega) (by decide)
   have hm:=bound _ (f.witness hc)
   left;norm_cast;omega
  right
  by_cases sm11648:S.U.natDegree≤11648
  ·have hc:=f.plainGrid72 hd 12 45 127 63 159 ((S.U.natDegree-850)/2)
    (by omega) odd (by decide) (by decide) (by decide) (by omega) (by decide)
   have hm:=bound _ (f.witness hc)
   left;norm_cast;omega
  right
  by_cases sm12160:S.U.natDegree≤12160
  ·have hc:=f.plainGrid72 hd 11 47 127 62 150 ((S.U.natDegree-775)/2)
    (by omega) odd (by decide) (by decide) (by decide) (by omega) (by decide)
   have hm:=bound _ (f.witness hc)
   left;norm_cast;omega
  right
  by_cases sm12672:S.U.natDegree≤12672
  ·have hc:=f.plainGrid72 hd 11 49 127 62 145 ((S.U.natDegree-500)/2)
    (by omega) odd (by decide) (by decide) (by decide) (by omega) (by decide)
   have hm:=bound _ (f.witness hc)
   left;norm_cast;omega
  right
  by_cases sm12928:S.U.natDegree≤12928
  ·have hc:=f.plainGrid72 hd 12 50 127 63 146 ((S.U.natDegree-424)/2)
    (by omega) odd (by decide) (by decide) (by decide) (by omega) (by decide)
   have hm:=bound _ (f.witness hc)
   left;norm_cast;omega
  right
  by_cases sm13184:S.U.natDegree≤13184
  ·have hc:=f.plainGrid72 hd 10 51 127 62 139 ((S.U.natDegree-244)/2)
    (by omega) odd (by decide) (by decide) (by decide) (by omega) (by decide)
   have hm:=bound _ (f.witness hc)
   left;norm_cast;omega
  right
  have hc:=f.plainGrid72 hd 10 52 127 63 139 ((S.U.natDegree-78)/2)
   (by omega) odd (by decide) (by decide) (by decide) (by omega) (by decide)
  have hm:=bound _ (f.witness hc)
  norm_cast;omega
 by_cases mid:S.U.natDegree=256*S.e.natDegree+4096
 ·right
  by_cases sm1:S.U.natDegree≤9984
  ·have hc:=f.plainGrid72 hd 7 39 4095 1 15 ((S.U.natDegree-0)/2)
    (by omega) mid (by decide) (by decide) (by decide) (by omega) (by decide)
   have hm:=bound _ (f.witness hc)
   left;norm_cast;omega
  right
  by_cases sm2:S.U.natDegree≤11264
  ·have hc:=f.plainGrid72 hd 6 44 4095 1 13 ((S.U.natDegree-474)/2)
    (by omega) mid (by decide) (by decide) (by decide) (by omega) (by decide)
   have hm:=bound _ (f.witness hc)
   left;norm_cast;omega
  right
  have hc:=f.plainGrid72 hd 11 53 4095 1 21 ((S.U.natDegree-1400)/2)
   (by omega) mid (by decide) (by decide) (by decide) (by omega) (by decide)
  have hm:=bound _ (f.witness hc)
  left;norm_cast;omega
 left
 have mul:256∣S.U.natDegree:=⟨a.natDegree,by omega⟩
 have hm:=bound _ (f.witness (f.evenGrid72 hd lo (by omega) mul (by omega) mid))
 norm_cast;omega
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet
