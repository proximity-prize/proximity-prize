import ProximityPrize.SubmissionBinaryLower.BetaProofEight3463L3K0
import ProximityPrize.SubmissionBinaryLower.BetaProofEight3463L3K1
import ProximityPrize.SubmissionBinaryLower.BetaProofEight3463L3K2
import ProximityPrize.SubmissionBinaryLower.BetaProofEight3463L3K3
import ProximityPrize.SubmissionBinaryLower.BetaProofEight3463L3K4
import ProximityPrize.SubmissionBinaryLower.BetaProofEight3463L4K0
import ProximityPrize.SubmissionBinaryLower.BetaProofEight3463L4K1
import ProximityPrize.SubmissionBinaryLower.BetaProofEight3463L4K2
import ProximityPrize.SubmissionBinaryLower.BetaProofEight3463L4K3
import ProximityPrize.SubmissionBinaryLower.BetaProofEight3463L4K4
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace
set_option maxRecDepth 8000
set_option maxHeartbeats 6800000
theorem certmixEight3463 {h:ℤ} {l:ℕ} (level:h=8) (jl:3≤l∧l≤4):
 Check ⟨498746,10032,0,486638,-10025,53439,40106⟩ tall h l:=by
 intro k a H ρ τ y t φ i m row dv
 subst h
 have cap:=row.kind
 rcases (show l=3∨l=4 by omega) with jl|jl
 ·interval_cases k
  ·have v0:=mixEight3463L3K0 row dv jl
   simp[Rate.pen,Rate.node,Mix.eval,tall];omega
  ·have v0:=mixEight3463L3K1 row dv jl
   simp[Rate.pen,Rate.node,Mix.eval,tall];omega
  ·have v0:=mixEight3463L3K2 row dv jl
   simp[Rate.pen,Rate.node,Mix.eval,tall];omega
  ·have v0:=mixEight3463L3K3 row dv jl
   simp[Rate.pen,Rate.node,Mix.eval,tall];omega
  ·have v0:=mixEight3463L3K4 row dv jl
   simp[Rate.pen,Rate.node,Mix.eval,tall];omega
 ·interval_cases k
  ·have v0:=mixEight3463L4K0 row dv jl
   simp[Rate.pen,Rate.node,Mix.eval,tall];omega
  ·have v0:=mixEight3463L4K1 row dv jl
   simp[Rate.pen,Rate.node,Mix.eval,tall];omega
  ·have v0:=mixEight3463L4K2 row dv jl
   simp[Rate.pen,Rate.node,Mix.eval,tall];omega
  ·have v0:=mixEight3463L4K3 row dv jl
   simp[Rate.pen,Rate.node,Mix.eval,tall];omega
  ·have v0:=mixEight3463L4K4 row dv jl
   simp[Rate.pen,Rate.node,Mix.eval,tall];omega
theorem paymixEight3463 {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),Check p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=8) (jl:3≤l∧l≤4):
 Rate.paid tall 3999554 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (certmixEight3463 level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha]
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
