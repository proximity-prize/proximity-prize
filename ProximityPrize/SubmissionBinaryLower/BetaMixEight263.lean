import ProximityPrize.SubmissionBinaryLower.BetaProofEight263L2K0
import ProximityPrize.SubmissionBinaryLower.BetaProofEight263L2K1
import ProximityPrize.SubmissionBinaryLower.BetaProofEight263L2K2
import ProximityPrize.SubmissionBinaryLower.BetaProofEight263L2K3
import ProximityPrize.SubmissionBinaryLower.BetaProofEight263L2K4
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace
set_option maxRecDepth 8000
set_option maxHeartbeats 6800000
theorem certmixEight263 {h:ℤ} {l:ℕ} (level:h=8) (jl:l=2):
 Check ⟨477371,217406,-36374,436960,-181022,226279,212358⟩ tall h l:=by
 intro k a H ρ τ y t φ i m row dv
 subst h
 have cap:=row.kind
 interval_cases k
 ·have v0:=mixEight263L2K0 row dv jl
  simp[Rate.pen,Rate.node,Mix.eval,tall];omega
 ·have v0:=mixEight263L2K1 row dv jl
  simp[Rate.pen,Rate.node,Mix.eval,tall];omega
 ·have v0:=mixEight263L2K2 row dv jl
  simp[Rate.pen,Rate.node,Mix.eval,tall];omega
 ·have v0:=mixEight263L2K3 row dv jl
  simp[Rate.pen,Rate.node,Mix.eval,tall];omega
 ·have v0:=mixEight263L2K4 row dv jl
  simp[Rate.pen,Rate.node,Mix.eval,tall];omega
theorem paymixEight263 {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),Check p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=8) (jl:l=2):
 Rate.paid tall 3999554 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (certmixEight263 level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha]
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
