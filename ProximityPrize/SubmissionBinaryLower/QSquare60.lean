import ProximityPrize.SubmissionBinaryLower.PackOfFourthVAB47
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47.Family47
open Polynomial B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1550000
local notation "K" => BinaryIRSProfile.Field
attribute [local irreducible] Ndom
variable {S:Finset K} {q:ℕ} {f:Family47 S q}
namespace Span47
variable (s:f.Span47)
theorem pay60 (z:K) (D:K[X]) (du:∀i,s.D∣D*(f.H*s.U i)):
 s.D∣D*f.H^2*s.wz z:=by
 have w (i:Fin 2):s.D∣D*f.H^2*s.W i:=by
  obtain ⟨u,ue⟩:=du i
  rw[s.ui] at ue
  refine ⟨u*s.u i+D*f.H^2*s.v i-D*f.H*(f.recv i)^2*s.u i,?_⟩
  rw[W]
  linear_combination s.u i*ue
 unfold wz part
 rw[mul_add,mul_left_comm _ (zc47 q z^2)]
 exact dvd_add (w 0) (dvd_mul_of_dvd_right (w 1) _)
theorem cut60 {H l G e B m d:K[X]} (sq:Squarefree H) (hl:H*l=Ndom)
 (h:d∣B*m^4*H^2) (g:d∣G^4*m^4):
 d∣B*m^4*(G^4+Ndom*e^4)^2:=by
 let c:=gcd H (G^4)
 have hc:c∣H:=gcd_dvd_left _ _
 have cs:=Squarefree.squarefree_of_dvd hc sq
 have cg:c∣G:=(cs.dvd_pow_iff_dvd (by decide:4≠0)).mp (gcd_dvd_right _ _)
 have cy:c∣G^4+Ndom*e^4:=
  dvd_add (cg.trans (dvd_pow_self _ (by decide:4≠0)))
   (dvd_mul_of_dvd_left (hc.trans ⟨l,hl.symm⟩) _)
 have g':d∣B*m^4*G^4:=g.trans ⟨B,by ring⟩
 have b:d∣B*m^4*gcd (H^2) (G^4):=(dvd_gcd h g').trans (gcd_mul_left' _ _ _).dvd
 exact b.trans (mul_dvd_mul_left _
   (gcd_pow_left_dvd_pow_gcd.trans (pow_dvd_pow_of_dvd cy 2)))
