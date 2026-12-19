import ProximityPrize.SubmissionBinaryLower.NativeEven53
import ProximityPrize.SubmissionBinaryLower.EvenAux48
import ProximityPrize.SubmissionBinaryLower.EvenSimpleA47
import ProximityPrize.SubmissionBinaryLower.EvenDispatch48
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2 B6430Wall1R BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 2700000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend (algebraMap K L)
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
theorem fourth47 (data:A.TerminalData B r) (input:NativeInputs A r)
  (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gPow:A.secondG B=J^(2^3)) (dPow:B.den=e^(2^3))
  (f:EL) (hf:rho data=f^4):
  FourthRow47 (terminalCoordinates A B r)
   ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ):=by
 have fn:f≠0:=by
  intro z
  exact rho_ne data (by rw [hf,z,zero_pow (by decide)])
 have he:EvenPowers47 data 3:=by
  intro x m kind pr
  dsimp only
  have hr:=rho_order data x m pr
  dsimp only at hr
  rw [← hr,hf,ord_pow x fn]
  exact ⟨ord x f,by norm_num;ring⟩
 apply even_global47 data input 3 (by decide) J e Jn en df gPow dPow he _ _ _ _ _ _ _ _ _ (by decide) (by decide)
 exact fun st=> by rw [zero_mul,add_zero,one_mul];exact AstraLog6430.evenAux48 (by decide) st
theorem third50 (data:A.TerminalData B r) (input:NativeInputs A r)
  (cut pole:K[X]) (cn:cut≠0) (pn:pole≠0) (moved:ChargeSupport47 data cut pole)
  (j:ℕ) (level:4≤ j)
  (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
  (f:EL) (hf:rho data=f^(2^(j-2))) (hdr:rationalDerivative f=0):
  (EvenSmall51 (terminalCoordinates A B r)
   ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ)) ∨
  EvenRows49 (terminalCoordinates A B r)
   ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ) cut.natDegree pole.natDegree ∧
  EvenExtra50 (terminalCoordinates A B r)
   ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ) cut.natDegree pole.natDegree (rebate49 D cut pole) ∧
  ∀ (T₀:K[X]),T₀≠0 → TSupport51 data cut pole T₀ → EvenProof53 (terminalCoordinates A B r)
   ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ) cut.natDegree pole.natDegree
   (rebate49 D cut pole) T₀.natDegree:=by
 have fn:f≠0:=by
  intro z
  exact rho_ne data (by rw [hf,z,zero_pow (by positivity)])
 have he:EvenPowers47 data j:=by
  have fe: ∀ x:L,ord x f % 2=0:=
   (ratModel_root_relations f fn).2.2.2.2.2.1 hdr
  intro x m kind pr
  dsimp only
  have hr:=rho_order data x m pr
  dsimp only at hr
  have pow:(2:ℕ)^j=2^(j-2)*4:=by
   rw [← show (2:ℕ)^2=4 by decide,← pow_add,Nat.sub_add_cancel (by omega)]
  obtain ⟨v,hv⟩:=Int.dvd_iff_emod_eq_zero.mpr (fe x)
  rw [← hr,hf,ord_pow x fn,pow,hv]
  exact ⟨v,by push_cast;ring⟩
 have ge:16≤((2^j:ℕ):ℤ):=by
  have h:(2:ℕ)^4≤2^j:=Nat.pow_le_pow_right (by decide) level
  exact_mod_cast h
 have row:=even_global47 data input j (Or.inr ge) J e Jn en df gPow dPow he
 have fl:=even_floor47 input j J e gPow dPow
 dsimp only at fl
 by_cases sm:j=4
 ·subst j
  left
  exact (row 14 0 14 7 5 2 7 1 2 (by decide) (by decide)
    (fun st=>AstraLog6430.evenSmall16 (by decide) st))
 have lvl:32≤((2^j:ℕ):ℤ):=by
  have hp:(32:ℕ)≤2^j:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) (show 5≤j by omega)
  exact_mod_cast hp
 obtain ⟨m,cap,my,paid⟩:=even_global49 data input cut pole cn pn moved j ge J e Jn en df gPow dPow he
 have dy:(B.den.natDegree:ℚ)=qDegree (terminalCoordinates A B r)-524288:=by
  unfold qDegree
  linarith only [denominator_coordinate (A:=A) (B:=B) (r:=r)]
 have yy:=source_coordinate (A:=A) (B:=B) (r:=r)
 rw [←dy,←yy] at fl
 have mp:((2^j:ℕ):ℤ)%3≠0:=by
  intro hz
  have d:(3:ℕ)∣2^j:=by exact_mod_cast Int.dvd_iff_emod_eq_zero.mpr hz
  exact (by decide: ¬(3:ℕ)∣2) (Nat.prime_three.dvd_of_dvd_pow d)
 right
 have full:EvenExtra50 (terminalCoordinates A B r)
   ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ) cut.natDegree pole.natDegree
   (rebate49 D cut pole):=by
  have price:=paid.old
  have basic:=price 10 2 12 4 3 1 4 0 1 0 (by decide) (by decide) (by decide) (by decide) (fun st=>by
   simp only [zero_mul,add_zero,one_mul];exact (AstraLog6430.evenCommon49 lvl mp st).1)
  have help:=price 8 6 9 4 3 0 4 0 1 5 (by decide) (by decide) (by decide) (by decide) (fun st=>by
   simp only [zero_mul,add_zero,sub_zero,one_mul];exact (AstraLog6430.evenCommon49 lvl mp st).2)
  have ym:(m:ℚ)≤ yDegree (terminalCoordinates A B r):=by rw [←yy];exact_mod_cast my
  by_cases sm:j≤6
  ·have ps:((2^j:ℕ):ℤ)=32∨((2^j:ℕ):ℤ)=64:=by
    have hg:5≤j:=by omega
    interval_cases j<;>decide
   apply EvenExtra50.tiny
   rcases ps with ps|ps
   ·have pay:=price 46067 23035 21210 10655 7005 11670 10000 1443 2523 0 (by decide) (by decide) (by decide) (by decide)
     (fun st=>by simpa only [zero_mul,add_zero] using AstraLog6430.evenSmall32 ps st.toEvenSite47)
    refine .s32Tiny ?_ pay basic help ym
    rw [←dy,←yy]
    have hf:((2^j:ℕ):ℚ)=32:=by exact_mod_cast ps
    rw [hf] at fl
    exact_mod_cast fl
   ·have pay:=price 45716 22860 21048 9924 7600 12696 10000 1432 2576 0 (by decide) (by decide) (by decide) (by decide)
     (fun st=>by simpa only [zero_mul,add_zero] using AstraLog6430.evenSmall64 ps st.toEvenSite47)
    refine .s64Tiny ?_ pay basic help ym
    rw [←dy,←yy]
    have hf:((2^j:ℕ):ℚ)=64:=by exact_mod_cast ps
    rw [hf] at fl
    exact_mod_cast fl
  have mid:7≤ j:=by omega
  have ps:((2^j:ℕ):ℤ)=128∨((2^j:ℕ):ℤ)=256∨((2^j:ℕ):ℤ)=512 ∨
    ((2^j:ℕ):ℤ)=1024∨2048≤((2^j:ℕ):ℤ):=by
   by_cases h:j≤10
   ·interval_cases j<;>decide
   have big:11≤ j:=by omega
   have hp:(2048:ℕ)≤2^j:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) big
   exact Or.inr (Or.inr (Or.inr (Or.inr (by exact_mod_cast hp))))
  refine ticket_rows51 ps ?_ ?_ ?_ cap.toCaps48 mp my paid
  ·exact_mod_cast fl
  ·push_cast; exact dy
  ·push_cast; exact yy
 refine ⟨full.rows,full,?_⟩
 intro T₀ tn move
 exact evenNative53 data input cut pole T₀ cn pn tn move j level
  lvl J e Jn en df gPow dPow he
theorem third47 (data:A.TerminalData B r) (input:NativeInputs A r)
  (cut pole:K[X]) (cn:cut≠0) (pn:pole≠0) (moved:ChargeSupport47 data cut pole)
  (j:ℕ) (level:4≤ j)
  (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
  (f:EL) (hf:rho data=f^(2^(j-2))) (hdr:rationalDerivative f=0):
  (EvenSmall51 (terminalCoordinates A B r)
   ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ)) ∨
  EvenRows49 (terminalCoordinates A B r)
   ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ) cut.natDegree pole.natDegree:=by
 exact Or.imp_right And.left (third50 data input cut pole cn pn moved j level J e Jn en df gPow dPow f hf hdr)
