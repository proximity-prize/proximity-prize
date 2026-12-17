import ProximityPrize.SubmissionBinaryLower.EvenCut50
import ProximityPrize.SubmissionBinaryLower.EvenAux48
import ProximityPrize.SubmissionBinaryLower.EvenSimpleA47
import ProximityPrize.SubmissionBinaryLower.EvenDispatch48
import ProximityPrize.SubmissionBinaryLower.EvenGlobal47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2 B6430Wall1R BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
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

private theorem joint64 {P d y m:ℤ} {x:ℕ→ℚ} {z db dt back:ℚ}
    (ps:P=64) (d0:0≤d) (b0:0≤db) (t0:0≤dt) (yy:(y:ℚ)=yDegree x)
    (caps:B6444Jet.Caps48 P d y m) (paid:Ticket50 P db dt x z m back)
    (large:EvenRow47 2287 1140 1052 497 381 636 500 72 132 x z):
    EvenJoint52 x z ∨ (8192≤yDegree x ∧ EvenRow47 2287 1140 1052 497 381 636 500 72 132 x z):=by
  rcases caps.level64_46 ps with ⟨_,hm⟩|big
  · have h:=paid.old 45033 22517 20732 9818 7445 3754 10000 1411 2738 3489
      (by decide) (by decide) (by decide) (by decide)
      (fun st=>AstraLog6430.evenJoint64 ps st.toEvenSite47)
    have mass:3*(m:ℚ)≤8448+yDegree x:=by rw [←yy];exact_mod_cast hm
    left
    unfold EvenRow49 at h
    push_cast at h
    unfold EvenJoint52
    linarith only [mass,h,b0,t0]
  exact .inr ⟨by rw [←yy];exact_mod_cast (by omega:8192≤y),large⟩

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
      ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ) cut.natDegree pole.natDegree (rebate49 D cut pole):=by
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
      rw [← show (2:ℕ)^2=4 by decide, ← pow_add,Nat.sub_add_cancel (by omega)]
    obtain ⟨v,hv⟩:=Int.dvd_iff_emod_eq_zero.mpr (fe x)
    rw [← hr,hf,ord_pow x fn,pow,hv]
    exact ⟨v,by push_cast;ring⟩
  have ge:16≤((2^j:ℕ):ℤ):=by
    have h:(2:ℕ)^4≤2^j:=Nat.pow_le_pow_right (by decide) level
    exact_mod_cast h
  have row:=even_global47 data input j (Or.inr ge) J e Jn en df gPow dPow he
  have fl:=even_floor47 input j J e gPow dPow
  dsimp only at fl
  by_cases sm:j≤6
  · have ps:((2^j:ℕ):ℤ)=16∨((2^j:ℕ):ℤ)=32∨((2^j:ℕ):ℤ)=64:=by interval_cases j <;> decide
    left
    rcases ps with ps|ps|ps
    · exact .inl (row 14 0 14 7 5 2 7 1 2 (by decide) (by decide)
        (fun st=>AstraLog6430.evenSmall16 ps st))
    · exact .inr (.inl (row 2254 1126 1037 528 336 111 500 71 137 (by decide) (by decide)
        (fun st=>AstraLog6430.evenSmall32 ps st)))
    · obtain ⟨m,cap,_,paid⟩:=even_global49 data input cut pole cn pn moved j ge J e Jn en df gPow dPow he
      refine .inr (.inr (joint64 ps (by positivity) (by positivity) (by positivity) ?_ cap paid
        (row 2287 1140 1052 497 381 636 500 72 132 (by decide) (by decide)
          (fun st=>AstraLog6430.evenSmall64 ps st))))
      push_cast
      exact source_coordinate (A:=A) (B:=B) (r:=r)
  have mid:7≤ j:=by omega
  have ps:((2^j:ℕ):ℤ)=128∨((2^j:ℕ):ℤ)=256∨((2^j:ℕ):ℤ)=512 ∨
      ((2^j:ℕ):ℤ)=1024∨2048≤((2^j:ℕ):ℤ):=by
    by_cases h:j≤10
    · interval_cases j <;> decide
    have big:11≤ j:=by omega
    have hp:(2048:ℕ)≤2^j:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) big
    exact Or.inr (Or.inr (Or.inr (Or.inr (by exact_mod_cast hp))))
  obtain ⟨m,cap,my,paid⟩:=even_global49 data input cut pole cn pn moved j ge J e Jn en df gPow dPow he
  have dy:(B.den.natDegree:ℚ)=qDegree (terminalCoordinates A B r)-524288:=by
    unfold qDegree
    linarith only [denominator_coordinate (A:=A) (B:=B) (r:=r)]
  have yy:=source_coordinate (A:=A) (B:=B) (r:=r)
  rw [←dy,←yy] at fl
  have mp:((2^j:ℕ):ℤ)%3≠0:=by
    intro hz
    have d:(3:ℕ) ∣ 2^j:=by exact_mod_cast Int.dvd_iff_emod_eq_zero.mpr hz
    exact (by decide: ¬(3:ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow d)
  right
  have full : EvenExtra50 (terminalCoordinates A B r)
      ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ) cut.natDegree pole.natDegree
      (rebate49 D cut pole) := by
    refine ticket_rows51 ps ?_ ?_ ?_ cap mp my paid
    · exact_mod_cast fl
    · push_cast; exact dy
    · push_cast; exact yy
  exact ⟨full.rows, full⟩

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

end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
