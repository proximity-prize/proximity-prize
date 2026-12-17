import ProximityPrize.SubmissionBinaryLower.GroupOfJMass46
import ProximityPrize.SubmissionBinaryLower.G51Charge
import ProximityPrize.SubmissionBinaryLower.G51LocalG
import ProximityPrize.SubmissionBinaryLower.G49Envelope
import ProximityPrize.SubmissionBinaryLower.FourthJetPrice49
import ProximityPrize.SubmissionBinaryLower.G4816BigK0
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option Elab.async false
open ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
set_option autoImplicit false
set_option maxHeartbeats 7500000
set_option maxRecDepth 5200
theorem branchNet4916Big {db dt bk H dR zD dK dU dY nl no nt K c Λ xT V low jt S:ℤ}
    (caps:B6444Jet.Caps46 H zD dY jt) (hx:4*xT≤8*zD+dY)
    (hk:2*K=dK)
    (hc:4*c≤4*zD+dY)
    (hl:Λ ≤ -H)
    (hi:low≤nl)
    (hs41:4*S≤21*(8*zD+(dY-4*zD))+12*max 0 (8*zD+2*dK-4*dU-4*dR))
    (all: ∀ (t':ℤ) (P:Weight) (Q:ℤ),0≤ Q→Range43 t' H→(t'= -512→zD=0)→P.V=0→0≤ P.A∧0≤ P.B∧P.C+4*Q≤ P.B →
      Valid49 t' gSpec45 P Q→0≤ P.score (K-2*db-dt) (dU-db-dt) (524288+zD-dR+db) (524288+zD) dY c Λ xT V zD nt low no jt S+Q*bk)
    (minY:4*zD+2*H≤ dY)
    (hh:H=16):
    GrowsMove49 db dt bk dR zD dK dU dY nl no nt ∧ Charge51 db dt bk dR zD dK dU dY nl no nt:=by
  have p0:=all 16 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) (by decide) validG4816BigK0.fee49
  simp only [Weight.score] at p0
  have lv:16≤ H:=by clear * - hh;omega
  have b0:4*zD+32≤ dY:=by linarith only [minY,lv]
  rcases le_total (8*zD+2*dK-4*dU-4*dR) 0 with cut|cut
  · rw [max_eq_left cut] at hs41
    have q0:30591220416+20472*zD+23851*dY+118064*nt+129428*no≤20416*(dK-4*db-2*dt)+58092*(dU-db-dt)+28456*(dR-db)+257920*nl:=by
      linarith only [hk,hc,hl,hi,p0,hs41,lv]
    refine ⟨.c0m0 (mod_cast b0) (mod_cast cut) (mod_cast q0),?_⟩
    refine .c0m0p0 (mod_cast b0) (mod_cast q0)
  · rw [max_eq_right cut] at hs41
    have q0:30591220416-16680*zD+23851*dY+118064*nt+129428*no≤29704*(dK-4*db-2*dt)+39516*(dU-db-dt)+9880*(dR-db)+257920*nl:=by
      linarith only [hk,hc,hl,hi,p0,hs41,lv]
    refine ⟨.c0m1 (mod_cast b0) (mod_cast cut) (mod_cast q0),?_⟩
    refine .c0m1p0 (mod_cast b0) (mod_cast cut) (mod_cast q0)
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
