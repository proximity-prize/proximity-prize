import ProximityPrize.SubmissionLower.Route7101
import ProximityPrize.SubmissionLower.Arc064

/- The explicit remaining cases for the positive small-excess range. -/
set_option autoImplicit false
set_option Elab.async true
noncomputable section
namespace Aster71
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Raw Tests Contact
open scoped Classical
local notation "baseK" => AlgebraicClosure K
local notation "extK" => FractionRing (Polynomial baseK)
local notation "embedK" => algebraMap K baseK

def Residual : Prop :=
  ∀ {fam : Family} {B V : Polynomial K} {F : Decoders} {a : ℕ} {w : K}
    {R H : Form baseK},
    Chord fam.r fam.g fam.labels B V F a w →
    a+1≤B.natDegree → B.natDegree≤a+940 →
    Source embedK fam R extK → First fam (fieldJet extK embedK fam) R H →
    ((narrow H.totalDegree (Raw.index H) ∧
       Rich fam (fieldJet extK embedK fam) R H (boostPrice H.totalDegree (Raw.index H))) ∨
     crest H.totalDegree (Raw.index H)) → False

theorem small_of_residual (stop : Residual) : GoalPacket7101.Low := by
  intro r g t B V F a w h hn hm lo hi
  have hd : 131071+B.natDegree-a≤132011 := by omega
  let fam : Family := ⟨r,g,t,hn,hm,fun {_} hz => (h.degree _ hz).trans hd,h.inj⟩
  let k := AlgebraicClosure K
  let ρ := algebraMap K k
  let E := FractionRing (Polynomial k)
  let _ : CharP k 2130706433 := charP_of_injective_ringHom ρ.injective 2130706433
  let _ : CharP E 2130706433 :=
    charP_of_injective_ringHom (lifted E (F:=k)).injective 2130706433
  let _ : Infinite E := Infinite.of_injective (algebraMap (Polynomial k) E)
    (IsFractionRing.injective ..)
  obtain ⟨R,H,src,hh,hc⟩ := focused (E:=E) ρ fam
  exact stop (fam:=fam) h lo hi src hh hc
end Aster71
end

theorem Koala7101.claim_of_residual (stop : Aster71.Residual) :
    ProximityPrize.Benchmark.ProtocolClaim 7101 566 1773 :=
  Koala7101.claim_of_low (Aster71.small_of_residual stop)
