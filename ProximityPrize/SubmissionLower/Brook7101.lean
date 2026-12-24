import ProximityPrize.SubmissionLower.Bands7101
import ProximityPrize.SubmissionLower.Arc202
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


set_option maxHeartbeats 1500000 in
theorem through777 : GoalPacket7101.Exclude 1 777 := by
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
  obtain ⟨D,hD,τ⟩ := Swell.exact_trace (fam:=fam) ρ h lo (by omega)

  have ht : Contact.Fits fam 131848 := fun z hz => (h.degree z hz).trans (by omega)
  obtain ⟨R,H,src,h',pick,hi',hh⟩ := Inlet.brook_branch (E:=E) ρ fam ht
  exact τ.brook src h' pick hi' hh (by omega)

def LastBands : Prop :=
  ∀ {fam : Family} {B V : Polynomial K} {F : Decoders} {a : ℕ} {w : K},
    Chord fam.r fam.g fam.labels B V F a w →
    a+778≤B.natDegree → B.natDegree≤a+940 → Unresolved fam (B.natDegree-a) → False

theorem of_last (stop : LastBands) : GoalPacket7101.Low := by
  intro r g t B V F a w h hn hm lo hi
  by_cases he : B.natDegree ≤ a+777
  · exact through777 h hn hm lo he
  have hd : 131071+B.natDegree-a≤132011 := by omega
  let fam : Family := ⟨r,g,t,hn,hm,fun {_} hz => (h.degree _ hz).trans hd,h.inj⟩
  exact stop (fam:=fam) h (by omega) hi (residual_chord (fam:=fam) h lo hi)
end Aster71
end

theorem Koala7101.claim_of_last (stop : Aster71.LastBands) :
    ProximityPrize.Benchmark.ProtocolClaim 7101 566 1773 :=
  Koala7101.claim_of_low (Aster71.of_last stop)
