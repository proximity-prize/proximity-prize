import ProximityPrize.SubmissionLower.P16GladePattern
import ProximityPrize.SubmissionLower.P17FencePolarGroup
import ProximityPrize.SubmissionLower.P17SpectrumPilotGroup
import ProximityPrize.SubmissionLower.P17CreditWind8Group
import ProximityPrize.SubmissionLower.P17TaxRankGroup
section PackP16GradeBase
set_option linter.all false
set_option Elab.async false

set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section
namespace PineFinal16
open ProximityPrize.Benchmark Pine71 Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Pine71.Raw Pine71.Tests Pine71.Contact Pine71.Layers
open scoped Classical
local notation "baseK" => AlgebraicClosure K
local notation "extK" => FractionRing (Polynomial baseK)
local notation "embedK" => algebraMap K baseK
local notation "sitesK" => fieldJet extK embedK

open Pine71.Credits

theorem low :
    GoalPacket7101.ExcludeAt 264940000000000000 1 1069 := by
  intro r g t B V F a w h hn hm lo hi
  have hd : 131071+B.natDegree-a≤132140 := by omega
  let fam : Family := ⟨r,g,t,by rw [← hn];decide,hm,fun {_} hz =>
    (h.degree _ hz).trans (hd.trans (by decide)),h.inj⟩
  let k := AlgebraicClosure K
  let ρ := algebraMap K k
  let E := FractionRing (Polynomial k)
  let _ : CharP k 2130706433 := charP_of_injective_ringHom ρ.injective 2130706433
  let _ : CharP E 2130706433 :=
    charP_of_injective_ringHom (lifted E (F:=k)).injective 2130706433
  let _ : Infinite E := Infinite.of_injective (algebraMap (Polynomial k) E)
    (IsFractionRing.injective ..)
  obtain ⟨D,hD,τ⟩ := Swell.exact_trace (fam:=fam) ρ h lo hi
  have hs : Fits fam 132140 := fun z hz => (h.degree z hz).trans hd


  obtain ⟨R,src,H,hH,edge⟩ := pickedSource (E:=E) ρ fam hs hn.symm
  refine closeLower src τ provenFeet provenWalls provenUpper whole minorCases ?_ hH edge
  intro Q win
  exact Mode.finish (allModes win.band win.height win.top) τ src win

end PineFinal16
end
end PackP16GradeBase

namespace ProximityPrize.Benchmark
theorem lower7117 : GoalPacket7101.ExcludeAt 264940000000000000 1 1069 :=
  PineFinal16.low
end ProximityPrize.Benchmark
