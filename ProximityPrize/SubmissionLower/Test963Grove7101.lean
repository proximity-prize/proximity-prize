import ProximityPrize.SubmissionLower.Test963Arc182
import ProximityPrize.SubmissionLower.Test963Slateord8_10
import ProximityPrize.SubmissionLower.Test963Slateord7_12
import ProximityPrize.SubmissionLower.Test963BevelComplete
import ProximityPrize.SubmissionLower.Test963BevelChord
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
theorem through963 : GoalPacket7101.ExcludeAt 250650000000000000 1 963 := by
  intro r g t B V F a w h hn hm lo hi
  have hd : 131071+B.natDegree-a≤132034 := by omega
  let fam : Family := ⟨r,g,t,by rw [← hn];decide,hm,fun {_} hz => (h.degree _ hz).trans (hd.trans (by decide)),h.inj⟩
  let k := AlgebraicClosure K
  let ρ := algebraMap K k
  let E := FractionRing (Polynomial k)
  let _ : CharP k 2130706433 := charP_of_injective_ringHom ρ.injective 2130706433
  let _ : CharP E 2130706433 :=
    charP_of_injective_ringHom (lifted E (F:=k)).injective 2130706433
  let _ : Infinite E := Infinite.of_injective (algebraMap (Polynomial k) E)
    (IsFractionRing.injective ..)
  obtain ⟨D,hD,τ⟩ := Swell.exact_trace (fam:=fam) ρ h lo (by omega)

  have hs : Aster71.Contact.Fits fam 132034 := fun z hz => (h.degree z hz).trans hd
  have hs0 : Aster71.Contact.Fits fam 132034 := fun z hz => (hs z hz).trans (by decide)
  obtain ⟨f,R,src,fit,τ',hit⟩ := entryPoint (E:=E) ρ fam hs0 hn.symm τ
  obtain ⟨H,g,hh⟩ := Inlet.short_branch src fit τ' hit
  have hsz : D.natDegree≤963 := by omega
  by_cases hm : ∃ z ∈ f.labels, MvPolynomial.eval (fieldJet E ρ f z)
      (MvPolynomial.map (algebraMap (Polynomial k) E) H) ≠ 0
  · exact τ'.tilt g hh (hsz.trans (by decide)) hm
  push Not at hm
  apply τ'.spot g hh (hsz.trans (by decide))
  refine lt_of_lt_of_le (show 250490000000000000 < f.labels.card by
    rw [←src.seed.count];decide) (Finset.card_le_card ?_)
  intro z hz
  refine (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).2 ?_
  exact ⟨hz,hm z hz⟩

end Aster71
end
