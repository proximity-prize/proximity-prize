import ProximityPrize.SubmissionLower.Arc180
import ProximityPrize.SubmissionLower.BevelComplete
import ProximityPrize.SubmissionLower.BevelChord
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
theorem through955 : GoalPacket7101.ExcludeAt 245700000000000000 1 955 := by
  intro r g t B V F a w h hn hm lo hi
  have hd : 131071+B.natDegree-a≤132029 := by omega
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

  have hs : Aster71.Contact.Fits fam 132029 := fun z hz => (h.degree z hz).trans hd
  obtain ⟨P,hp,_⟩ := new_seed (E:=E) ρ fam (fun {z} hz => hs z hz) hn
  obtain ⟨q⟩ := realized (E:=E) Biv.sources ρ fam (fun {z} hz => hs z hz)
  obtain ⟨H,src,hh⟩ := Inlet.short_branch (E:=E) ρ fam hs hp q (hp.small_start q hp.degree hp.order)
  exact τ.options src hh (Swell.bounds hh.band).2.2.2.1 (Swell.common_plans hh.band)
end Aster71
end
