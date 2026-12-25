import ProximityPrize.SubmissionLower.Arc180
import ProximityPrize.SubmissionLower.Arc196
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
theorem through934 : GoalPacket7101.Exclude 1 934 := by
  intro r g t B V F a w h hn hm lo hi
  have hd : 131071+B.natDegree-a≤132005 := by omega
  let fam : Family := ⟨r,g,t,by rw [← hn];decide,hm,fun {_} hz => (h.degree _ hz).trans hd,h.inj⟩
  let k := AlgebraicClosure K
  let ρ := algebraMap K k
  let E := FractionRing (Polynomial k)
  let _ : CharP k 2130706433 := charP_of_injective_ringHom ρ.injective 2130706433
  let _ : CharP E 2130706433 :=
    charP_of_injective_ringHom (lifted E (F:=k)).injective 2130706433
  let _ : Infinite E := Infinite.of_injective (algebraMap (Polynomial k) E)
    (IsFractionRing.injective ..)
  obtain ⟨D,hD,τ⟩ := Swell.exact_trace (fam:=fam) ρ h lo (by omega)

  obtain ⟨P,hp,hb,hu,_,_⟩ := flat_seed (E:=E) ρ fam hn
  obtain ⟨q⟩ := realized (E:=E) Biv.sources ρ fam
  obtain ⟨R,H,src,h',pick,hh⟩ := Inlet.short_branch (E:=E) ρ fam hp q (hp.small_start q hb hu)
  exact τ.halt src hh (Swell.bounds hh.band).2.2.2.1
end Aster71
end
