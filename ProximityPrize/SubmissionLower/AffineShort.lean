import ProximityPrize.SubmissionLower.Paid
import ProximityPrize.SubmissionLower.AffineQuota
import ProximityPrize.SubmissionLower.Gate7101
import ProximityPrize.SubmissionLower.Arc180
import ProximityPrize.SubmissionLower.BevelCards
import ProximityPrize.SubmissionLower.BevelChord
set_option linter.all false
set_option Elab.async false

set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section
namespace Affine7111
open ProximityPrize.Benchmark Aster71 Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Aster71.Raw Aster71.Tests Aster71.Contact Aster71.Layers
open scoped Classical
local notation "baseK" => AlgebraicClosure K
local notation "extK" => FractionRing (Polynomial baseK)
local notation "embedK" => algebraMap K baseK
local notation "sitesK" => fieldJet extK embedK

def Inner : Prop :=
  ∃ (fam : Family) (D : Polynomial baseK) (S : Banner.Axis baseK)
    (R H : Form baseK), Swell.Trace embedK fam D S ∧
    Source embedK fam R extK ∧ Fits fam 132050 ∧
    First fam (sitesK fam) R H ∧ ShortPick fam (sitesK fam) R H ∧
    5 ≤ Raw.index H ∧ Raw.index H ≤ 12 ∧ wideGarden H.totalDegree (Raw.index H)

theorem low (inside : ¬ Inner) :
    GoalPacket7101.ExcludeAt 250590000000000000 1 979 := by
  intro r g t B V F a w h hn hm lo hi
  have hd : 131071+B.natDegree-a≤132050 := by omega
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
  have hs : Fits fam 132050 := fun z hz => (h.degree z hz).trans hd
  obtain ⟨f,R,src,fit,τ',hit⟩ := entryPoint (E:=E) ρ fam hs hn.symm τ
  have inlet : Inlet ρ f R E := ⟨src.seed,fit,src.table⟩
  obtain ⟨q⟩ := src.table
  obtain ⟨H,rich,cap,high,pick⟩ := src.seed.start_max q hit
  rcases routes cap high with hg|hg|hg
  · have hlo := inlet.beyond_four rich pick hg
    have hh : First f (fieldJet E ρ f) R H := ⟨rich,cap,fun h => False.elim (by omega)⟩
    rcases reduce_pairs hg hlo with hn|hc
    · exact inside ⟨f,D,_,R,H,τ',src,fit,hh,pick,hlo,high,hn⟩
    exact inlet.grid_reject (inlet.improve hh hlo hg) hc le_rfl fit
  · exact rich.reject q src.seed (graph_sound hg)
  exact inlet.grid_reject rich hg le_rfl fit

theorem lower (plans : Swell.Affine.All) : GoalPacket7101.ExcludeAt 250590000000000000 1 979 := by
  apply low
  rintro ⟨f,D,S,R,H,τ,src,fit,first,pick,lo,hi,hg⟩
  let _ : CharP baseK 2130706433 := charP_of_injective_ringHom (algebraMap K baseK).injective 2130706433
  let _ : CharP extK 2130706433 :=
    charP_of_injective_ringHom (lifted extK (F:=baseK)).injective 2130706433
  let _ : Infinite extK := Infinite.of_injective (algebraMap (Polynomial baseK) extK)
    (IsFractionRing.injective ..)
  obtain ⟨G,hh⟩ := settle src fit τ first pick hg
  have g : Inlet embedK f R extK := ⟨src.seed,fit,src.table⟩
  exact τ.reject_affine g hh plans

end Affine7111

