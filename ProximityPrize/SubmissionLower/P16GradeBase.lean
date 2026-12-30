import ProximityPrize.SubmissionLower.P16Fund12z1
import ProximityPrize.SubmissionLower.P16Peaks13at28
import ProximityPrize.SubmissionLower.P16Tiny7101
import ProximityPrize.SubmissionLower.P16Climb18
import ProximityPrize.SubmissionLower.P16Slateord6_19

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

def Inner : Prop :=
  ∃ (fam : Family) (D : Polynomial baseK) (S : Banner.Axis baseK)
    (R H : Form baseK), Swell.Trace embedK fam D S ∧
    Source embedK fam R extK ∧ Fits fam 132102 ∧
    PrimeCase fam (sitesK fam) R H ∧ Raw.index H ≤ 12 ∧ (Raw.index H = 12 → H.totalDegree ≤ 27)

theorem low (inside : ¬ Inner) :
    GoalPacket7101.ExcludeAt 264940000000000000 1 1030 := by
  intro r g t B V F a w h hn hm lo hi
  have hd : 131071+B.natDegree-a≤132102 := by omega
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
  have hs : Fits fam 132102 := fun z hz => (h.degree z hz).trans hd
  obtain ⟨f,R,src,fit,τ',hit⟩ := entryPoint (E:=E) ρ fam hs hn.symm τ (fun src fit tr hh => Swell.closePeak src fit tr hh)
  have inlet : Inlet ρ f R E := ⟨src.seed,fit,src.table⟩
  obtain ⟨q⟩ := src.table
  obtain ⟨H,rich,cap,high,pick⟩ := src.seed.start_rank q hit
  rcases routes cap high with hg|hg|hg|hg
  · have hlo : 5 ≤ Raw.index H := by
      by_contra! hsmall
      have hb : H.totalDegree ≤ 30 := by unfold garden at hg;omega
      have hgood := inlet.beyond_four src rich (pick.short (by omega) hb) hg
      exact hsmall.not_ge hgood
    have hh : First15 f (fieldJet E ρ f) R H := ⟨rich,cap,fun h => False.elim (by omega)⟩
    obtain ⟨G,hh⟩ := settle src fit τ' hh pick ⟨hg,hlo⟩
    by_cases hp : edgePeak G.totalDegree (Raw.index G)
    · exact Swell.closePeak src fit τ' hh hp
    have hb := hh.band
    unfold core narrow at hb
    unfold edgePeak at hp
    exact inside ⟨f,D,_,R,G,τ',src,fit,hh,by omega,by omega⟩
  · exact rich.reject q src.seed (graph_sound hg)
  · exact hg.reject src fit rich
  exact hg.2.reject src fit rich pick

end PineFinal16
end
