import ProximityPrize.SubmissionLower.Bridge7101
import ProximityPrize.SubmissionLower.Arc196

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

def Unresolved (fam : Family) (d : ℕ) : Prop :=
  ∃ R H : Form baseK, Inlet embedK fam R extK ∧ First fam (fieldJet extK embedK fam) R H ∧
     ShortPick fam (fieldJet extK embedK fam) R H ∧
     ((PrimeCase fam (fieldJet extK embedK fam) R H ∧
       Swell.Bank.level H.totalDegree (Raw.index H) < d) ∨
      (892 < d ∧ Source embedK fam R extK ∧ MaximalHit fam (fieldJet extK embedK fam) R H ∧
       crest H.totalDegree (Raw.index H)))

set_option maxHeartbeats 1500000 in
theorem residual_chord {fam : Family} {B V : Polynomial K} {F : Decoders} {a : ℕ} {w : K}
    (h : Chord fam.r fam.g fam.labels B V F a w)
    (lo : a+1≤B.natDegree) (hi : B.natDegree≤a+940) :
    Unresolved fam (B.natDegree-a) := by
  let k := AlgebraicClosure K
  let ρ := algebraMap K k
  let E := FractionRing (Polynomial k)
  let _ : CharP k 2130706433 := charP_of_injective_ringHom ρ.injective 2130706433
  let _ : CharP E 2130706433 :=
    charP_of_injective_ringHom (lifted E (F:=k)).injective 2130706433
  let _ : Infinite E := Infinite.of_injective (algebraMap (Polynomial k) E)
    (IsFractionRing.injective ..)
  obtain ⟨D,hD,τ⟩ := Swell.exact_trace (fam:=fam) ρ h lo hi
  have stop {R H : Form k} (g : Inlet ρ fam R E) (hh : PrimeCase fam (fieldJet E ρ fam) R H) :
      Swell.Bank.level H.totalDegree (Raw.index H) < B.natDegree-a :=
    lt_of_not_ge (fun hx => τ.halt g hh (Swell.bounds hh.band).2.2.2.1 (hD.trans_le hx))
  by_cases hd : B.natDegree ≤ a+892
  · have ht : Contact.Fits fam 131963 := fun z hz => (h.degree z hz).trans (by omega)
    obtain ⟨R,H,src,h',pick,hh⟩ := Inlet.short_branch (E:=E) ρ fam ht
    exact ⟨R,H,src,h',pick,.inl ⟨hh,stop src hh⟩⟩
  obtain ⟨R,H,g,h',pick,hc⟩ := main_alternatives (E:=E) ρ fam
  have src : Inlet ρ fam R E := ⟨g.seed,g.table⟩
  refine ⟨R,H,src,h',fun G hG _ => pick G hG,?_⟩
  rcases hc with hh|hc
  · exact .inl ⟨hh,stop src hh⟩
  exact .inr ⟨by omega,g,pick,hc⟩

theorem Unresolved.lower {fam : Family} {d : ℕ} (h : Unresolved fam d) : 571 ≤ d := by
  obtain ⟨R,H,_,_,_,⟨_,h⟩|⟨h,_⟩⟩ := h
  · exact Nat.succ_le_of_lt (lt_of_le_of_lt (Swell.bank_min _ _) h)
  omega

def Bands : Prop :=
  ∀ {fam : Family} {B V : Polynomial K} {F : Decoders} {a : ℕ} {w : K},
    Chord fam.r fam.g fam.labels B V F a w →
    a+571≤B.natDegree → B.natDegree≤a+940 → Unresolved fam (B.natDegree-a) → False

theorem through570 : GoalPacket7101.Exclude 1 570 := by
  intro r g t B V F a w h hn hm lo hi
  have hd : 131071+B.natDegree-a≤132011 := by omega
  let fam : Family := ⟨r,g,t,hn,hm,fun {_} hz => (h.degree _ hz).trans hd,h.inj⟩
  have := (residual_chord (fam:=fam) h lo (by omega)).lower
  omega

theorem small_of_bands (stop : Bands) : GoalPacket7101.Low := by
  intro r g t B V F a w h hn hm lo hi
  have hd : 131071+B.natDegree-a≤132011 := by omega
  let fam : Family := ⟨r,g,t,hn,hm,fun {_} hz => (h.degree _ hz).trans hd,h.inj⟩
  have hr := residual_chord (fam:=fam) h lo hi
  exact stop (fam:=fam) h (by have := hr.lower;omega) hi hr
end Aster71
end

theorem Koala7101.claim_of_bands (stop : Aster71.Bands) :
    ProximityPrize.Benchmark.ProtocolClaim 7101 566 1773 :=
  Koala7101.claim_of_low (Aster71.small_of_bands stop)
