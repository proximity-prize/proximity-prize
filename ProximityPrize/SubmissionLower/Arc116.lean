import ProximityPrize.SubmissionLower.Arc065
import ProximityPrize.SubmissionLower.Arc066
import ProximityPrize.SubmissionLower.Arc067
import ProximityPrize.SubmissionLower.Arc068
import ProximityPrize.SubmissionLower.Arc069
import ProximityPrize.SubmissionLower.Arc070
import ProximityPrize.SubmissionLower.Arc071
import ProximityPrize.SubmissionLower.Arc072
import ProximityPrize.SubmissionLower.Arc073
import ProximityPrize.SubmissionLower.Arc074
import ProximityPrize.SubmissionLower.Arc075
import ProximityPrize.SubmissionLower.Arc076
import ProximityPrize.SubmissionLower.Arc077
import ProximityPrize.SubmissionLower.Arc078
import ProximityPrize.SubmissionLower.Arc079
import ProximityPrize.SubmissionLower.Arc080
import ProximityPrize.SubmissionLower.Arc081
import ProximityPrize.SubmissionLower.Arc082
import ProximityPrize.SubmissionLower.Arc083
import ProximityPrize.SubmissionLower.Arc084
import ProximityPrize.SubmissionLower.Arc085
import ProximityPrize.SubmissionLower.Arc086
import ProximityPrize.SubmissionLower.Arc087
import ProximityPrize.SubmissionLower.Arc088
import ProximityPrize.SubmissionLower.Arc089
import ProximityPrize.SubmissionLower.Arc090
import ProximityPrize.SubmissionLower.Arc091
import ProximityPrize.SubmissionLower.Arc092
import ProximityPrize.SubmissionLower.Arc093
import ProximityPrize.SubmissionLower.Arc094
import ProximityPrize.SubmissionLower.Arc095
import ProximityPrize.SubmissionLower.Arc115

set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset Biv
def day65 : {W : Trial // W.Checked} := ⟨retry65, Pass65.retry65_checked⟩
def day66 : {W : Trial // W.Checked} := ⟨retry66, Pass66.retry66_checked⟩
def day67 : {W : Trial // W.Checked} := ⟨retry67, Pass67.retry67_checked⟩
def day68 : {W : Trial // W.Checked} := ⟨retry68, Pass68.retry68_checked⟩
def day69 : {W : Trial // W.Checked} := ⟨retry69, Pass69.retry69_checked⟩
def day70 : {W : Trial // W.Checked} := ⟨retry70, Pass70.retry70_checked⟩
def day71 : {W : Trial // W.Checked} := ⟨retry71, Pass71.retry71_checked⟩
def day72 : {W : Trial // W.Checked} := ⟨retry72, Pass72.retry72_checked⟩
def day73 : {W : Trial // W.Checked} := ⟨retry73, Pass73.retry73_checked⟩
def day74 : {W : Trial // W.Checked} := ⟨retry74, Pass74.retry74_checked⟩
def day75 : {W : Trial // W.Checked} := ⟨retry75, Pass75.retry75_checked⟩
def day76 : {W : Trial // W.Checked} := ⟨retry76, Pass76.retry76_checked⟩
def day77 : {W : Trial // W.Checked} := ⟨retry77, Pass77.retry77_checked⟩
def day78 : {W : Trial // W.Checked} := ⟨retry78, Pass78.retry78_checked⟩
def day79 : {W : Trial // W.Checked} := ⟨retry79, Pass79.retry79_checked⟩
def day80 : {W : Trial // W.Checked} := ⟨retry80, Pass80.retry80_checked⟩
def day81 : {W : Trial // W.Checked} := ⟨retry81, Pass81.retry81_checked⟩
def day82 : {W : Trial // W.Checked} := ⟨retry82, Pass82.retry82_checked⟩
def day83 : {W : Trial // W.Checked} := ⟨retry83, Pass83.retry83_checked⟩
def day84 : {W : Trial // W.Checked} := ⟨retry84, Pass84.retry84_checked⟩
def day85 : {W : Trial // W.Checked} := ⟨retry85, Pass85.retry85_checked⟩
def day86 : {W : Trial // W.Checked} := ⟨retry86, Pass86.retry86_checked⟩
def day87 : {W : Trial // W.Checked} := ⟨retry87, Pass87.retry87_checked⟩
def day88 : {W : Trial // W.Checked} := ⟨retry88, Pass88.retry88_checked⟩
def dusk89 : {V : Trial // goodLast V} := ⟨retry89, Pass89.retry89_checked, by decide +kernel⟩
def dusk90 : {V : Trial // goodLast V} := ⟨retry90, Pass90.retry90_checked, by decide +kernel⟩
def dusk91 : {V : Trial // goodLast V} := ⟨retry91, Pass91.retry91_checked, by decide +kernel⟩
def dusk92 : {V : Trial // goodLast V} := ⟨retry92, Pass92.retry92_checked, by decide +kernel⟩
def dusk93 : {V : Trial // goodLast V} := ⟨retry93, Pass93.retry93_checked, by decide +kernel⟩
def dusk94 : {V : Trial // goodLast V} := ⟨retry94, Pass94.retry94_checked, by decide +kernel⟩
def dusk95 : {V : Trial // goodLast V} := ⟨retry95, Pass95.retry95_checked, by decide +kernel⟩

def day (b u : ℕ) : {W : Trial // W.Checked} :=
  if u=5 then (if b≤6 then day65 else if b≤9 then day66 else if b≤12 then day67 else if b≤15 then day68 else day69) else
  if u=6 then (if b≤5 then day70 else if b≤7 then day71 else if b≤8 then day72 else if b≤9 then day73 else if b≤10 then day74 else if b≤11 then day75 else if b≤12 then day76 else if b≤13 then day77 else if b≤15 then day78 else day79) else
  if u=7 then (if b≤7 then day80 else if b≤14 then day81 else day82) else
  if u=8 then (if b≤8 then day83 else if b≤15 then day84 else day85) else
  if u=9 then (if b≤10 then day86 else day87) else
  (day88)

def dusk (b u : ℕ) : {V : Trial // goodLast V} :=
  if u=8 then (if b≤19 then dusk89 else dusk90) else
  if u=9 then (if b≤16 then dusk91 else dusk92) else
  if u=10 then (if b≤13 then dusk93 else dusk94) else
  (dusk95)

def priceBand (b u : ℕ) : ℕ :=
  if u=5 then (if b≤6 then 755 else if b≤7 then 703 else if b≤9 then 569 else if b≤12 then 972 else if b≤15 then 1106 else 1211) else
  if u=6 then (if b≤5 then 810 else if b≤7 then 1071 else if b≤8 then 1134 else if b≤9 then 1158 else if b≤10 then 1189 else if b≤11 then 1221 else if b≤12 then 1245 else if b≤15 then 1252 else 1268) else
  if u=7 then (if b≤7 then 1153 else if b≤14 then 1239 else 1278) else
  if u=8 then (if b≤8 then 1233 else if b≤15 then 1264 else 1295) else
  if u=9 then (if b≤10 then 1251 else 1289) else
  (1283)

def income (b u : ℕ) : ℕ := (priceBand b u + 450) * 100000000000000
def night (b u e v : ℕ) : Trial := (dusk (b+e) (u+v)).val
def schedule (b u : ℕ) :=
  passesI (day b u).val (night b u) b u (income b u) = true ∧
  (u=5 → graphI b u (income b u) (decide (b≤13))) ∧
  Below b u (201+b) (85+u) (income b u)
instance {b u : ℕ} : Decidable (schedule b u) := by unfold schedule; infer_instance

theorem priced5 {b : ℕ} (hl : 2 ≤ b) (hu : b ≤ 18) : schedule b 5 := by
  interval_cases b
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem priced6 {b : ℕ} (hl : 2 ≤ b) (hu : b ≤ 20) : schedule b 6 := by
  interval_cases b
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem priced7 {b : ℕ} (hl : 3 ≤ b) (hu : b ≤ 21) : schedule b 7 := by
  interval_cases b
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem priced8 {b : ℕ} (hl : 3 ≤ b) (hu : b ≤ 22) : schedule b 8 := by
  interval_cases b
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem priced9 {b : ℕ} (hl : 3 ≤ b) (hu : b ≤ 21) : schedule b 9 := by
  interval_cases b
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem priced10 {b : ℕ} (hl : 6 ≤ b) (hu : b ≤ 16) : schedule b 10 := by
  interval_cases b
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem priced {b u : ℕ} (hg : narrow b u) : schedule b u := by
  rcases hg with h|h|h|h|h|h <;> obtain ⟨rfl,hl,hu⟩ := h
  · exact priced5 hl hu
  · exact priced6 hl hu
  · exact priced7 hl hu
  · exact priced8 hl hu
  · exact priced9 hl hu
  exact priced10 hl hu

def core (b u : ℕ) := narrow b u ∧ (u=5 → 14≤b)

end Aster71.Tests
end

section
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census ProximityPrize.Benchmark Koala73.Protocol Tests
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {E : Type} [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {fam : Family} {ρ : K →+* k} {R H : Form k}

local notation "jets" => fieldJet E ρ fam
structure PrimeCase (fam : Family) (y : K → Coord → E) (R H : Form k) : Prop
    extends Rich fam y R H (income H.totalDegree (Raw.index H)) where
  band : core H.totalDegree (Raw.index H)
  mixed : Raw.index H = 5 → mixedLead E H
  high : slice H.totalDegree (Raw.index H) (201+H.totalDegree) (85+Raw.index H) <
    income H.totalDegree (Raw.index H)

theorem priced_prime (src : Source ρ fam R E)
    (h : First fam jets R H) (pick : MaximalHit fam jets R H)
    (hg : narrow H.totalDegree (Raw.index H)) :
    PrimeCase fam jets R H := by
  obtain ⟨q⟩ := src.table
  obtain ⟨test,graph,high⟩ := priced hg
  have hr := amplify src h pick (day _ _).property (fun e v => (dusk _ _).property) test
  refine ⟨hr,⟨hg,?_⟩,?_,high.sound⟩
  · intro hu
    by_contra! hsmall
    have hh := graph hu
    rw [decide_eq_true (by omega : H.totalDegree ≤ 13)] at hh
    exact hr.reject q src.seed (graph_sound hh)
  intro hu
  by_contra hx
  exact hr.large.not_ge (hr.graph q src.seed (graph_sound (graph hu)) (fun he => (hx he).elim))

theorem main_alternatives (ρ : K →+* k) (fam : Family) (hcount : 245350000000000000 = fam.labels.card) :
    ∃ R H, Source ρ fam R E ∧ First fam (fieldJet E ρ fam) R H ∧
      MaximalHit fam (fieldJet E ρ fam) R H ∧
      PrimeCase fam (fieldJet E ρ fam) R H := by
  obtain ⟨R,hr,ha⟩ := new_seed (E:=E) ρ fam hcount
  obtain ⟨q⟩ := realized (E:=E) Biv.sources ρ fam
  have src : Source ρ fam R E := ⟨hr,ha,⟨q⟩⟩
  obtain ⟨H,h,pick⟩ := hr.choose_maximum q
  refine ⟨R,H,src,h,pick,?_⟩
  rcases routes (h.remaining hr q) with hg|hg|hg|hg
  · rcases reduce_pairs hg (beyond_four src h hg) with hn|hc
    · exact priced_prime src h pick hn
    exact (grid_reject src (improve src h hg) hc le_rfl (fun _ hz => fam.degree hz)).elim
  · exact hg.elim
  · exact (h.toRich.reject q hr (graph_sound hg)).elim
  exact (grid_reject src h.toRich hg le_rfl (fun _ hz => fam.degree hz)).elim
end Aster71.Contact
end
end
