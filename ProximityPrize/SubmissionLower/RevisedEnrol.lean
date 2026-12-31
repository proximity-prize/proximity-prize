import ProximityPrize.SubmissionLower.RevisedRegister
import ProximityPrize.SubmissionLower.RevisedCash
import ProximityPrize.SubmissionLower.RevisedBases
import ProximityPrize.SubmissionLower.RevisedTotals
import ProximityPrize.SubmissionLower.QuinticFlight
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
set_option Elab.async false
set_option linter.all false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Dual
open scoped Classical
variable{N:Net Ω (Fin 5)}{C:ℕ}{E:ℚ}
variable{g:Decoders}{w:K}{Γ Δ:Finset K}{cut:K→Ideal R}{i j:Bin}
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
def nodeDebit(N:Net Ω (Fin 5))(C:ℕ)(i:Bin)(E:ℚ)(a:Ideal R):=
 firstProjection.payment E (value 170000)
  (closeTime i N C (seating N C i a)-value 215000) a (rankKid a)
def posted(p:Projection)(E:ℚ)(P:Ideal R):=
 if P= ⊥ then 0 else p.actual E (isAxis P) P
def reserveAt(E:ℚ)(P:Ideal R):=
 586300000000*posted firstProjection E P+41700000000*posted secondProjection E P
def adjustment(N:Net Ω (Fin 5))(C:ℕ)(i:Bin)(A:Ideal R):=
 if rankKid A=1 then surfaceLoss A else lineError A (closeTime i N C (seating N C i A))
def chargedAt(N:Net Ω (Fin 5))(C:ℕ)(i:Bin)(E:ℚ)(Δ:Finset K)
  (cut:K→Ideal R)(P:Ideal R):=
 reserveAt E P + ∑A∈mine (kids Δ cut) (seating N C i) P,adjustment N C i A
def netSamples(n:ℕ)(debit:ℚ):=
 max 0 (((n:ℚ)-max 0 debit)/Settlement.scale)
theorem netSamples_le(n:ℕ)(debit:ℚ):netSamples n debit≤(n:ℚ)/Settlement.scale:=by
 have hs:=Settlement.Frame.scale_pos
 exact max_le (by positivity)
  (div_le_div_of_nonneg_right (sub_le_self _ (le_max_left ..)) hs.le)
theorem netSamples_paid(n:ℕ){debit:ℚ}(hd:0≤debit):
  (n:ℚ)≤netSamples n debit*Settlement.scale+debit:=by
 rw[←sub_le_iff_le_add,←div_le_iff₀ Settlement.Frame.scale_pos]
 unfold netSamples
 rw[max_eq_right hd]
 exact le_max_right ..
/-- Group the multiplicity, time and two section degrees at the same prime.
    The extra element accounts for children without a threefold parent. -/
def registerRow(N:Net Ω (Fin 5))(C:ℕ)(i:Bin)(E:ℚ)(Δ:Finset K)(cut:K→Ideal R)
  (pick:Ideal R→Family)(P:Ideal R):Entry where
 family:=if P= ⊥ then .base else pick P
 t:=closeTime i N C P
 N:=netSamples (fiber Δ (home N C i cut) P).card (chargedAt N C i E Δ cut P)
 Q:= ∑A∈mine (kids Δ cut) (seating N C i) P,nodeDebit N C i E A
 G:=if P= ⊥ then 0 else multiplier (isAxis P) E*degreeG P
 H:=if P= ⊥ then 0 else firstProjection.actual E (isAxis P) P
 J:=if P= ⊥ then 0 else secondProjection.actual E (isAxis P) P
namespace Regular
variable(q:Regular N C i j g w Γ Δ cut)(E:ℚ)(pick:Ideal R→Family)
include q
theorem credit_total:
  (∑P∈sponsors N C i Δ cut,(registerRow N C i E Δ cut pick P).Q) =
   q.children.due firstProjection E:=by
 have seats:∀A∈kids Δ cut,seating N C i A∈sponsors N C i Δ cut:=by
  intro A ha
  obtain⟨z,hz,rfl⟩:=mem_image.mp (mem_filter.mp ha).1
  exact mem_insert_of_mem (mem_image_of_mem (home N C i cut) hz)
 rw[←q.node_paid]
 exact sum_fiberwise_of_maps_to seats (nodeDebit N C i E)
end Regular
end Iris71.Certificate.Corridor.Section
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Dual
open scoped Classical
variable{N:Net Ω (Fin 5)}{C:ℕ}{E:ℚ}
variable{g:Decoders}{w:K}{Γ Δ:Finset K}{cut:K→Ideal R}{i j:Bin}
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
namespace Regular
variable(q:Regular N C i j g w Γ Δ cut)(E:ℚ)(pick:Ideal R→Family)
include q
theorem register(gap:i.gap≤j.gap):
  Register N C E i (sponsors N C i Δ cut) isAxis (registerRow N C i E Δ cut pick) where
 time:=by
  intro P _
  change value 215000≤closeTime i N C P
  unfold closeTime
  split
  · exact(show value 215000≤value 900000 by norm_num[value,rat]).trans q.time.le
  exact le_max_left _ _
 stop:=by
  intro P hp
  by_cases hn:P= ⊥
  · change closeTime i N C P≤_
    rw[closeTime,ite_eq_left hn]
  exact(q.sponsor hp hn).2.2
 samples:=by
  intro P _
  exact le_max_left ..
 idle:=by
  intro P _ he
  simp only[registerRow,ite_eq_left he,and_self]
 parent:=fun P hp hn=>(q.sponsor hp hn).1
 start:=by
  intro P hp hn
  obtain⟨ht,ho⟩:=(q.sponsor hp hn).2.1
  exact⟨ht,fun A ha hP hd=>(add_le_add le_rfl (Dual.val_le.mpr gap)).trans (ho A ha hP hd)⟩
 jet:=fun _ _ hn=>if_neg hn
 first:=fun _ _ hn=>if_neg hn
 second:=fun _ _ hn=>if_neg hn
end Regular
end Iris71.Certificate.Corridor.Section
end
end
