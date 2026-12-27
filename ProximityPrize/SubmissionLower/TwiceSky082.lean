import ProximityPrize.SubmissionLower.TwiceQuartzPlans0
import ProximityPrize.SubmissionLower.TwiceQuartzPlans1
import ProximityPrize.SubmissionLower.TwiceQuartzPlans2
set_option linter.all false
set_option Elab.async false
namespace Twice
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71.Pressure.Deck.Adjust.Round
theorem pay1 {v : Profile} {r1 : Row} (hc : v.Condition)
    (h1 : r1.Holds v) (k1 : ℕ)
    (ok : (r1.times k1).check = true := by decide +kernel) : False :=
  Row.reject (Row.bounded hc) (Row.mul h1 k1) ok

theorem pay2 {v : Profile} {r1 r2 : Row} (hc : v.Condition)
    (h1 : r1.Holds v) (k1 : ℕ) (h2 : r2.Holds v) (k2 : ℕ)
    (ok : (Row.add (r1.times k1) (r2.times k2)).check = true := by decide +kernel) : False :=
  Row.reject (Row.bounded hc) (Row.sum (Row.mul h1 k1) (Row.mul h2 k2)) ok

theorem pay3 {v : Profile} {r1 r2 r3 : Row} (hc : v.Condition)
    (h1 : r1.Holds v) (k1 : ℕ) (h2 : r2.Holds v) (k2 : ℕ) (h3 : r3.Holds v) (k3 : ℕ)
    (ok : (Row.add (r1.times k1) (Row.add (r2.times k2) (r3.times k3))).check = true := by decide +kernel) : False :=
  Row.reject (Row.bounded hc) (Row.sum (Row.mul h1 k1) (Row.sum (Row.mul h2 k2) (Row.mul h3 k3))) ok

theorem pay4 {v : Profile} {r1 r2 r3 r4 : Row} (hc : v.Condition)
    (h1 : r1.Holds v) (k1 : ℕ) (h2 : r2.Holds v) (k2 : ℕ) (h3 : r3.Holds v) (k3 : ℕ) (h4 : r4.Holds v) (k4 : ℕ)
    (ok : (Row.add (Row.add (r1.times k1) (r2.times k2)) (Row.add (r3.times k3) (r4.times k4))).check = true := by decide +kernel) : False :=
  Row.reject (Row.bounded hc) (Row.sum (Row.sum (Row.mul h1 k1) (Row.mul h2 k2)) (Row.sum (Row.mul h3 k3) (Row.mul h4 k4))) ok

theorem pay5 {v : Profile} {r1 r2 r3 r4 r5 : Row} (hc : v.Condition)
    (h1 : r1.Holds v) (k1 : ℕ) (h2 : r2.Holds v) (k2 : ℕ) (h3 : r3.Holds v) (k3 : ℕ) (h4 : r4.Holds v) (k4 : ℕ) (h5 : r5.Holds v) (k5 : ℕ)
    (ok : (Row.add (Row.add (r1.times k1) (r2.times k2)) (Row.add (r3.times k3) (Row.add (r4.times k4) (r5.times k5)))).check = true := by decide +kernel) : False :=
  Row.reject (Row.bounded hc) (Row.sum (Row.sum (Row.mul h1 k1) (Row.mul h2 k2)) (Row.sum (Row.mul h3 k3) (Row.sum (Row.mul h4 k4) (Row.mul h5 k5)))) ok

theorem pay6 {v : Profile} {r1 r2 r3 r4 r5 r6 : Row} (hc : v.Condition)
    (h1 : r1.Holds v) (k1 : ℕ) (h2 : r2.Holds v) (k2 : ℕ) (h3 : r3.Holds v) (k3 : ℕ) (h4 : r4.Holds v) (k4 : ℕ) (h5 : r5.Holds v) (k5 : ℕ) (h6 : r6.Holds v) (k6 : ℕ)
    (ok : (Row.add (Row.add (r1.times k1) (Row.add (r2.times k2) (r3.times k3))) (Row.add (r4.times k4) (Row.add (r5.times k5) (r6.times k6)))).check = true := by decide +kernel) : False :=
  Row.reject (Row.bounded hc) (Row.sum (Row.sum (Row.mul h1 k1) (Row.sum (Row.mul h2 k2) (Row.mul h3 k3))) (Row.sum (Row.mul h4 k4) (Row.sum (Row.mul h5 k5) (Row.mul h6 k6)))) ok

theorem pay7 {v : Profile} {r1 r2 r3 r4 r5 r6 r7 : Row} (hc : v.Condition)
    (h1 : r1.Holds v) (k1 : ℕ) (h2 : r2.Holds v) (k2 : ℕ) (h3 : r3.Holds v) (k3 : ℕ) (h4 : r4.Holds v) (k4 : ℕ) (h5 : r5.Holds v) (k5 : ℕ) (h6 : r6.Holds v) (k6 : ℕ) (h7 : r7.Holds v) (k7 : ℕ)
    (ok : (Row.add (Row.add (r1.times k1) (Row.add (r2.times k2) (r3.times k3))) (Row.add (Row.add (r4.times k4) (r5.times k5)) (Row.add (r6.times k6) (r7.times k7)))).check = true := by decide +kernel) : False :=
  Row.reject (Row.bounded hc) (Row.sum (Row.sum (Row.mul h1 k1) (Row.sum (Row.mul h2 k2) (Row.mul h3 k3))) (Row.sum (Row.sum (Row.mul h4 k4) (Row.mul h5 k5)) (Row.sum (Row.mul h6 k6) (Row.mul h7 k7)))) ok

theorem pay8 {v : Profile} {r1 r2 r3 r4 r5 r6 r7 r8 : Row} (hc : v.Condition)
    (h1 : r1.Holds v) (k1 : ℕ) (h2 : r2.Holds v) (k2 : ℕ) (h3 : r3.Holds v) (k3 : ℕ) (h4 : r4.Holds v) (k4 : ℕ) (h5 : r5.Holds v) (k5 : ℕ) (h6 : r6.Holds v) (k6 : ℕ) (h7 : r7.Holds v) (k7 : ℕ) (h8 : r8.Holds v) (k8 : ℕ)
    (ok : (Row.add (Row.add (Row.add (r1.times k1) (r2.times k2)) (Row.add (r3.times k3) (r4.times k4))) (Row.add (Row.add (r5.times k5) (r6.times k6)) (Row.add (r7.times k7) (r8.times k8)))).check = true := by decide +kernel) : False :=
  Row.reject (Row.bounded hc) (Row.sum (Row.sum (Row.sum (Row.mul h1 k1) (Row.mul h2 k2)) (Row.sum (Row.mul h3 k3) (Row.mul h4 k4))) (Row.sum (Row.sum (Row.mul h5 k5) (Row.mul h6 k6)) (Row.sum (Row.mul h7 k7) (Row.mul h8 k8)))) ok

theorem pay9 {v : Profile} {r1 r2 r3 r4 r5 r6 r7 r8 r9 : Row} (hc : v.Condition)
    (h1 : r1.Holds v) (k1 : ℕ) (h2 : r2.Holds v) (k2 : ℕ) (h3 : r3.Holds v) (k3 : ℕ) (h4 : r4.Holds v) (k4 : ℕ) (h5 : r5.Holds v) (k5 : ℕ) (h6 : r6.Holds v) (k6 : ℕ) (h7 : r7.Holds v) (k7 : ℕ) (h8 : r8.Holds v) (k8 : ℕ) (h9 : r9.Holds v) (k9 : ℕ)
    (ok : (Row.add (Row.add (Row.add (r1.times k1) (r2.times k2)) (Row.add (r3.times k3) (r4.times k4))) (Row.add (Row.add (r5.times k5) (r6.times k6)) (Row.add (r7.times k7) (Row.add (r8.times k8) (r9.times k9))))).check = true := by decide +kernel) : False :=
  Row.reject (Row.bounded hc) (Row.sum (Row.sum (Row.sum (Row.mul h1 k1) (Row.mul h2 k2)) (Row.sum (Row.mul h3 k3) (Row.mul h4 k4))) (Row.sum (Row.sum (Row.mul h5 k5) (Row.mul h6 k6)) (Row.sum (Row.mul h7 k7) (Row.sum (Row.mul h8 k8) (Row.mul h9 k9))))) ok
end Quartz71.Pressure.Deck.Adjust.Round
end

end Twice
