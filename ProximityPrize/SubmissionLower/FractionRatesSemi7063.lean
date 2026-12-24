import ProximityPrize.SubmissionLower.FractionRatesExact7063
import ProximityPrize.SubmissionLower.UltraFractionSemi
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
namespace Koala7054.Rect.Ladder.Route
open Koala7000.IsolatedJet22J (p7000)
def volume3Semi (s : Suite) (ss tt n : ℕ) :=
  nextCost ss tt n * nextCost ss tt (n-s.p.i) * nextCost ss tt (n-s.p.j)
def volume4Semi (s : Suite) (ss tt : ℕ) :=
  volume3Semi s ss tt s.p.m * nextCost ss tt (s.p.m-s.n)

structure RateListSemi (s : Suite) (ss tt : ℕ) : Prop where
  sspos : 0 < ss
  ttpos : 0 < tt
  gate : 10001*ss^2*tt*s.mu ≤ 10000*volume3Semi s ss tt s.start
  short : s.p.tri 0 index < s.mu*(p7000*(2*index))
  wide : 0 < s.w₂
  sl : 10001*s.w₂ ≤ 10000*((s.p.j+1)*(s.p.j+1-s.p.i))
  trim : s.p.slice index ≤ s.w₂*(2*index*140)
  clear : s.p.horizon < s.w₂*p7000
  side : 10001*ss^2*tt*s.col ≤ 10000*volume3Semi s ss tt s.n
  space : s.p.tri 0 0 < s.col*p7000
  ceiling : 10001*ss*tt^2*s.w₃ ≤ 10000*volume3Semi s ss tt s.n
  tailp : 0 < s.tail
  last : 10001*ss^3*tt*s.tail ≤ 10000*volume4Semi s ss tt
  thinp : 0 < s.thin
  thin : 10001*ss^4*s.thin ≤ 10000*volume4Semi s ss tt
  total : 10001*ss^2*tt^2*s.eta ≤ 10000*volume4Semi s ss tt
  etap : 0 < s.eta
  rescue : s.eta ≤ s.w₃*(s.extra+1)

def RateListSemi.run (s : Suite) (ss tt : ℕ) : Bool :=
  (decide (0 < ss) && decide (0 < tt)) &&
  ((((decide (10001*ss^2*tt*s.mu ≤ 10000*volume3Semi s ss tt s.start) &&
    decide (s.p.tri 0 index < s.mu*(p7000*(2*index)))) &&
    (decide (0 < s.w₂) &&
    decide (10001*s.w₂ ≤ 10000*((s.p.j+1)*(s.p.j+1-s.p.i))))) &&
    ((decide (s.p.slice index ≤ s.w₂*(2*index*140)) &&
    decide (s.p.horizon < s.w₂*p7000)) &&
    (decide (10001*ss^2*tt*s.col ≤ 10000*volume3Semi s ss tt s.n) &&
    decide (s.p.tri 0 0 < s.col*p7000)))) &&
    (((decide (10001*ss*tt^2*s.w₃ ≤ 10000*volume3Semi s ss tt s.n) &&
    decide (0 < s.tail)) &&
    (decide (10001*ss^3*tt*s.tail ≤ 10000*volume4Semi s ss tt) &&
    decide (0 < s.thin))) &&
    ((decide (10001*ss^4*s.thin ≤ 10000*volume4Semi s ss tt) &&
    decide (10001*ss^2*tt^2*s.eta ≤ 10000*volume4Semi s ss tt)) &&
    (decide (0 < s.eta) &&
    decide (s.eta ≤ s.w₃*(s.extra+1))))))

lemma RateListSemi.ok (s : Suite) (ss tt : ℕ) (h : RateListSemi.run s ss tt = true) : RateListSemi s ss tt := by
  simp only [RateListSemi.run,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨sspos,ttpos⟩,⟨⟨⟨⟨gate,short⟩,⟨wide,sl⟩⟩,⟨⟨trim,clear⟩,⟨side,space⟩⟩⟩,⟨⟨⟨ceiling,tailp⟩,⟨last,thinp⟩⟩,⟨⟨thin,total⟩,⟨etap,rescue⟩⟩⟩⟩⟩ := h
  exact ⟨sspos,ttpos,gate,short,wide,sl,trim,clear,side,space,ceiling,tailp,last,thinp,thin,total,etap,rescue⟩


end Koala7054.Rect.Ladder.Route
