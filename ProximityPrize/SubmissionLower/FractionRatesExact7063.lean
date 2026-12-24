import ProximityPrize.SubmissionLower.BookRectMetricRouteIso7054
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
namespace Koala7054.Rect.Ladder.Route
open Koala7000.IsolatedJet22J (p7000)
def volume3Exact (s : Suite) (tt n : ℕ) :=
  (tt*n+1)*(tt*(n-s.p.i)+1)*(tt*(n-s.p.j)+1)
def volume4Exact (s : Suite) (tt : ℕ) :=
  volume3Exact s tt s.p.m * (tt*(s.p.m-s.n)+1)

structure RateListExact (s : Suite) (ss tt : ℕ) : Prop where
  sspos : 0 < ss
  ttpos : 0 < tt
  gate : 10001*ss^2*tt*s.mu ≤ 10000*volume3Exact s tt s.start
  short : s.p.tri 0 index < s.mu*(p7000*(2*index))
  wide : 0 < s.w₂
  sl : 10001*s.w₂ ≤ 10000*((s.p.j+1)*(s.p.j+1-s.p.i))
  trim : s.p.slice index ≤ s.w₂*(2*index*140)
  clear : s.p.horizon < s.w₂*p7000
  side : 10001*ss^2*tt*s.col ≤ 10000*volume3Exact s tt s.n
  space : s.p.tri 0 0 < s.col*p7000
  ceiling : 10001*ss*tt^2*s.w₃ ≤ 10000*volume3Exact s tt s.n
  tailp : 0 < s.tail
  last : 10001*ss^3*tt*s.tail ≤ 10000*volume4Exact s tt
  thinp : 0 < s.thin
  thin : 10001*ss^4*s.thin ≤ 10000*volume4Exact s tt
  total : 10001*ss^2*tt^2*s.eta ≤ 10000*volume4Exact s tt
  etap : 0 < s.eta
  rescue : s.eta ≤ s.w₃*(s.extra+1)

def RateListExact.run (s : Suite) (ss tt : ℕ) : Bool :=
  (decide (0 < ss) && decide (0 < tt)) &&
  ((((decide (10001*ss^2*tt*s.mu ≤ 10000*volume3Exact s tt s.start) &&
    decide (s.p.tri 0 index < s.mu*(p7000*(2*index)))) &&
    (decide (0 < s.w₂) &&
    decide (10001*s.w₂ ≤ 10000*((s.p.j+1)*(s.p.j+1-s.p.i))))) &&
    ((decide (s.p.slice index ≤ s.w₂*(2*index*140)) &&
    decide (s.p.horizon < s.w₂*p7000)) &&
    (decide (10001*ss^2*tt*s.col ≤ 10000*volume3Exact s tt s.n) &&
    decide (s.p.tri 0 0 < s.col*p7000)))) &&
    (((decide (10001*ss*tt^2*s.w₃ ≤ 10000*volume3Exact s tt s.n) &&
    decide (0 < s.tail)) &&
    (decide (10001*ss^3*tt*s.tail ≤ 10000*volume4Exact s tt) &&
    decide (0 < s.thin))) &&
    ((decide (10001*ss^4*s.thin ≤ 10000*volume4Exact s tt) &&
    decide (10001*ss^2*tt^2*s.eta ≤ 10000*volume4Exact s tt)) &&
    (decide (0 < s.eta) &&
    decide (s.eta ≤ s.w₃*(s.extra+1))))))

lemma RateListExact.ok (s : Suite) (ss tt : ℕ) (h : RateListExact.run s ss tt = true) : RateListExact s ss tt := by
  simp only [RateListExact.run,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨sspos,ttpos⟩,⟨⟨⟨⟨gate,short⟩,⟨wide,sl⟩⟩,⟨⟨trim,clear⟩,⟨side,space⟩⟩⟩,⟨⟨⟨ceiling,tailp⟩,⟨last,thinp⟩⟩,⟨⟨thin,total⟩,⟨etap,rescue⟩⟩⟩⟩⟩ := h
  exact ⟨sspos,ttpos,gate,short,wide,sl,trim,clear,side,space,ceiling,tailp,last,thinp,thin,total,etap,rescue⟩


lemma exact_rate_bound {ss tt r vol k extra : ℕ} (ht : 0 < tt) (hv : 0 < vol)
    (h : 10001*ss^k*tt^extra*r ≤ 10000*vol) :
    (ss:ℚ)^k*(tt:ℚ)^extra*r < (vol:ℚ) := by
  have hq : (10001:ℚ)*(ss:ℚ)^k*(tt:ℚ)^extra*r ≤ 10000*vol := by exact_mod_cast h
  have hp : 0 < (vol:ℚ) := Nat.cast_pos.mpr hv
  linarith only [hq,hp]

end Koala7054.Rect.Ladder.Route
