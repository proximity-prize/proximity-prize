import ProximityPrize.SubmissionLower.BookRectMetricRouteIso7054
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
namespace Koala7054.Rect.Ladder.Route
open Koala7000.IsolatedJet22J (p7000)
structure RateListFrac (s : Suite) (ss tt : ℕ) : Prop where
  sspos : 0 < ss
  ttpos : 0 < tt
  gate : 10001*ss^2*s.mu ≤ 10000*tt^2*s.volume3 s.start
  short : s.p.tri 0 index < s.mu*(p7000*(2*index))
  wide : 0 < s.w₂
  sl : 10001*s.w₂ ≤ 10000*((s.p.j+1)*(s.p.j+1-s.p.i))
  trim : s.p.slice index ≤ s.w₂*(2*index*140)
  clear : s.p.horizon < s.w₂*p7000
  side : 10001*ss^2*s.col ≤ 10000*tt^2*s.volume3 s.n
  space : s.p.tri 0 0 < s.col*p7000
  ceiling : 10001*ss*s.w₃ ≤ 10000*tt*s.volume3 s.n
  tailp : 0 < s.tail
  last : 10001*ss^3*s.tail ≤ 10000*tt^3*s.volume4
  thinp : 0 < s.thin
  thin : 10001*ss^4*s.thin ≤ 10000*tt^4*s.volume4
  total : 10001*ss^2*s.eta ≤ 10000*tt^2*s.volume4
  etap : 0 < s.eta
  rescue : s.eta ≤ s.w₃*(s.extra+1)

def RateListFrac.run (s : Suite) (ss tt : ℕ) : Bool :=
  (decide (0 < ss) && decide (0 < tt)) &&
  ((((decide (10001*ss^2*s.mu ≤ 10000*tt^2*s.volume3 s.start) &&
    decide (s.p.tri 0 index < s.mu*(p7000*(2*index)))) &&
    (decide (0 < s.w₂) &&
    decide (10001*s.w₂ ≤ 10000*((s.p.j+1)*(s.p.j+1-s.p.i))))) &&
    ((decide (s.p.slice index ≤ s.w₂*(2*index*140)) &&
    decide (s.p.horizon < s.w₂*p7000)) &&
    (decide (10001*ss^2*s.col ≤ 10000*tt^2*s.volume3 s.n) &&
    decide (s.p.tri 0 0 < s.col*p7000)))) &&
    (((decide (10001*ss*s.w₃ ≤ 10000*tt*s.volume3 s.n) &&
    decide (0 < s.tail)) &&
    (decide (10001*ss^3*s.tail ≤ 10000*tt^3*s.volume4) &&
    decide (0 < s.thin))) &&
    ((decide (10001*ss^4*s.thin ≤ 10000*tt^4*s.volume4) &&
    decide (10001*ss^2*s.eta ≤ 10000*tt^2*s.volume4)) &&
    (decide (0 < s.eta) &&
    decide (s.eta ≤ s.w₃*(s.extra+1))))))

lemma RateListFrac.ok (s : Suite) (ss tt : ℕ) (h : RateListFrac.run s ss tt = true) : RateListFrac s ss tt := by
  simp only [RateListFrac.run,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨sspos,ttpos⟩,⟨⟨⟨⟨gate,short⟩,⟨wide,sl⟩⟩,⟨⟨trim,clear⟩,⟨side,space⟩⟩⟩,⟨⟨⟨ceiling,tailp⟩,⟨last,thinp⟩⟩,⟨⟨thin,total⟩,⟨etap,rescue⟩⟩⟩⟩⟩ := h
  exact ⟨sspos,ttpos,gate,short,wide,sl,trim,clear,side,space,ceiling,tailp,last,thinp,thin,total,etap,rescue⟩


lemma frac_rate_bound {ss tt r vol k : ℕ} (ht : 0 < tt) (hv : 0 < vol)
    (h : 10001*ss^k*r ≤ 10000*tt^k*vol) :
    ((ss:ℚ)/tt)^k*r < (vol:ℚ) := by
  have hq : (10001:ℚ)*(ss:ℚ)^k*r ≤ 10000*(tt:ℚ)^k*vol := by exact_mod_cast h
  have htp : 0 < (tt:ℚ)^k := pow_pos (Nat.cast_pos.mpr ht) _
  have hvol : 0 < (tt:ℚ)^k*vol := mul_pos htp (Nat.cast_pos.mpr hv)
  rw [div_pow,div_mul_eq_mul_div,div_lt_iff₀ htp]
  linarith only [hq,hvol]

end Koala7054.Rect.Ladder.Route
