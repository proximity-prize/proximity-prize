import ProximityPrize.SubmissionBinaryLower.Rates85OuterBand72
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {H t z L X Y V:ℤ} {d f:Spec}

/-- If the alternative cost has zero coefficient, the first cell suffices at the origin. -/
theorem uAHp (hh:0<H) (he:t=0) (x:Zero d H t z L X Y)
 (hd:d.zero=0):t=0 ∧ 0≤L ∧ 0≤X ∧ 0≤Y:=by
 rcases uo5 hh he x with h|⟨a,b,c,_,y⟩
 ·exact h
 rw[hd,zero_mul] at y
 exact ⟨a,b,c,y⟩

theorem uuq (hh:0<H) (he:4*t=H) (x:Zero d H t z L X Y)
 (hd:d.one≤d.zero):4*t=H ∧ d.one*H≤Y:=by
 rcases ukU hh he x with h|⟨a,_,y⟩
 ·exact h
 exact ⟨a,(mul_le_mul_of_nonneg_right hd hh.le).trans y⟩

end ProximityPrize.SubmissionBinaryLower.ube.ubf

namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
variable {H t y d e L:ℤ}

theorem ust (hc:d*H+e*min 0 (4*t)≤y) (h:4*t≤0):
  4*t≤0 ∧ d*H+e*(4*t)≤y:=by
 rw[min_eq_right h] at hc
 exact ⟨h,hc⟩

theorem uip (hc:d*H+e*min 0 (4*t)≤y) (h:4*t=H) (hp:0<H):
  0≤4*t ∧ 4*t≤H ∧ d*H≤y:=by
 have u:0≤4*t:=by omega
 rw[min_eq_left u,mul_zero,add_zero] at hc
 exact ⟨u,h.le,hc⟩

theorem usu (hc:d*H+e*min 0 (4*t)≤y) (h:2*H≤4*t)
 (hb:4*t≤H ∨ (4*t=2*H ∧ 0≤L) ∨ 3*H≤4*t) (hp:0<H):
 (4*t=2*H ∧ 0≤L ∧ d*H≤y) ∨ (3*H≤4*t ∧ d*H≤y):=by
 have u:0≤4*t:=by omega
 rw[min_eq_left u,mul_zero,add_zero] at hc
 rcases hb with a|a|a
 ·omega
 ·exact .inl ⟨a.1,a.2,hc⟩
 ·exact .inr ⟨a,hc⟩

theorem uoU {c:ℤ} (hc:d*H+e*min 0 (4*t)≤y) (h:c*H≤4*t)
 (hp:0<H) (g:3≤c):3*H≤4*t ∧ d*H≤y:=by
 have hu:3*H≤4*t:=(mul_le_mul_of_nonneg_right g hp.le).trans h
 have u:0≤4*t:=by omega
 rw[min_eq_left u,mul_zero,add_zero] at hc
 exact ⟨hu,hc⟩
end ProximityPrize.SubmissionBinaryLower.ube.ubf
