import ProximityPrize.SubmissionBinaryLower.BandChoice73
set_option Elab.async false

set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {H t z L X Y V:ℤ} {d f:Spec}

/-- If the alternative cost has zero coefficient, the first cell suffices at the origin. -/
theorem rootZero73 (hh:0<H) (he:t=0) (x:Zero d H t z L X Y)
 (hd:d.zero=0):t=0 ∧ 0≤L ∧ 0≤X ∧ 0≤Y:=by
 rcases pickZero73_0 hh he x with h|⟨a,b,c,_,y⟩
 ·exact h
 rw[hd,zero_mul] at y
 exact ⟨a,b,c,y⟩

theorem rootOne73 (hh:0<H) (he:4*t=H) (x:Zero d H t z L X Y)
 (hd:d.one≤d.zero):4*t=H ∧ d.one*H≤Y:=by
 rcases pickZero73_1 hh he x with h|⟨a,_,y⟩
 ·exact h
 exact ⟨a,(mul_le_mul_of_nonneg_right hd hh.le).trans y⟩

/-- On the negative side the two costs can be witnessed in the same cell.
When only one gives a bound on X, keep that bound and lower the other price. -/
theorem rootNeg73 (hh:0<H) (he:4*t≤ -H) (x:Zero d H t z L X Y)
 (v:Zero f H t z L X V) (hd:d.minus≤d.zero) (hf:f.minus≤f.zero):
 ((4*t= -H ∧ -H≤X ∧ d.minus*H≤Y) ∧ (4*t= -H ∧ -H≤X ∧ f.minus*H≤V)) ∨
 ((4*t= -H ∧ H≤z ∧ d.zero*H≤Y) ∧ (4*t= -H ∧ H≤z ∧ f.zero*H≤V)) ∨
 ((4*t≤ -2*H ∧ d.low*H+d.penalty*(4*t)≤Y) ∧ (4*t≤ -2*H ∧ f.low*H+f.penalty*(4*t)≤V)):=by
 rcases pickZero73_4 hh he x with a|b|c <;> rcases pickZero73_4 hh he v with u|w|q
 ·exact .inl ⟨a,u⟩
 ·exact .inl ⟨a,w.1,a.2.1,(mul_le_mul_of_nonneg_right hf hh.le).trans w.2.2⟩
 ·have:=a.1; have:=q.1; omega
 ·exact .inl ⟨⟨b.1,u.2.1,(mul_le_mul_of_nonneg_right hd hh.le).trans b.2.2⟩,u⟩
 ·exact .inr (.inl ⟨b,w⟩)
 ·have:=b.1; have:=q.1; omega
 ·have:=c.1; have:=u.1; omega
 ·have:=c.1; have:=w.1; omega
 ·exact .inr (.inr ⟨c,q⟩)
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
variable {H t y d e L:ℤ}

theorem jointFarLeft73 (hc:d*H+e*min 0 (4*t)≤y) (h:4*t≤0):
  4*t≤0 ∧ d*H+e*(4*t)≤y:=by
 rw[min_eq_right h] at hc
 exact ⟨h,hc⟩

theorem jointFarOne73 (hc:d*H+e*min 0 (4*t)≤y) (h:4*t=H) (hp:0<H):
  0≤4*t ∧ 4*t≤H ∧ d*H≤y:=by
 have u:0≤4*t:=by omega
 rw[min_eq_left u,mul_zero,add_zero] at hc
 exact ⟨u,h.le,hc⟩

theorem jointFarTwo73 (hc:d*H+e*min 0 (4*t)≤y) (h:2*H≤4*t)
 (hb:4*t≤H ∨ (4*t=2*H ∧ 0≤L) ∨ 3*H≤4*t) (hp:0<H):
 (4*t=2*H ∧ 0≤L ∧ d*H≤y) ∨ (3*H≤4*t ∧ d*H≤y):=by
 have u:0≤4*t:=by omega
 rw[min_eq_left u,mul_zero,add_zero] at hc
 rcases hb with a|a|a
 ·omega
 ·exact .inl ⟨a.1,a.2,hc⟩
 ·exact .inr ⟨a,hc⟩

theorem jointFarRest73 {c:ℤ} (hc:d*H+e*min 0 (4*t)≤y) (h:c*H≤4*t)
 (hp:0<H) (g:3≤c):3*H≤4*t ∧ d*H≤y:=by
 have hu:3*H≤4*t:=(mul_le_mul_of_nonneg_right g hp.le).trans h
 have u:0≤4*t:=by omega
 rw[min_eq_left u,mul_zero,add_zero] at hc
 exact ⟨hu,hc⟩
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
