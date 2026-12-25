import ProximityPrize.SubmissionBinaryLower.BetaEven65
set_option linter.all false

set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace
set_option maxHeartbeats 1200000

/-- At an exterior place, keep the numerator order in the last two
alternatives. The first two bounds follow by eliminating the plane pole
against the Wronskian order. The third comes directly from contact. -/
theorem Site.exterior66 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
    (s:Site 4 l a H ρ τ y t φ i m) :
    4*a≤8*a+20*ρ-8*τ+4*H-4*y ∨
    a+16*τ+3*H≤8*a+20*ρ-8*τ+3*y ∨
    3*a+32*τ≤8*a+20*ρ-8*τ+5*y:=by
  obtain ⟨θ,γ,u,B⟩:=(s.ext62 rfl).1
  have wr:=B.middle_wronskian_contact
  have eq:=B.wronskian_order
  rcases B.minimum_alternative with c|c|c
  · left; omega
  · right; left; omega
  · right; right; omega

/-- At numerator order two the only possible exterior pole in this
configuration is four, contrary to the parity of the leading term. -/
theorem Site.exteriorTwo66 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
    (s:Site 4 l a H ρ τ y t φ i m) :
    τ=2 → 8*a+20*ρ-8*τ=8 → a=3 → H=1 → False:=by
  intro ht hd ha hh
  obtain ⟨θ,γ,u,B⟩:=(s.ext62 rfl).1
  have hy:=B.source_unit_at_denominator_root (by omega)
  have wr:=B.middle_wronskian_contact
  have eq:=B.wronskian_order
  have al:=B.minimum_alternative
  have hp:=B.leading_parity (by omega)
  omega

/-- At an order-two node the Wronskian restricts the pole to at most two.
The value two violates middle parity. Below two the last term attains a
strict minimum below the contact order. -/
theorem Site.nodeTwo66 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
    (s:Site 2 l a H ρ τ y t φ i m) :
    τ=2 → 8*a+20*ρ-8*τ=12 → a=1 → H=0 → False:=by
  intro ht hd ha hh
  obtain ⟨θ,γ,u,B⟩:=s.node63 (by decide)
  have hy:y=1:=(s.node (by decide)).trans (if_pos (by omega))
  have wr:=B.middle_wronskian_contact
  norm_num [betaWronskianConstant] at wr
  have eq:=B.wronskian_order
  have hu:u≤1:=by
    by_contra! big
    have hp:=B.middle_parity (by omega)
    omega
  have ct:=(B.unique_minimum_contact (a+3+y+4*ρ-8*τ)
    (Or.inr (Or.inr ⟨rfl,by omega,by omega⟩))).1
  norm_num [betaContactConstant] at ct
  omega

/-- The contact minimum forces a pole of order at least seven, and
the Wronskian allows at most seven. The leading order is even. -/
theorem Site.exteriorFour66 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
    (s:Site 4 l a H ρ τ y t φ i m) :
    τ=4 → 8*a+20*ρ-8*τ=4 → a=2 → H=2 → False:=by
  intro ht hd ha hh
  obtain ⟨θ,γ,u,B⟩:=(s.ext62 rfl).1
  have hy:=B.source_unit_at_denominator_root (by omega)
  have wr:=B.middle_wronskian_contact
  have eq:=B.wronskian_order
  have al:=B.minimum_alternative
  have hp:=B.leading_parity (by omega)
  omega

end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
