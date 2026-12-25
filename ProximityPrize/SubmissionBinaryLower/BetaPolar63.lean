import ProximityPrize.SubmissionBinaryLower.BetaSite62
set_option linter.all false
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace

/-- Keep the three possible bounds from the contact minimum separate.
    At a node where the third term alone attains the minimum, contact
    bounds that term directly. In a tie the Wronskian bounds the pole
    order in the other term. -/
theorem Site.polar63 {k l:ℕ} {a H ρ τ y t φ i m:ℤ}
    (s:Site k l a H ρ τ y t φ i m) (hk:k≤3) (pos:0<τ) :
    4*a≤8*a+20*ρ-8*τ+4*H+16-4*betaWronskianConstant k ∨
    a+16*τ+3*H≤8*a+20*ρ-8*τ+13-2*betaWronskianConstant k ∨
    3*a+32*τ≤8*a+20*ρ-8*τ+20-5*betaContactConstant k:=by
  obtain ⟨θ,γ,u,B⟩:=s.node63 hk
  have one:y=1:=(s.node hk).trans (if_pos pos)
  have wr:=B.middle_wronskian_contact
  have eq:=B.wronskian_order
  by_cases h:a-4*u≤a+3+y+4*ρ-8*τ
  ·left;omega
  by_cases r:1+H-2*u≤a+3+y+4*ρ-8*τ
  ·right;left;omega
  have ct:=(B.unique_minimum_contact (a+3+y+4*ρ-8*τ)
    (Or.inr (Or.inr ⟨rfl,lt_of_not_ge h,lt_of_not_ge r⟩))).1
  right;right;omega

theorem Site.double63 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
    (s:Site 2 l a H ρ τ y t φ i m) (pos:0<τ) :
    4*a≤8*a+20*ρ-8*τ+4*H-4 ∨
    a+16*τ+3*H≤8*a+20*ρ-8*τ+3 ∨
    3*a+32*τ≤8*a+20*ρ-8*τ+5:=by
  have h:=s.polar63 (by decide) pos
  norm_num [betaWronskianConstant,betaContactConstant] at h
  omega
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
