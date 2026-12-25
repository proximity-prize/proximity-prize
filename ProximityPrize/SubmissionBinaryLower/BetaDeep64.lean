import ProximityPrize.SubmissionBinaryLower.BetaRoots64
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace.Jet60

def Check64 (p:Mix) (r:Rate) (h:ℤ) (l:ℕ):Prop:=
 ∀ {k:ℕ} {a H ρ τ y t φ i m ψ:ℤ},Site k l a H ρ τ y t φ i m →
 Deep64 k a ρ τ y t ψ → h∣τ →
 r.den*(a%2)+r.pen k a≤
 p.eval (8*a+20*ρ-8*τ) H a y τ (max 0 (τ-h)) ψ+r.node k+(r.i*i+r.m*m)
def Total64 (h:ℤ) (l:ℕ) (W n0 n1 v den E i m:ℤ):Prop:=
 ∃ A R H Y₀ S U C B:ℤ,Bounds W A R H Y₀ S U C B ∧ 8*U+4*h≤S ∧
  ∀ (p:Mix) (r:Rate),Check64 p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
