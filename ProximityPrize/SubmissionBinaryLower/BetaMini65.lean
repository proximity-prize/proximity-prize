import ProximityPrize.SubmissionBinaryLower.BetaPolar63
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace.Jet60
set_option maxRecDepth 9000
set_option maxHeartbeats 6000000
structure Mini65 (j k:ℕ) (a H ρ τ y t φ:ℤ):Prop where
 a0:j=0 → -((a+y+ρ)%2)≤φ
 z:1≤j → (a+y+ρ)%2=0
 t1:j=1 → -(t%2)≤φ
 t2:2≤j → t%2=0
 pulse:j≤1 → k=4 → τ=2 → a=2 → H=2 → y=0 → ρ=0 → 1≤φ

def Check65 (p:Mix) (r:Rate) (h:ℤ) (j:ℕ):Prop:=
 ∀ {k:ℕ} {a H ρ τ y t φ i m:ℤ},Site k 5 a H ρ τ y t 0 i m → h∣τ →
 Mini65 j k a H ρ τ y t φ →
 r.den*(a%2)+r.pen k a≤
 p.eval (8*a+20*ρ-8*τ) H a y τ (max 0 (τ-h)) φ+r.node k+(r.i*i+r.m*m)
def Total65 (h:ℤ) (j:ℕ) (W n0 n1 v den E i m:ℤ):Prop:=
 ∃ A R H Y₀ S U C B:ℤ,Bounds W A R H Y₀ S U C B ∧
  ∀ (p:Mix) (r:Rate),Check65 p r h j→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m
def twin65:Rate:=⟨6238036,2964491,3664274,1022186,8264,306547,23452⟩
def Second65 (W n0 n1 v den E i m:ℤ):Prop:=
 Rate.paid twin65 3945405 W n0 n1 v den E i m ∧
 2044*(n0+n1+E)+512*v+2630*den+410000≤892769987
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
