import ProximityPrize.SubmissionLower.Arc019
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
local notation "Coord" => Fin 4

/-- The graph estimate needed only in the range of indices 52 through 64. -/
structure MidBound : Prop where
  reduced {E k : Type} [Field E] [Field k] [Infinite E] [CharP E 2130706433]
    [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
    {d : Derivation ℤ E E} {n l s v₀ b₀ w₀ w₁ : ℕ}
    {f : Family} {b : f.Basis} {ι : K →+* E} {κ₀ : K →+* k}
    {r : Rate} {U : MvPolynomial Coord E} {T : Finset K}
    {j₀ : K → Coord → E} {B₀ : Box Coord}
    (hjet : JetData f ι (algebraMap (Polynomial k) E Polynomial.X) d j₀ T 3 n)
    (he : Speeds B₀ l s v₀) (hι : ι = (lifted E).comp κ₀) (hd' : NaturalDeriv k d)
    (hchar : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0)
    (hr : r.Valid b.d) (hn : 2*r.x+1000000 ≤ n) (hn' : n ≤ 2130706433)
    (hmax : r.surface ≤ 75164) (hl : l ≤ 35000) (h3 : 3 ∣ l) (ha : l*v₀ ≤ B₀.a)
    (hs : 109 ≤ s) (hv : 109 ≤ v₀) (hs' : s ≤ 500)
    (hu : Law U 3 b₀ w₀) (hb : 2*(b₀-1) ≤ s) (hw : 2*(w₀-3)+1 ≤ v₀) (hws : 33*v₀ ≤ 20*s+19)
    (hi : 3 ∈ U.vars) (hb' : b₀ ≤ 251) (hw' : w₀ ≤ 111) (hq : Prime U)
    (hU : PolyBox k w₁ U) (hu' : w₁ ≤ 1100000000)
    (haux : ∃ V, V ∉ Ideal.span {U} ∧ V.totalDegree ≤ 7619 ∧ WeightCap Fin.val 3284 V ∧
      ShortEq k V ∧ ∀ z ∈ T, eval (j₀ z) V = 0) :
    RateCap (B₀.chart E) (Ideal.span {U}) T j₀ (fun _ => 1) 2 (4495000000/(l:ℚ)^2)

end Aster71
end
