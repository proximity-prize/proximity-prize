import ProximityPrize.SubmissionLower.TowerNeutral
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel.Tilt.Stair
open Aster71.Contact Finset Module
open scoped Classical
variable {k ι : Type} [Field k]
def cutSeed0 : Cuts := base 25 49 50 (by decide)
def cutSeed1 : Cuts := plus cutSeed0 26 48 52 (by decide) (by decide) (by decide) (by decide)
def cutSeed2 : Cuts := plus cutSeed1 26 47 53 (by decide) (by decide) (by decide) (by decide)
def cutSeed3 : Cuts := plus cutSeed2 27 46 54 (by decide) (by decide) (by decide) (by decide)
def cutSeed4 : Cuts := plus cutSeed3 27 45 55 (by decide) (by decide) (by decide) (by decide)
def cutSeed : Cuts := plus cutSeed4 30 44 61 (by decide) (by decide) (by decide) (by decide)
def cutLeft0 : Cuts := base 20 39 40 (by decide)
def cutLeft1 : Cuts := plus cutLeft0 21 38 42 (by decide) (by decide) (by decide) (by decide)
def cutLeft2 : Cuts := plus cutLeft1 21 37 43 (by decide) (by decide) (by decide) (by decide)
def cutLeft3 : Cuts := plus cutLeft2 22 36 44 (by decide) (by decide) (by decide) (by decide)
def cutLeft4 : Cuts := plus cutLeft3 22 35 45 (by decide) (by decide) (by decide) (by decide)
def cutLeft : Cuts := plus cutLeft4 24 34 49 (by decide) (by decide) (by decide) (by decide)
def cutRight0 : Cuts := base 19 38 38 (by decide)
def cutRight1 : Cuts := plus cutRight0 20 37 40 (by decide) (by decide) (by decide) (by decide)
def cutRight2 : Cuts := plus cutRight1 20 36 41 (by decide) (by decide) (by decide) (by decide)
def cutRight3 : Cuts := plus cutRight2 21 35 42 (by decide) (by decide) (by decide) (by decide)
def cutRight4 : Cuts := plus cutRight3 21 34 43 (by decide) (by decide) (by decide) (by decide)
def cutRight : Cuts := plus cutRight4 23 33 47 (by decide) (by decide) (by decide) (by decide)
def Regular (S : Cuts) := ∀ w m t a b c d, S.ask w (m-t) a b c d = S.ask w m a b c d - t
theorem regularBase {z p r : ℕ} {hr : r ≤ 2*z+1} : Regular (base z p r hr) := by
  intro w m t a b c d
  simp only [base,Tickets.Fourth.fee]
  omega
theorem regularPlus {S : Cuts} {z p r : ℕ} {hz : S.zBound ≤ z} {hp : p ≤ S.p}
    {hr : S.R ≤ r} {hn : r ≤ 2*z+1} (h : Regular S) : Regular (plus S z p r hz hp hr hn) := by
  intro w m t a b c d
  have he := h w m t a b c d
  simp only [plus,he,Tickets.Fourth.fee]
  split_ifs <;> omega
theorem regularEarly {S : Cuts} (h : Regular S) (w L m t : ℕ) (x : Shape) :
    min t (charge w S L m x) + charge w S L (m-t) x = charge w S L m x := by
  unfold charge fee
  dsimp only
  rw [show m-t-offset L x.degree = m-offset L x.degree-t by omega,
    h w (m-offset L x.degree) t (x 0-offset L x.degree) (x 1) (x 2) (x 3)]
  exact (show ∀ n : ℕ, min t n + (n-t) = n by intro n; omega) _

theorem rightRegular : Regular cutRight := by
  unfold cutRight cutRight4 cutRight3 cutRight2 cutRight1 cutRight0
  exact regularPlus (regularPlus (regularPlus (regularPlus (regularPlus regularBase))))
theorem rightCovered {c d i j : ℕ} (hc : pass cutRight c d)
    (h₁ : i+j ≤ c+d+1) (h₂ : j ≤ d+1) (h₃ : i+2*j ≤ c+2*d+2) :
    pass cutLeft i j := by
  simp only [pass,cutLeft0,cutLeft1,cutLeft2,cutLeft3,cutLeft4,cutLeft,cutRight0,cutRight1,cutRight2,cutRight3,cutRight4,cutRight,base,plus,ringBox] at hc ⊢
  omega

end Aster71.Bevel.Tilt.Stair
end
