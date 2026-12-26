import ProximityPrize.SubmissionLower.Arc029
set_option Elab.async true
set_option autoImplicit false
section
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Raw
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical

local notation "Coord" => Fin 4
variable {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] {b u a w m n i j d : ℕ}
  {R S H F G Q : MvPolynomial Coord (Polynomial k)}
  {x : Coord → E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)

open Layers Koala73.Protocol
variable {f : Family} {y : K → Coord → E} {T S₀ : Finset K}
  {W : Trial} {D : MvPolynomial Coord (Polynomial k)}
  [CharP E 2130706433] [Infinite E]

def ordinaryPrice (u : ℕ) := 2720*u*1000000000000

def paid (b u n : ℕ) : Prop :=
  n ≤ ordinaryPrice u ∨
  (u = 3 ∧ 173 ≤ b ∧ n ≤ 3000*u*1000000000000) ∨
  (u = 3 ∧ 181 ≤ b ∧ n ≤ 4200*u*1000000000000) ∨
  (u ≤ 15 ∧ 200 ≤ b ∧ n ≤ 3000*u*1000000000000)

theorem step958 (hr : R ≠ 0) (hj : Set.InjOn (fun z => y z 0) (T : Set K))
    (hb : R.totalDegree ≤ 209) (hu : index R ≤ 90)
    (h : ∀ H, Atom R H → paid H.totalDegree (index H) (locus y T H).card) :
    (locus y T R).card < 245700000000000000 := by
  let W : Trial := ⟨2720,0,0,0,[]⟩
  by_cases ha : ∀ H, Atom R H → (locus y T H).card ≤ W.price (index H)
  · have hh := spread W hr hj ha
    change _ ≤ R.totalDegree+2720*index R*1000000000000 at hh
    omega
  push Not at ha
  obtain ⟨H,hH,hx⟩ := ha
  have hp := h H hH
  unfold paid ordinaryPrice at hp
  change 2720*index H*1000000000000 < _ at hx
  have hl : 173 ≤ H.totalDegree := by omega
  obtain ⟨F,rfl⟩ := hH.divides
  have hn := right_ne_zero_of_mul hr
  rw [totalDegree_mul_of_isDomain hH.prime.ne_zero hn] at hb
  rw [index_mul hH.prime.ne_zero hn] at hu
  have hc : (locus y T F).card ≤ F.totalDegree+2720*index F*1000000000000 := by
    apply spread W hn hj
    intro G hG
    have hg := h G ⟨hG.prime,hG.divides.trans (dvd_mul_left ..),hG.positive⟩
    have he := degree_factor hn hG.divides
    unfold paid ordinaryPrice at hg
    change _ ≤ 2720*index G*1000000000000
    omega
  have hdeg := index_le_degree F
  rw [locus_mul]
  exact lt_of_le_of_lt (card_union_le ..) (by omega)

end Aster71.Raw
end
end
