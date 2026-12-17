import ProximityPrize.SubmissionLower.Budget95
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
namespace Jet91.Polar97
open Jet91.Polar95
open Finset
open K1_13 (Shape)
open K1_13_6_2_4_1
noncomputable section

def mult (a:ℚ) := 1+2*a
def slope (a:ℚ) := (-220/9- (20/27)*mult a)/90

def geom (a:ℚ) (W:Wide) : ℚ :=
  let b:ℚ := W.L.b
  let j:ℚ := W.L.j
  let u:ℚ := W.u
  let v:ℚ := W.v
  60*((terms b j (j/3) (1/2) 2 (2/3)).step5 (2*u) +
    (terms (b-u) (j-4*u) ((j-4*u)/3) (1/2+a) 9 (9/3)).step5 (2*v))

theorem decompose (a:ℚ) (W:Wide) : geom a W =
    face (point (10/3) (-25/18) 0 0 0 W) - face (point (10/3) (-25/18) 1 0 0 W) +
    (face (point (20/27) (slope a) 1 0 0 W) - face (point (20/27) (slope a) 1 (mult a) 18 W)) := by
  simp only [geom,point,face,slope,mult,Quartic.step5,terms]
  ring

def prices (a:ℚ) (c:Fin 5→Wide) : ℚ :=
  amount c (10/3) (-25/18) 0 0 0 - amount c (10/3) (-25/18) 1 0 0 +
  (amount c (20/27) (slope a) 1 0 0 - amount c (20/27) (slope a) 1 (mult a) 18)

theorem charge (a:ℚ) (c:Fin 5→Wide) :
    (∑ J∈(univ:Finset (Fin 5)).powerset,(-1:ℚ)^(5-J.card) *
       geom a (sum91 c (positiveDiagonal J))) = prices a c := by
  simp only [decompose,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,point_charge,prices]

def bill (B J : ℕ) : ℕ :=
  19771394687640960*B + 30164967853042880*J

theorem charges (t:ℕ) (q:Shape) :
    prices 11 (caps ⟨13,13,t⟩ ⟨13,13,t⟩ q) = bill q.b q.j := by
  norm_num [prices,amount,wedge,point,slope,mult,bill,caps,gamma,lam,
    Contact83Low48BentSupport.lifted,Contact83Low48BentSupport.graph,
    K1_13.taylorLength]
  ring
end
end Jet91.Polar97

namespace Jet91
open K1_13 (Shape)
open K1_13_6_2_4 (Exponent)
open scoped Pointwise

open MvPolynomial Finset PolyCycle91
open K1_13_6 K1_13_6_2
open K1_13_6_2_4_1 (Grade positiveDiagonal)

theorem ambient_coeff97 {A : Shape} {a : GeoJets5} (ha : Base A a) (hn : a ≠ 0)
    {C : Fin 5 → Wide} (hc : ∀ i, Broad95 A (C i)) (hA:A.j=7) (t : Grade) :
    (affineHilbertPolynomial (Ideal.comap (diagonalMap (diagonalProducts (forms95 A a C) t))
      (⊥ : Ideal GeoJets5))).coeff 5 = Polar97.geom A.b (sum91 C t) * 243 / 60 := by
  let S := diagonalProducts (forms95 A a C) t
  have h0 : 1 ∈ S := ⟨fun _ _ => 1, fun i _ => unit95 A a C i, by simp⟩
  let I := Ideal.comap (diagonalMap S) (⊥ : Ideal GeoJets5)
  obtain ⟨p,hp,he⟩ := count95 A (sum91 C t) (broad_sum hc t)
  have he' : affineHilbertPolynomial I = p := by
    apply Polynomial.eq_of_eventually_atTop_eval_natCast_eq
    filter_upwards [eventually_eval_affineHilbertPolynomial I] with n he
    rw [he,hp]
    unfold I S
    rw [span_hilbert _ h0, diagonal_span95 ha hc, pow95 ha (broad_sum hc t),
      span_count ha hn]
    rfl
  change (affineHilbertPolynomial I).coeff 5 = _
  rw [he',he,hA]
  simp only [coeff95,Polar97.geom,show (2:ℚ)+(↑(7:ℕ))=9 by norm_num]
  ring

theorem ambient_product97 {A : Shape} {a : GeoJets5} (ha : Base A a) (hn : a ≠ 0)
    {C : Fin 5 → Wide} (hc : ∀ i, Broad95 A (C i)) (hA:A.j=7) :
    1920 * Cycle95.degree (forms95 A a C) ⊥ univ =
    Polar97.prices A.b C := by
  rw [← Polar97.charge]
  simp only [Cycle95.degree,mixedDegree, Finset.card_univ, Fintype.card_fin,
    ambient_coeff97 ha hn hc hA, ← mul_div_assoc, ← Finset.sum_div, ← mul_assoc, ← Finset.sum_mul]
  ring

theorem budget97 (q:Shape) (hq:q.j≤q.b) :
    1920*Cycle95.degree (forms95 (delta ⟨13,13,4⟩) 1 (caps ⟨13,13,4⟩ ⟨13,13,4⟩ q)) ⊥ Finset.univ ≤
      (Polar97.bill q.b q.j:ℚ) := by
  rw [ambient_product97 (base_one _) one_ne_zero (broad_caps (by decide)
    (by decide) (by decide) (by decide) hq) (by rfl)]
  change Polar97.prices 11 _ ≤ _
  rw [Polar97.charges]

end Jet91
