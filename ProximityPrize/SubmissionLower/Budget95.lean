import ProximityPrize.SubmissionLower.Jet91Cylinder
import ProximityPrize.SubmissionLower.Polar95
import ProximityPrize.SubmissionLower.Cycles95
import ProximityPrize.SubmissionLower.Full95Count
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
namespace Jet91
open K1_13 (Shape)
open K1_13_6_2_4 (Exponent)
open scoped Pointwise

open MvPolynomial Finset PolyCycle91
open K1_13_6 K1_13_6_2
open K1_13_6_2_4_1 (Grade positiveDiagonal)

theorem ambient_coeff95 {A : Shape} {a : GeoJets5} (ha : Base A a) (hn : a ≠ 0)
    {C : Fin 5 → Wide} (hc : ∀ i, Broad95 A (C i)) (hA:A.j=6) (t : Grade) :
    (affineHilbertPolynomial (Ideal.comap (diagonalMap (diagonalProducts (forms95 A a C) t))
      (⊥ : Ideal GeoJets5))).coeff 5 = Polar95.geom A.b (sum91 C t) * 243 / 60 := by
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
  simp only [coeff95,Polar95.geom,show (2:ℚ)+(↑(6:ℕ))=8 by norm_num]
  ring

theorem ambient_product95 {A : Shape} {a : GeoJets5} (ha : Base A a) (hn : a ≠ 0)
    {C : Fin 5 → Wide} (hc : ∀ i, Broad95 A (C i)) (hA:A.j=6) :
    1920 * Cycle95.degree (forms95 A a C) ⊥ univ =
    Polar95.prices A.b C := by
  rw [← Polar95.charge]
  simp only [Cycle95.degree,mixedDegree, Finset.card_univ, Fintype.card_fin,
    ambient_coeff95 ha hn hc hA, ← mul_div_assoc, ← Finset.sum_div, ← mul_assoc, ← Finset.sum_mul]
  ring

theorem budget95 (p q:Shape) (hb:13≤p.b) (hj:p.j=12) (ht:2≤p.t) (ht':p.t≤4) (hq:q.j≤q.b) :
    1920*Cycle95.degree (forms95 (delta p) 1 (caps p p q)) ⊥ Finset.univ ≤
      (Polar95.bill p.b q.b q.j:ℚ) := by
  rcases p with ⟨b,j,t⟩
  change j=12 at hj
  subst j
  change 13≤b at hb
  change 2≤t at ht
  change t≤4 at ht'
  rw [ambient_product95 (base_one _) one_ne_zero (broad_caps (by dsimp;omega)
    (by dsimp;omega) ht (by dsimp;omega) hq) (by rfl)]
  change Polar95.prices (↑(b-2:ℕ)) _ ≤ _
  rw [Nat.cast_sub (show 2≤b by omega),Nat.cast_ofNat,Polar95.charges b t hb]

end Jet91

