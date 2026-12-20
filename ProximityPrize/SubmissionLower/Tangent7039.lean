import ProximityPrize.SubmissionLower.Descent7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7039.Projection
open MvPolynomial Finset
open Koala7000.IsolatedJet22J (BaseField Poly4 p7000 jetPoint)
open K1 (K)
open Koala7000.Cascade26A
open Koala7000.FloorBeforeFrob
open Koala7000.StaticDiff (IsZFree zCoeff isZFree_zCoeff)
open Koala7014.Bezout4Cap
open Koala7034
open scoped Classical BigOperators

noncomputable section


variable {p f q : Poly4} {d a u D t w A n : ℕ}

lemma e_add {x y : Poly4} (hx : x.degreeOf 2 ≤ 0) (hy : y.degreeOf 2 ≤ 0) :
    (x+y).degreeOf 2 ≤ 0 := (degreeOf_add_le _ _ _).trans (max_le hx hy)

lemma e_sub {x y : Poly4} (hx : x.degreeOf 2 ≤ 0) (hy : y.degreeOf 2 ≤ 0) :
    (x-y).degreeOf 2 ≤ 0 := (degreeOf_sub_le _ _ _).trans (max_le hx hy)

lemma e_num (n : ℕ) : (↑n : Poly4).degreeOf 2 ≤ 0 := by
  rw [← map_natCast (MvPolynomial.C : BaseField →+* Poly4),degreeOf_C]

lemma WidePole.tangent (h : WidePole p d a) {x : Poly4} (hd : p ∣ x) :
    p ∣ leadE p * pderiv 3 x - pderiv 3 p * pderiv 2 x := by
  obtain ⟨r,rfl⟩ := hd
  rw [pderiv_mul,pderiv_mul,h.dE]
  exact ⟨leadE p * pderiv 3 r - pderiv 3 p * pderiv 2 r, by ring⟩

lemma WidePole.clear_equal (h : WidePole p d a) {x y : Poly4}
    (hx : x.degreeOf 2 ≤ 0) (hy : y.degreeOf 2 ≤ 0)
    (hd : p ∣ x-y) : x = y := by
  by_contra hn
  have h1 := (degree_le_div 2 (sub_ne_zero.mpr hn) hd).trans (e_sub hx hy)
  rw [h.deg] at h1
  omega

/-- Differentiating a polynomial identity on the graph of the last jet.
The formula is polynomial even when its leading coefficient vanishes at a mark. -/
theorem WidePole.tangent_identity (h : WidePole p d a) (hq : q.degreeOf 2 ≤ u)
    (hf : f.degreeOf 2 ≤ u) (he : (pderiv 2 q).degreeOf 2 ≤ u)
    (hnext : pderiv 3 q = (↑n : Poly4) * f) :
    (leadE p ^ u * clearE p 1 (pderiv 3 p)) * clearE p u (pderiv 2 q) =
      leadE p ^ 2 * (pderiv 3 (leadE p ^ u) * clearE p u q +
        leadE p ^ u * (↑n * clearE p u f) - leadE p ^ u * pderiv 3 (clearE p u q)) := by
  let L := leadE p
  let I : Ideal Poly4 := Ideal.span {p}
  let φ := Ideal.Quotient.mk I
  have hz : φ p = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hz' : (pderiv 3 p).degreeOf 2 ≤ 1 := (z_drop p 2).trans h.deg.le
  have hm (x : Poly4) : p ∣ x ↔ φ x = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.mem_span_singleton.symm
  have hcl {u : ℕ} {x : Poly4} (ht : x.degreeOf 2 ≤ u) :
      φ (clearE p u x) = φ (leadE p)^u * φ x :=
    @WidePole.clear_map p d a h (Poly4 ⧸ I) _ φ hz u x ht
  have hc : p ∣ (clearE p u q - L^u * q) := by
    rw [hm,map_sub,map_mul,map_pow,hcl hq]
    exact sub_self _
  have hx := (hm _).mp (h.tangent hc)
  have hL : L.degreeOf 2 ≤ 0 := e_clean _
  have hLu := e_pow hL u
  have hd1 := pderiv_eq_zero_of_degreeOf_eq_zero (Nat.eq_zero_of_le_zero hLu)
  have hd2 := pderiv_eq_zero_of_degreeOf_eq_zero (Nat.eq_zero_of_le_zero (h.clear_flat q u))
  simp only [map_sub,pderiv_mul,hd1,hd2,hnext,map_mul,map_add,map_zero,map_pow,map_natCast] at hx
  refine h.clear_equal (e_mul (e_mul hLu (h.clear_flat _ _)) (h.clear_flat _ _))
    (e_mul (e_pow hL 2) (e_sub
      (e_add (e_mul ((z_drop _ _).trans hLu) (h.clear_flat _ _))
        (e_mul hLu (e_mul (e_num n) (h.clear_flat _ _))))
      (e_mul hLu ((z_drop _ _).trans (h.clear_flat _ _))))) ?_
  rw [hm]
  simp only [map_sub,map_mul,map_pow,map_add,map_natCast,hcl he,
    hcl hz',hcl hq,hcl hf]
  dsimp only [L] at hx
  linear_combination φ (leadE p) * φ (leadE p)^u * hx


end
end Koala7039.Projection
