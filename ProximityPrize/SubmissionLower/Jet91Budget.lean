import ProximityPrize.SubmissionLower.Jet91Cube
import ProximityPrize.SubmissionLower.Jet91Valid
import ProximityPrize.SubmissionLower.Jet91Polar

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
namespace Jet91
noncomputable section
open K1_13 (Shape)
open K1_13_6 K1_13_6_2 PolyCycle91
open K1_13_6_2_4_1 (Grade positiveDiagonal)
namespace Boundary

theorem cap_strict (g p q:Shape)
    (hb:g.j≤g.b) (hj:3*g.t+3≤g.j) (ht:2≤g.t) (hq:q.j≤q.b) (hq':3*q.t≤q.j) :
    Strict (delta g) (caps g p q) := by
  constructor
  · intro i hi
    have ne := (Finset.mem_erase.mp hi).1
    fin_cases i
    · exact (ne rfl).elim
    · change Valid (delta g) ⟨q,0,0⟩
      simp only [Valid,Wide.H,Nat.zero_add,Nat.add_zero,Nat.mul_zero,Nat.zero_mul]
      omega
    · exact valid_gamma hb hj ht
    · exact valid_lam hb hj ht (k:=K1_13.taylorLength-4) (by decide)
    · exact valid_lam hb hj ht (k:=K1_13.taylorLength-3) (by decide)
  · change Spare (delta g) (lam g 133669) 1
    norm_num [Spare,lam,Wide.H,delta,Contact83Low48BentSupport.lifted]
    omega

private theorem lin_term (b j t x y z w d:ℚ) :
    (terms b j t x y z).step5 w + (terms (b+2*d) j t x y z).step5 w =
      2*(terms (b+d) j t x y z).step5 w := by
  simp only [Quartic.step5,terms]
  ring

private theorem lin_body (b j t u v a e f d:ℚ) :
    coeff5 b j t u v a e f + coeff5 (b+2*d) j t u v a e f =
      2*coeff5 (b+d) j t u v a e f := by
  unfold coeff5
  rw [show b + 2*d - u = b-u + 2*d by ring, show b+d-u = b-u+d by ring,
    add_add_add_comm,lin_term,lin_term,mul_add]

private theorem sum_lin (A:Shape) (c:Caps) (p:Shape) (t:Grade) (d:ℕ) :
    geom91 A (sum91 (first c p) t) + geom91 A (sum91 (first c (widen p (2*d))) t) =
       2 * geom91 A (sum91 (first c (widen p d)) t) := by
  let W := sum91 (first c p) t
  have hw (m:ℕ) :
      sum91 (first c (widen p m)) t = ⟨⟨W.L.b+t 0*m,W.L.j,W.L.t⟩,W.u,W.v⟩ := by
    simp [W,sum91,first,widen,Fin.sum_univ_five,Nat.mul_add]
    ring
  rw [hw,hw]
  change geom91 A W + _ = _
  simp only [geom91,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  rw [show (t 0:ℚ)*(2*d) = 2*((t 0:ℚ)*d) by ring, ←mul_add,lin_body]
  ring

def fee (A:Shape) (c:Caps) (p:Shape) : ℚ :=
  ∑ J ∈ (Finset.univ : Finset (Fin 5)).powerset, (-1 : ℚ) ^ (5 - J.card) *
       geom91 A (sum91 (first c p) (positiveDiagonal J))

theorem fee_eq {A:Shape} {c:Caps} (hc:Strict A c) (p:Shape)
    (hp:p.j ≤ 2*p.b+p.t) (hp':3*p.t ≤ p.j) :
    1920*mix A c p = fee A c p := by
  let d:=p.j
  have hw (m:ℕ) (hm:d≤m) :
      1920*mix A c (widen p m) = fee A c (widen p m) := by
    have hc' (i:Fin 5) : Valid A (first c (widen p m) i) := by
      by_cases h:i=0
      · simp only [first,h,ite_true,widen,Valid,Wide.H,Nat.zero_add,Nat.add_zero,
          Nat.mul_zero,Nat.zero_mul]
        unfold d at hm; omega
      simp only [first,h,ite_false]
      exact hc.1 i (Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩)
    have h1 : Base A (1:GeoJets5) := by
      intro m hm
      simp at hm
      subst m; simp
    exact ambient_product h1 one_ne_zero hc'
  have ha:=continuous_first hc p d (by unfold d; omega) hp hp'
  have hv : fee A c p + fee A c (widen p (2*d)) = 2*fee A c (widen p d) := by
    unfold fee
    rw [← Finset.sum_add_distrib,Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [← mul_add,sum_lin,mul_left_comm]
  linarith only [ha,hv,hw d le_rfl,hw (2*d) (by omega)]

end Boundary

theorem budget91_eq (g p q:Shape)
    (hb:g.j≤g.b) (hj:3*g.t+3≤g.j) (ht:2≤g.t)
    (hp:p.j≤2*p.b+p.t) (hp':3*p.t≤p.j) (hq:q.j≤q.b) (hq':3*q.t≤q.j) :
    1920*mixedDegree (forms (delta g) 1 (caps g p q)) ⊥ Finset.univ =
      (priceZ (delta g) (caps g p q):ℚ) := by
  have hm := Boundary.fee_eq (Boundary.cap_strict g p q hb hj ht hq hq') p hp hp'
  have hf : Boundary.first (caps g p q) p = caps g p q := by
    funext i
    by_cases h : i=0
    · subst i; rfl
    simp [Boundary.first,h]
  unfold Boundary.mix Boundary.fee at hm
  simp only [hf] at hm
  refine hm.trans (mixed91 _ _ rfl rfl rfl rfl ?_ ?_ ?_)
  · change 1 ≤ (gamma g).L.b
    simp only [gamma,Contact83Low48BentSupport.graph]; omega
  · change 4 ≤ (gamma g).L.j
    simp only [gamma,Contact83Low48BentSupport.graph]; omega
  · change 2 ≤ (gamma g).L.t
    simp only [gamma,Contact83Low48BentSupport.graph]; omega

theorem budget91 (g p q:Shape)
    (hb:g.j≤g.b) (hj:3*g.t+3≤g.j) (ht:2≤g.t)
    (hp:p.j≤2*p.b+p.t) (hp':3*p.t≤p.j) (hq:q.j≤q.b) (hq':3*q.t≤q.j) :
    1920*mixedDegree (forms (delta g) 1 (caps g p q)) ⊥ Finset.univ ≤
      ((priceZ (delta g) (caps g p q)).toNat:ℚ) := by
  rw [budget91_eq g p q hb hj ht hp hp' hq hq']
  exact_mod_cast Int.self_le_toNat _

#print axioms Jet91.budget91






end
end Jet91
