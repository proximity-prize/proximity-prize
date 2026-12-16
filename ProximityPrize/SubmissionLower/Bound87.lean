import ProximityPrize.SubmissionLower.Cap87

/-! If every polynomial at an order has a fixed divisor, and the layer
also misses a specified smaller box, only a difference of volumes is
available to its quotient. Combine the prefix loss inequality with a
finite upper Riemann sum on the decreasing remainder. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8000
namespace Koala6979.Part41
noncomputable section
open Finset MvPolynomial
open K1_13 (Shape InBox)
open Koala6978.Jet4.Subcase2bCore
open Proof07.Prefix (rectFast simplexFast)


private theorem top_ok86 (k:ℕ) : ∀ n<top86 k, n*mult86 k < K1.p:=by
  intro n hn
  have h:=Nat.mul_le_mul_right (mult86 k) (Nat.le_of_lt_succ hn)
  have he: n*mult86 k ≤ K1.p-1:=h.trans (Nat.div_mul_le_self _ _)
  have : 0 < K1.p:=by decide
  omega

private theorem bump_ok86 (r:Shape) (k d:ℕ) :
    InBox (bump86 r k d) bank ∧
    InBox (blockBox
      ⟨(bump86 r k d).b-d,(bump86 r k d).j-3*d,(bump86 r k d).t-d⟩ (mult86 k)) r:=by
  obtain ⟨_,h⟩:=box_ok86 r k
  have aux {x y z w:ℕ} (h:mult86 k*x/K1.p ≤ z) :
      mult86 k*(min y (x+w)-w)/K1.p ≤ z:=
    (Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega:min y (x+w)-w ≤ x))).trans h
  exact ⟨⟨min_le_left _ _,min_le_left _ _,min_le_left _ _⟩,aux h.1,aux h.2.1,aux h.2.2⟩

open Pivot87
def cost87 (u:ℕ) (r:Shape) (b j lo hi k:ℕ) : ℕ :=
  let c:=box86 r k
  let d:=k+1-u
  if k≤766 ∧ d*b≤c.b ∧ d*j≤c.j ∧ d*hi≤c.t then
    min (cost86 u r b j lo hi k)
      (outer85 ⟨b,j,lo⟩ d - inner85 ⟨b,j,hi⟩ d (cut r k 2 5) +
        bill r k ⟨d*b,d*j,d*hi⟩)
  else cost86 u r b j lo hi k

variable {F ι:Type*} [Field F] (D:Surfaces F ι) {J:Columns}
theorem chartByTest87 [CharP F K1.p]
    (hd:Down J) (hb:BankColumns J) (hcard:J.card=supportSize)
    (hht:∀ i ∈ D.T,(D.P i).height=2) (hl:Losses (ranks D J) 444)
    (hs:∃ t, SM86 - 3*supportSize ≤ prefixMass (ranks D J) t)
    {u:ℕ} {r:Shape} {f:Jets F} {b j lo hi:ℕ}
    (hf:Irreducible f) (hp:f.totalDegree<K1.p)
    (hcommon:∀ W∈layer D J u,f∣W)
    (hb':b≤(shape4 f).b) (hj:j=(shape4 f).j)
    (hlow:lo≤(shape4 f).t) (hhigh:(shape4 f).t≤hi)
    {k s z:ℕ} (h:test86 (cost87 u r b j lo hi) k s z = true) : Chart85 D r:=by
  by_contra hno
  have hforce:=forced_power D hd hb hf hp hcommon
  have hcap:∀ k,0 < k → ranks D J k ≤ cost86 u r b j lo hi k:=by
    intro k hk
    have ha:2*K1.p ≤ k * mult86 k:=(Nat.lt_mul_div_succ _ hk).le
    obtain ⟨cb,hc⟩:=box_ok86 r k
    have hnone:=none85 D (J:=J) hht k _ ha _ r hc hno
    unfold cost86
    dsimp only
    split
    · rename_i h
      have hz:layer D J k = ⊥:=by
        apply eq_bot_iff.mpr
        intro W hW
        have hbox:=mem_box4Submodule_iff.mp (layer_box D hb k hW)
        exact hnone W hW ⟨hbox.1.trans h.1,hbox.2.1.trans h.2.1,hbox.2.2.trans h.2.2⟩
      rw [ranks,hz,finrank_bot]
    · refine le_min (simplexRelax85 D hb k _ f hf.ne_zero (hforce k) _ hb') ?_
      by_cases hz:lo=0
      · rw [ite_eq_left hz,ite_eq_left hz]
        exact occupancyRelax86 D hb k _ f hf.ne_zero (hforce k) _ 32161
          (fun W hW hw => (hnone W hW hw).symm ▸ dvd_zero _) cb _ _ _ _ hb' hj hlow hhigh
      · rw [ite_eq_right hz,ite_eq_right hz]
        have ht : 0 < f.degreeOf 3:=(Nat.pos_of_ne_zero hz).trans_le hlow
        obtain ⟨cb',hc'⟩:=bump_ok86 r k (k+1-u)
        have hder:=derivative_obstruction86 D hht ha (top_ok86 k) hf ht
          ((degreeOf_le_totalDegree f 3).trans_lt hp) (hforce k)
          (cut:=bump86 r k (k+1-u)) hc' hno
        exact occupancyRelax86 D hb k _ f hf.ne_zero (hforce k) _ _ hder cb' _ _ _ _ hb' hj hlow hhigh
  have hcap':∀ k,0 < k → ranks D J k ≤ cost87 u r b j lo hi k:=by
    intro k hk
    unfold cost87
    dsimp only
    split
    · rename_i h
      refine le_min (hcap k hk) ?_
      apply occupancy87 D hht hb k _ hk h.1 r hno f hf.ne_zero (hforce k) b j lo hi hb' hj hlow hhigh
      rw [cut_zero]
      exact h.2
    exact hcap k hk
  exact test_bad86 (ranks_anti D J) ((ranks_zero D J).trans hcard) hl hs hcap' h

end
end Koala6979.Part41

