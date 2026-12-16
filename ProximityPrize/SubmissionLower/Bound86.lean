import ProximityPrize.SubmissionLower.Cap86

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

def SM86 : ℕ := 571316798045808732

def mult86 (k:ℕ) : ℕ := 2*K1.p/k+1

def side86 (x a:ℕ) : ℕ := ((x+1)*K1.p-1)/a

def box86 (r:Shape) (k:ℕ) : Shape :=
  let a:=mult86 k
  ⟨min 32160 (side86 r.b a), min 13920 (side86 r.j a), min 4320 (side86 r.t a)⟩

private theorem side_ok86 (x a n:ℕ) : a * min n (side86 x a) / K1.p ≤ x:=by
  have hp:0 < K1.p:=by decide
  have q:0 < (x+1)*K1.p:=Nat.mul_pos (Nat.succ_pos _) hp
  have h:a * min n (side86 x a) ≤ (x+1)*K1.p-1:=by
    apply (Nat.mul_le_mul_left _ (min_le_right _ _)).trans
    rw [mul_comm]
    exact Nat.div_mul_le_self _ _
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hp).mpr (h.trans_lt (Nat.sub_lt q (by decide))))

theorem box_ok86 (r:Shape) (k:ℕ) :
    InBox (box86 r k) bank ∧ InBox (blockBox (box86 r k) (mult86 k)) r:=
  ⟨⟨min_le_left _ _,min_le_left _ _,min_le_left _ _⟩,
   ⟨side_ok86 _ _ _,side_ok86 _ _ _,side_ok86 _ _ _⟩⟩


def bump86 (r:Shape) (k d:ℕ):Shape:=
  let c:=box86 r k
  ⟨min 32160 (c.b+d), min 13920 (c.j+3*d), min 4320 (c.t+d)⟩

def top86 (k:ℕ):ℕ:=(K1.p-1)/mult86 k+1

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

def cost86 (u:ℕ) (r:Shape) (b j lo hi k:ℕ) : ℕ :=
  let c:=box86 r k
  if 32160 ≤ c.b ∧ 13920 ≤ c.j ∧ 4320 ≤ c.t then 0 else
    let d:=k+1-u
    let cut:=if lo=0 then c else bump86 r k d
    let E:=if lo=0 then 32161 else top86 k
    min (simplexFast (32160-d*b))
      (outer85 ⟨b,j,lo⟩ d - inner85 ⟨b,j,hi⟩ d cut +
        narrow86 ⟨b,j,lo⟩ E cut)
/-- Sample the decreasing ranks at the left endpoint of each block. -/
def sum86 (c:ℕ → ℕ) (k s:ℕ) : ℕ → ℕ
  | 0 => 0
  | z+1 => sum86 c k s z + s*c (k+z*s+1)

def test86 (c:ℕ → ℕ) (k s z:ℕ) : Bool :=
  decide (0 < k ∧ k ≤ 444 ∧ c (k+z*s) = 0 ∧
    3*k*supportSize + (k+2)*c k + 3*sum86 c k s z <
    3*(SM86 - 3*supportSize) + (k+2)*supportSize)

private theorem add_prefix86 {n:ℕ → ℕ} (hn:Antitone n) (k s:ℕ) :
    prefixMass n (k+s) ≤ prefixMass n k + s*n (k+1):=by
  induction s with
  | zero => simp
  | succ a ih =>
    have h:=hn (show k+1 ≤ k+a+1 by omega)
    rw [Nat.add_succ, Nat.succ_mul]
    unfold prefixMass at *
    rw [sum_range_succ]
    omega

private theorem add_sum86 {n c:ℕ → ℕ} (hn:Antitone n) {k:ℕ}
    (hk:0 < k) (hc:∀ i,0 < i → n i ≤ c i) (s z:ℕ) :
    prefixMass n (k+z*s) ≤ prefixMass n k + sum86 c k s z:=by
  induction z with
  | zero => simp [sum86]
  | succ a ih =>
    rw [Nat.succ_mul,←Nat.add_assoc,sum86]
    have h:=Nat.mul_le_mul_left s (hc (k+a*s+1) (by omega))
    have:=add_prefix86 hn (k+a*s) s
    omega

theorem test_bad86 {n c:ℕ → ℕ} {k s z:ℕ} (hn:Antitone n) (h0:n 0=supportSize)
    (hl:Losses n 444) (hs:∃ t, SM86 - 3*supportSize ≤ prefixMass n t)
    (hc:∀ i,0 < i → n i ≤ c i) (h:test86 c k s z = true) : False:=by
  obtain ⟨t,ht⟩:=hs
  unfold test86 at h
  obtain ⟨hk,hk',hz,htest⟩:=of_decide_eq_true h
  have hpre:=prefix_bound hn (k:=k) (fun i hi=>hl i (hi.trans_le hk'))
  rw [h0] at hpre
  have hkc:=Nat.mul_le_mul_left (k+2) (hc k hk)
  have he:n (k+z*s)=0:=Nat.eq_zero_of_le_zero ((hc _ (by omega)).trans_eq hz)
  have hm:Monotone (prefixMass n):=fun _ _ hle=>sum_le_sum_of_subset (range_mono hle)
  have hh:=ht.trans (hm (Nat.le_add_left t (k+z*s)))
  have ha:=add_prefix86 hn (k+z*s) t
  have he' : n (k+z*s+1) = 0:=Nat.eq_zero_of_le_zero ((hn (Nat.le_succ _)).trans_eq he)
  rw [he',mul_zero] at ha
  have:=add_sum86 hn hk hc s z
  omega

variable {F ι:Type*} [Field F] (D:Surfaces F ι) {J:Columns}
theorem jbound86 (f:Jets F) : (shape4 f).j ≤ 3*(shape4 f).b:=by
  change f.support.sup (fun v=>Finsupp.weight (fun i:Fin 4 => i.val) v) ≤ 3*f.totalDegree
  apply Finset.sup_le
  intro m hm
  have hb:m.sum (fun _ x=>x) ≤ f.totalDegree:=
    Finset.le_sup (f:=fun v=>v.sum (fun _ x=>x)) hm
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fin.sum_univ_four] at hb
  rw [Finsupp.weight_apply,Finsupp.sum_fintype _ _ (fun _ => by simp),Fin.sum_univ_four]
  simp only [Fin.val_zero,Fin.val_one,Fin.val_two,smul_eq_mul,mul_zero,zero_add]
  change m 1*1+m 2*2+m 3*3 ≤ 3*f.totalDegree
  omega

theorem has450_86 (hcard:J.card=supportSize)
    (hl:Losses (ranks D J) 444)
    (hs:∃ t, SM86 - 3*supportSize ≤ prefixMass (ranks D J) t) :
    ∃ W∈layer D J 444, W ≠ 0:=by
  by_contra! h
  have he:layer D J 444 = ⊥:=eq_bot_iff.mpr h
  have h0:(ranks D J) 444 = 0:=by rw [ranks,he,finrank_bot]
  refine test_bad86 (c:=ranks D J) (k:=444) (z:=0) (s:=1) (ranks_anti D J)
    ((ranks_zero D J).trans hcard) hl hs (fun _ _ => le_rfl) ?_
  simp only [test86, Nat.zero_mul, Nat.add_zero, h0, sum86]
  decide


theorem chartByTest86 [CharP F K1.p]
    (hd:Down J) (hb:BankColumns J) (hcard:J.card=supportSize)
    (hht:∀ i ∈ D.T,(D.P i).height=2) (hl:Losses (ranks D J) 444)
    (hs:∃ t, SM86 - 3*supportSize ≤ prefixMass (ranks D J) t)
    {u:ℕ} {r:Shape} {f:Jets F} {b j lo hi:ℕ}
    (hf:Irreducible f) (hp:f.totalDegree<K1.p)
    (hcommon:∀ W∈layer D J u,f∣W)
    (hb':b≤(shape4 f).b) (hj:j=(shape4 f).j)
    (hlow:lo≤(shape4 f).t) (hhigh:(shape4 f).t≤hi)
    {k s z:ℕ} (h:test86 (cost86 u r b j lo hi) k s z = true) : Chart85 D r:=by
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
      · rw [if_pos hz,if_pos hz]
        exact occupancyRelax86 D hb k _ f hf.ne_zero (hforce k) _ 32161
          (fun W hW hw => (hnone W hW hw).symm ▸ dvd_zero _) cb _ _ _ _ hb' hj hlow hhigh
      · rw [if_neg hz,if_neg hz]
        have ht : 0 < f.degreeOf 3:=(Nat.pos_of_ne_zero hz).trans_le hlow
        obtain ⟨cb',hc'⟩:=bump_ok86 r k (k+1-u)
        have hder:=derivative_obstruction86 D hht ha (top_ok86 k) hf ht
          ((degreeOf_le_totalDegree f 3).trans_lt hp) (hforce k)
          (cut:=bump86 r k (k+1-u)) hc' hno
        exact occupancyRelax86 D hb k _ f hf.ne_zero (hforce k) _ _ hder cb' _ _ _ _ hb' hj hlow hhigh
  exact test_bad86 (ranks_anti D J) ((ranks_zero D J).trans hcard) hl hs hcap h

end
end Koala6979.Part41
