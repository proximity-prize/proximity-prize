import ProximityPrize.SubmissionLower.SliceTest88
import ProximityPrize.SubmissionLower.Bound87

/-! The losses are decreasing when divided by the order. Consequently
a chord in triangular-number coordinates bounds the sum of all intervening
ranks. This gives much shorter certificates than a left staircase. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Koala6979.Part41
noncomputable section
open Finset MvPolynomial Pivot87
open K1_13 (Shape InBox)
open Koala6978.Jet4.Subcase2bCore
open Proof07.Prefix (rectFast simplexFast)

variable {n:ℕ → ℕ} {k s:ℕ}

private theorem normalized (hn:Antitone n) (hl:Losses n (k+s)) :
    s*(2*k+s+1)*(n k-n (k+s+1)) ≤
      (s+1)*(2*k+s+2)*(n k-n (k+s)):=by
  induction s with
  | zero=>simp
  | succ a ih=>
    rw [←Nat.add_assoc k a 1] at hl ⊢
    have old:=ih (fun i hi=>hl i (by omega))
    have step:=hl (k+a) (by omega)
    have h₀:=hn (show k ≤ k+a by omega)
    have h₁:=hn (show k+a≤k+a+1 by omega)
    have h₂:=hn (show k+a+1≤k+a+2 by omega)
    have h₃:=hn (show k≤k+a+1 by omega)
    have h₄:=hn (show k≤k+a+2 by omega)
    set u:=n k
    set v:=n (k+a)
    set w:=n (k+a+1)
    set z:=n (k+a+2)
    have sm:(a+1)*(2*k+a+2)*(v-w) ≤ 2*(k+a+1)*(u-w):=by
      have hh:u-v+(v-w)=u-w:=by omega
      have eq:(a+1)*(2*k+a+2)*(u-v)+(a+1)*(2*k+a+2)*(v-w)=(a+1)*(2*k+a+2)*(u-w):=by
        rw [←mul_add,hh]
      have eq':(a+1)*(2*k+a+2)*(u-w) = a*(2*k+a+1)*(u-w)+2*(k+a+1)*(u-w):=by ring
      omega
    have head:(a+1)*(2*k+a+2)*(w-z) ≤ 2*(k+a+2)*(u-w):=by
      apply Nat.le_of_mul_le_mul_left _ (show 0<k+a+1 by omega)
      calc
        _ = (a+1)*(2*k+a+2)*((k+a+1)*(w-z)):=by ring
        _ ≤ (a+1)*(2*k+a+2)*((k+a+2)*(v-w)):=Nat.mul_le_mul_left _ step
        _ = (k+a+2)*((a+1)*(2*k+a+2)*(v-w)):=by ring
        _ ≤ (k+a+2)*(2*(k+a+1)*(u-w)):=Nat.mul_le_mul_left _ sm
        _ = _:=by ring
    change (a+1)*(2*k+a+2)*(u-z) ≤ (a+2)*(2*k+a+3)*(u-w)
    rw [show u-z=u-w+(w-z) by omega,mul_add]
    exact (Nat.add_le_add (le_refl _) head).trans_eq (by ring)


private theorem chord (hn:Antitone n) (hl:Losses n (k+s)) :
    3*(2*k+s+1)*prefixMass n (k+s) +
        (s+1)*(3*k+s+2)*(n k-n (k+s)) ≤
      3*(2*k+s+1)*(prefixMass n k+s*n k):=by
  induction s with
  | zero=>simp
  | succ a ih=>
    rw [←Nat.add_assoc k a 1] at hl ⊢
    have hl':Losses n (k+a):=fun i hi=>hl i (by omega)
    have h:=ih hl'
    have low:=normalized hn hl'
    have aux:3*(2*k+a+2)*prefixMass n (k+a) +
        a*(3*k+a+2)*(n k-n (k+a+1)) ≤ 3*(2*k+a+2)*(prefixMass n k+a*n k):=by
      apply Nat.le_of_mul_le_mul_left _ (show 0<2*k+a+1 by omega)
      calc
        _ = (2*k+a+2)*(3*(2*k+a+1)*prefixMass n (k+a)) +
            (3*k+a+2)*(a*(2*k+a+1)*(n k-n (k+a+1))):=by ring
        _ ≤ (2*k+a+2)*(3*(2*k+a+1)*prefixMass n (k+a)) +
            (3*k+a+2)*((a+1)*(2*k+a+2)*(n k-n (k+a))):=
          Nat.add_le_add (le_refl _) (Nat.mul_le_mul_left _ low)
        _ = (2*k+a+2)*(3*(2*k+a+1)*prefixMass n (k+a) +
            (a+1)*(3*k+a+2)*(n k-n (k+a))):=by ring
        _ ≤ _:= (Nat.mul_le_mul_left _ h).trans_eq (by ring)
    have eq:prefixMass n (k+a+1) = prefixMass n (k+a) + n (k+a+1):=by
      unfold prefixMass
      rw [sum_range_succ]
    have delta:n k-n (k+a+1)+n (k+a+1)=n k:=
      Nat.sub_add_cancel (hn (by omega))
    rw [eq]
    calc
      _ = 3*(2*k+a+2)*prefixMass n (k+a) + a*(3*k+a+2)*(n k-n (k+a+1)) +
          3*(2*k+a+2)*(n k-n (k+a+1)+n (k+a+1)):=by ring
      _ ≤ _:=by
        rw [delta]
        exact (Nat.add_le_add aux (le_refl _)).trans_eq (by ring)


def slab88 (c:ℕ → ℕ) (k s:ℕ):ℕ:=
  ((s-1)*(3*k+2*s+2)*c k + (s+1)*(3*k+s+2)*c (k+s))/(3*(2*k+s+1))

theorem slab88_le (hn:Antitone n) (hl:Losses n (k+s)) {c:ℕ → ℕ} (hk:0<k)
    (hc:∀ i,0 < i → n i ≤ c i) : prefixMass n (k+s) ≤ prefixMass n k + slab88 c k s:=by
  by_cases hs:s=0
  · rw [hs,add_zero];exact Nat.le_add_right _ _
  let a:=3*(2*k+s+1)
  let b:=(s+1)*(3*k+s+2)
  let d:=(s-1)*(3*k+2*s+2)
  have he:b+d=a*s:=by
    obtain ⟨r,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hs
    simp only [a,b,d,Nat.succ_eq_add_one,Nat.add_sub_cancel]
    ring
  have h:=chord hn hl
  change a*prefixMass n (k+s)+b*(n k-n (k+s))≤a*(prefixMass n k+s*n k) at h
  have h₀:b*(n k-n (k+s))+b*n (k+s) = b*n k:=by
    rw [←mul_add,Nat.sub_add_cancel (hn (by omega))]
  have h₁:b*n k + d*n k = a*(s*n k):=by rw [←add_mul,he,mul_assoc]
  rw [mul_add a] at h
  have h₂:a*prefixMass n (k+s) ≤ a*prefixMass n k+(d*n k+b*n (k+s)):=by omega
  have h₃:d*n k+b*n (k+s) ≤ d*c k+b*c (k+s):=
    Nat.add_le_add (Nat.mul_le_mul_left _ (hc _ hk)) (Nat.mul_le_mul_left _ (hc _ (by omega)))
  apply Nat.sub_le_iff_le_add'.mp
  rw [slab88,Nat.le_div_iff_mul_le (by omega:0<3*(2*k+s+1)),mul_comm]
  change a*(prefixMass n (k+s)-prefixMass n k) ≤ d*c k + b*c (k+s)
  rw [Nat.mul_sub_left_distrib]
  omega

def slabs88 (c:ℕ → ℕ) (k s:ℕ) : ℕ → ℕ
  | 0 => 0
  | z+1 => slabs88 c k s z + slab88 c (k+z*s) s

def testCurve (r sh:ℕ) (c:ℕ → ℕ) (k s z:ℕ) : Bool :=
  decide (0 < k ∧ k ≤ r ∧ k+z*s ≤ 765 ∧ c (k+z*s) = 0 ∧
    3*k*supportSize + (k+2)*c k + 3*slabs88 c k s z <
    3*(SM86 - sh*supportSize) + (k+2)*supportSize)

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


private theorem slabs88_le {n c:ℕ → ℕ} (hn:Antitone n) {k:ℕ}
    (hk:0 < k) (hc:∀ i,0 < i → n i ≤ c i) (s z:ℕ) (hl:Losses n (k+z*s)) :
    prefixMass n (k+z*s) ≤ prefixMass n k + slabs88 c k s z:=by
  induction z with
  | zero => simp [slabs88]
  | succ a ih =>
    rw [Nat.succ_mul,←Nat.add_assoc] at hl ⊢
    rw [slabs88,←Nat.add_assoc]
    exact (slab88_le hn hl (by omega) hc).trans
      (Nat.add_le_add_right (ih (fun i hi=>hl i (by omega))) _)



theorem test_badCurve {r sh:ℕ} {n c:ℕ → ℕ} {k s z:ℕ} (hn:Antitone n) (h0:n 0=supportSize)
    (hl:Losses n 765) (hs:∃ t, SM86 - sh*supportSize ≤ prefixMass n t)
    (hc:∀ i,0 < i → n i ≤ c i) (h:testCurve r sh c k s z = true) : False:=by
  obtain ⟨t,ht⟩:=hs
  unfold testCurve at h
  obtain ⟨hk,hk',hmax,hz,htest⟩:=of_decide_eq_true h
  have hpre:=prefix_bound hn (k:=k) (fun i hi=>hl i (by omega))
  rw [h0] at hpre
  have hkc:=Nat.mul_le_mul_left (k+2) (hc k hk)
  have he:n (k+z*s)=0:=Nat.eq_zero_of_le_zero ((hc _ (by omega)).trans_eq hz)
  have hm:Monotone (prefixMass n):=fun _ _ hle=>sum_le_sum_of_subset (range_mono hle)
  have hh:=ht.trans (hm (Nat.le_add_left t (k+z*s)))
  have ha:=add_prefix86 hn (k+z*s) t
  have he' : n (k+z*s+1) = 0:=Nat.eq_zero_of_le_zero ((hn (Nat.le_succ _)).trans_eq he)
  rw [he',mul_zero] at ha
  have:=slabs88_le hn hk hc s z (fun i hi=>hl i (hi.trans_le hmax))
  omega


namespace Slices88
variable {F ι:Type*} [Field F]
theorem impossibleCurve [CharP F K1.p] {J:Columns} {D E:Surfaces F ι}
    (hd:Down J) (hb:BankColumns J) (hcard:J.card=supportSize)
    {r sh:ℕ} (hl:Losses (ranks E J) 765)
    (hs:∃ t, SM86 - sh*supportSize ≤ prefixMass (ranks E J) t)
    (sub:∀ k,layer E J k ≤ layer D J k)
    {u:ℕ} {f:Jets F} {x:Shape} {hi:ℕ}
    (hf:Irreducible f) (hp:f.totalDegree<K1.p)
    (hcommon:∀ W∈layer D J u,f∣W)
    (hxb:x.b≤(shape4 f).b) (hxj:x.j=(shape4 f).j)
    (hxt:x.t≤(shape4 f).t) (hhigh:(shape4 f).t≤hi)
    {A:Book} (hard:∀ k:ℕ,0<k → Hard A x k f (layer E J k))
    {span steps k s z:ℕ} (test:testCurve r sh (estimate A x hi u span steps) k s z=true) : False:=by
  refine test_badCurve (ranks_anti E J) ((ranks_zero E J).trans hcard) hl hs ?_ test
  intro i h
  have pow:=forced_power D hd hb hf hp hcommon
  exact slice_bound (V:=layer E J i) (j:=13920) (s:=span) (z:=steps)
    (layer_box E hb i) le_rfl (hard i h) hf.ne_zero hxb hxj hxt hhigh
    (fun W hW=>pow i W (sub i hW))

end Slices88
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
variable {F ι:Type*} [Field F] (D:Surfaces F ι) {J:Columns}
theorem chartByCurve88 [CharP F K1.p]
    (hd:Down J) (hb:BankColumns J) (hcard:J.card=supportSize)
    (hht:∀ i ∈ D.T,(D.P i).height=2) (hl:Losses (ranks D J) 765)
    (hs:∃ t, SM86 - 3*supportSize ≤ prefixMass (ranks D J) t)
    {u:ℕ} {r:Shape} {f:Jets F} {b j lo hi:ℕ}
    (hf:Irreducible f) (hp:f.totalDegree<K1.p)
    (hcommon:∀ W∈layer D J u,f∣W)
    (hb':b≤(shape4 f).b) (hj:j=(shape4 f).j)
    (hlow:lo≤(shape4 f).t) (hhigh:(shape4 f).t≤hi)
    {k s z:ℕ} (h:testCurve 435 3 (cost87 u r b j lo hi) k s z = true) : Chart85 D r:=by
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
  exact test_badCurve (ranks_anti D J) ((ranks_zero D J).trans hcard) hl hs hcap' h

end
end Koala6979.Part41


