import ProximityPrize.SubmissionLower.Twist91Sum

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Koala6979.Proof04
variable [regime97:ContactRegime87]
noncomputable section
open Part23 MvPolynomial Finset Module
namespace Twisted
variable {k:Type*} [Field k]

theorem price_limit (F:Slices k (Jets k 5)) (I:Ideal (Jets k 5))
    {b j:ℕ} (hj:7≤j) (hjb:j≤b+1)
    (bound:∀ N:ℕ,6^3*(H F I N:ℝ) ≤ bill b j N):
    Upper F I 2
      (pol5Third (graphDirection b j) (firstCap b j) (graphCap b j) twistCap97 - correction b j):=by
  rw [←lead_eq91 hj hjb]
  apply upper_of_subsequence
  intro ε hε n
  obtain ⟨m,hm⟩:=exists_nat_gt ((|rem1 b j|+|rem0 b j|)/ε)
  let l:=n+m+1
  have hn:1≤l:=by unfold l;omega
  have hl:1≤(l:ℝ):=by exact_mod_cast hn
  have hl':0<(l:ℝ):=by linarith
  refine ⟨6*l,by unfold l;omega,?_⟩
  have h:=bound (6*l)
  rw [bill_eq hj hjb] at h
  have hm':(|rem1 b j|+|rem0 b j|)/ε < (l:ℝ):=hm.trans (by exact_mod_cast
    (show m<l by unfold l;omega))
  have hs:=mul_lt_mul_of_pos_left ((div_lt_iff₀ hε).mp hm') hl'
  have hv:=mul_le_mul_of_nonneg_left (le_abs_self (rem1 b j)) hl'.le
  have hw:=mul_le_mul_of_nonneg_right hl (abs_nonneg (rem0 b j))
  have he:0<(l:ℝ)^2*ε:=by positivity
  norm_num [Nat.factorial]
  linarith only [h,hs,hv,hw,he,le_abs_self (rem0 b j)]

theorem graph_triple_upper91 {b j:ℕ} (hb:2 ≤ b) (hj:3 ≤ j)
    (hj':7≤j) (hjb:(j≤b ∨ (b=11 ∧ j=12)))
    {A:Jets k 4} (hA:up A ∈ five.box k ![b-2,j-6,0]) (hz:A≠0) (hb' :b ≤ 149208355)
    {f a c u:Jets k 4} (hf:Prime f) (hc:c ∉ Ideal.span {f})
    (hu:u ∉ Ideal.span {f})
    (hF:up f ∈ five.box k (firstCap b j))
    (hG:graphEq a c ∈ five.box k (graphCap b j))
    (hU:up u ∈ five.box k twistCap97) :
    Upper (chart91 A hb hj)
      (graphSection f a c u) 2
      (pol5Third (graphDirection b j) (firstCap b j) (graphCap b j) twistCap97 - correction b j):=by
  let L:=Localization.Away (up c)
  let i:=algebraMap (Jets k 5) L
  let ι:=IsScalarTower.toAlgHom k (Jets k 5) L
  have hcn:up c ≠ 0:=up_ne (fun he => hc (he.symm ▸ (Ideal.span {f}).zero_mem))
  letI:IsDomain L:=IsLocalization.Away.isDomain L hcn
  have inj:Function.Injective i:=
    IsLocalization.Away.algebraMap_injective_of_isLeftRegular
      (show IsLeftRegular (up c) from fun _ _ h => mul_left_cancel₀ hcn h)
  have hfn:i (up f) ≠ 0:= (map_ne_zero_iff i inj).mpr (up_ne hf.ne_zero)
  have hcp:up c ∉ Ideal.span {up f}:=mt (up_mem f c).mp hc
  have hfp:= (Ideal.span_singleton_prime (up_ne hf.ne_zero)).mpr (up_prime hf)
  have hi: (Ideal.span {i (up f)}).IsPrime:=by
    have hm:=prime_away hfp hcp
    rw [Ideal.map_span,Set.image_singleton] at hm
    exact hm
  have hg:i (graphEq a c) ∉ Ideal.span {i (up f)}:=by
    intro he
    apply proper_graph a hc
    apply sat_le hfp hcp le_rfl
    change i (graphEq a c) ∈ (Ideal.span {up f}).map i
    rw [Ideal.map_span,Set.image_singleton]
    exact he
  have hgn:i (graphEq a c) ≠ 0:=fun e => hg (e.symm ▸ (Ideal.span {i (up f)}).zero_mem)
  have he: (graphPrime f a c).map i = pairIdeal (i (up f)) (i (graphEq a c)):=by
    have hm: (graphPrime f a c).map i = (pairIdeal (up f) (graphEq a c)).map i:=
      IsLocalization.map_under (Submonoid.powers (up c)) L _
    rw [hm,pairIdeal,pairIdeal,Ideal.map_sup,Ideal.map_span,Ideal.map_span,
      Set.image_singleton,Set.image_singleton]
  have hpp: (pairIdeal (i (up f)) (i (graphEq a c))).IsPrime:=by
    rw [← he]
    exact prime_away (graph_prime a hf hc) (fun h => hc ((graph_up a c hf hc).mp h))
  have hpu:i (up u) ∉ pairIdeal (i (up f)) (i (graphEq a c)):=by
    rw [← he]
    intro h
    have hs:up u ∈ sat (up c) (graphPrime f a c):=h
    exact hu ((graph_up a u hf hc).mp
      (sat_le (graph_prime a hf hc) (fun h => hc ((graph_up a c hf hc).mp h)) le_rfl hs))
  have eq:graphSection f a c u =
      pull ι (tri (ι (graphEq a c)) (ι (up f)) (ι (up u))):=by
    unfold graphSection sat pull tri
    rw [pairIdeal_swap (ι (graphEq a c))]
    simp only [pairIdeal,Ideal.map_sup,Ideal.map_span,Set.image_singleton] <;> rfl

  rw [eq]
  have hr:=RegularMod.of_prime hi hg
  have hs:=RegularMod.of_prime hpp hpu
  rw [pairIdeal_swap] at hs
  apply price_limit _ _ hj' (by omega)
  intro N
  have ha:up A ∈ five.box k (box91 (step b j)):= hA
  have goal:=triple (n:=N) ι ha (up_ne hz) hgn hfn (RegularMod.swap_pair hfn hr) hs hG hF hU
    (boost b j N) le_rfl 6 (Compare.graph_witness k hj' hjb hb' N)
  have hw:N ≤ (N • graphDirection b j) 2 := by simp [graphDirection]
  have hboost:N • graphDirection b j ≤ boost b j N:=by
    intro i
    fin_cases i <;> simp [graphDirection,boost]
  unfold H
  rw [chart91_eq A hb hj hA]
  simp only [Nat.cast_ofNat] at goal
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by norm_num: (0:ℝ)≤6^3)) goal
  exact Nat.cast_le.mpr (sliceRank_mono _ (Twisted.mono ha hw hboost))




















end Twisted

end
end Koala6979.Proof04

