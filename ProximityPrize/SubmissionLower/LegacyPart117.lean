-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart116
import ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.Johnson.Agreement

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
/- Adapted from the local Rank83 argument with revised numerical bounds. -/

section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
namespace Koala73.Slices
open ProximityPrize.Benchmark Koala73.Protocol
noncomputable section
open scoped Classical
variable {u : Words} {f : Decoders} {s : Finset K} {W : Space}
private theorem three_arith (x c m r : ℕ) (hc : c ≤ 131071) (hm : m ≤ x)
    (he : r + m + c = 262144)
    (ht : x * 176547 ≤ c * x + (r * m + 147000000)) : x ≤ 97680 := by
  have ha := Nat.mul_le_mul_right m (le_of_eq he)
  have hb := Nat.mul_le_mul_right m (ge_of_eq he)
  have hd := Nat.mul_le_mul (show c ≤ 131071 from hc) (show x-m ≤ x-m from le_rfl)
  have hcx := Nat.mul_le_mul_left c hm
  have hcx' := Nat.mul_le_mul_left 131071 hm
  rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib] at hd
  have hs : 131073*m ≤ m*m + 4295032832 := by
    rcases le_or_gt m 65536 with h | h
    · have hx := Nat.mul_le_mul_left (65536-m) (show m ≤ 65537 by omega)
      rw [Nat.sub_mul,Nat.sub_mul] at hx
      have hx' := Nat.mul_le_mul_right m h
      omega
    · have hx := Nat.mul_le_mul_left (m-65536) (show 65537 ≤ m by omega)
      rw [Nat.sub_mul,Nat.sub_mul] at hx
      have hx' := Nat.mul_le_mul_right m (show 65536 ≤ m by omega)
      omega
  rw [Nat.add_mul, Nat.add_mul] at ha hb
  omega
theorem rank_three (h : Family u f s) (hw : Within u f s W)
    (hd : Module.finrank K W ≤ 3) : s.card ≤ 97680 := by
  by_cases hk : P1.k ≤ (common u f s).card
  · exact (common_bound h hk).trans (by decide)
  have hc : (common u f s).card ≤ 131071 := Nat.le_of_lt_succ (lt_of_not_ge hk)
  let c := common u f s
  let r := Finset.univ \ c
  let n := fun i => (slice u f s i).card
  have hr : r.card + c.card = 262144 := (Finset.card_sdiff_add_card_eq_card
      (Finset.subset_univ c)).trans (Finset.card_univ.trans IRSProfile.card_index)
  have hr' : r.Nonempty := by
    apply Finset.card_pos.mp
    change c.card ≤ 131071 at hc
    omega
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image r n hr'
  obtain ⟨V, hv, hV⟩ := cut_rank hw (Finset.mem_sdiff.mp hi).2
  let t := slice u f s i
  have ht : t ⊆ s := Finset.filter_subset _ _
  have ht' := h.sub ht
  by_cases ht4 : 4 ≤ t.card
  case neg =>
    have h3 := count_from_slices h (lt_of_not_ge hk) (b := 3) (by
      intro j hj
      exact (hmax j (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hj⟩)).trans (Nat.le_of_lt_succ (lt_of_not_ge ht4)))
    omega
  have hk' := two_common ht' hV (by omega) ht4
  obtain ⟨J, hJ, hj, hp⟩ := private_budget h hw hd ht (common_bound ht' hk') (by omega) hk'
  have hc' : (r \ J).card + t.card + c.card = 262144 := by
    rw [← hj, Finset.card_sdiff_add_card_eq_card hJ, hr]
  refine three_arith s.card c.card t.card (r \ J).card hc (Finset.card_le_card ht) hc' ?_
  have hu : (∑ l ∈ r \ J, n l) ≤ (r \ J).card * t.card := by
    simpa only [smul_eq_mul] using Finset.sum_le_card_nsmul (r \ J) n t.card
      (fun l hl => hmax l (Finset.mem_sdiff.mp hl).1)
  have hc'' : (∑ l ∈ c, n l) ≤ c.card * s.card := by
    simpa only [smul_eq_mul] using Finset.sum_le_card_nsmul c n s.card
      (fun l _ => Finset.card_filter_le _ _)
  calc
    s.card * 176547 = ∑ _a ∈ s, 176547 := (Finset.sum_const_nat fun _ _ => rfl).symm
    _ ≤ ∑ a ∈ s, (zeros u f a).card := Finset.sum_le_sum h.mass
    _ = ∑ l : I, n l := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (fun a l => err u f a l = 0)
    _ = (∑ l ∈ c, n l) + ∑ l ∈ r, n l := (Finset.sum_add_sum_compl c n).symm
    _ = (∑ l ∈ c, n l) + ((∑ l ∈ r \ J, n l) + ∑ l ∈ J, n l) := by
      rw [Finset.sum_sdiff hJ]
    _ ≤ _ := Nat.add_le_add hc'' (Nat.add_le_add hu hp)
def refined : ℕ → ℕ
  | 0 => 97680
  | d + 1 => 131073 * refined d / 45476
theorem refined_ge (d : ℕ) : 85598 ≤ refined d := by
  induction d with
  | zero => exact (by decide)
  | succ d ih =>
    rw [refined, Nat.le_div_iff_mul_le (by decide)]
    omega
theorem refined_bound (h : Family u f s) (d : ℕ) (hw : Within u f s W)
    (hd : Module.finrank K W ≤ d + 3) : s.card ≤ refined d := by
  induction d generalizing s W with
  | zero => exact rank_three h hw hd
  | succ d ih =>
    by_cases hk : P1.k ≤ (common u f s).card
    · exact (common_bound h hk).trans (refined_ge _)
    rw [refined, Nat.le_div_iff_mul_le (by decide)]
    refine count_from_slices h (lt_of_not_ge hk) ?_
    intro i hi
    obtain ⟨V,hv,hw'⟩ := cut_rank hw hi
    exact ih (h.sub (Finset.filter_subset _ _)) hw' (by omega)
end
end Koala73.Slices
end
/- Adapted from the local Short83 argument with revised numerical bounds. -/

section
namespace Koala73.Short
open Polynomial Finset ReedSolomon ReedSolomon.HiddenDerivative
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
def Fits {K I : Type*} [Field K] (x : I → K) (d : ℕ) (S : Finset I) (w : I → K) : Prop :=
  ∃ P : Polynomial K, P.natDegree ≤ d ∧ ∀ i ∈ S, P.eval (x i) = w i
theorem padded_at_least {L ι : Type*} [Field L] [Fintype ι] {N D A m B H : ℕ}
    (cert : IsJohnsonWeightedCertificate N D A m B H)
    (hD : 1 ≤ D) (hDA : D+1 ≤ A) (_hAn : A ≤ N) (hB : B ≤ 2*D+1)
    (x : ι ↪ L) (u v : ι → L) (T : Finset L) (S : L → Finset ι) (g : L → L[X])
    (active : Finset ι) (small : active.card ≤ N) (room : N ≤ Fintype.card ι)
    (sub : ∀ z ∈ T, S z ⊆ active) (size : ∀ z ∈ T, A ≤ (S z).card)
    (dg : ∀ z ∈ T, (g z).natDegree ≤ D)
    (hit : ∀ z ∈ T, ∀ i ∈ S z, (g z).eval (x i) = u i+z*v i)
    (bad : ∀ z ∈ T, ¬Fits x D (S z) v) :
    (T.card : ℚ) ≤ johnsonWeightedRefinedExceptionCount N D A B H := by
  classical
  obtain ⟨U,includeU,_,length⟩ := exists_subsuperset_card_eq (subset_univ active) small
    (room.trans_eq (card_univ (α := ι)).symm)
  let enum : Fin N ≃ U := (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using length)).symm
  let idx : Fin N ↪ ι := enum.toEmbedding.trans (Function.Embedding.subtype _)
  let y := idx.trans x
  let f := u ∘ idx
  let h := v ∘ idx
  obtain ⟨ex,nex,explain⟩ := exists_weightedJohnson_line_exactCorrelatedPair y f h cert hD hDA hB
  apply le_trans _ nex
  exact_mod_cast (show T.card ≤ ex.card from card_le_card (by
    intro z hz
    by_contra outside
    let lift (i : ι) (hi : i ∈ S z) : Fin N := enum.symm ⟨i,includeU (sub z hz hi)⟩
    have cancel (i : ι) (hi : i ∈ S z) : idx (lift i hi) = i := by
      change (enum (enum.symm _)).val = i
      rw [Equiv.apply_symm_apply]
    let points := polynomialAgreementSet y (fun i => f i+z*h i) (g z)
    have agree (i : ι) (hi : i ∈ S z) : lift i hi ∈ points := by
      apply (mem_polynomialAgreementSet _ _ _ _).2
      change (g z).eval (x (idx (lift i hi))) = u (idx (lift i hi))+z*v (idx (lift i hi))
      rw [cancel i hi]; exact hit z hz i hi
    have cover : S z ⊆ points.image idx := by
      intro i hi
      exact mem_image.mpr ⟨lift i hi,agree i hi,cancel i hi⟩
    have many : A ≤ points.card := by
      exact (size z hz).trans ((card_le_card cover).trans card_image_le)
    have degree : (g z).degree < D+1 := (degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.2 (Nat.lt_succ_of_le (dg z hz))))
    obtain ⟨pair,_,dv,_,sets⟩ := explain z outside (g z) degree many
    apply bad z hz
    refine ⟨pair.2,?_,?_⟩
    · by_cases zero : pair.2 = 0
      · simp [zero]
      · have bound := (natDegree_lt_iff_degree_lt zero).2 dv
        omega
    · intro i hi
      have node := agree i hi
      change lift i hi ∈ polynomialAgreementSet (y.trans ⟨RingHom.id L,(RingHom.id L).injective⟩)
        (fun t => (RingHom.id L) (f t) + z*(RingHom.id L) (h t)) (g z) at node
      rw [sets] at node
      have direction := ((mem_commonPolynomialAgreementSet _ _ _ _ _ _).1 node).2
      change pair.2.eval (x (idx (lift i hi))) = v (idx (lift i hi)) at direction
      simpa only [cancel] using direction))
theorem quotient_identity {L I : Type*} [Field L] (x : I ↪ L) (B : Finset I)
    (P : L[X]) (vanish : ∀ i ∈ B, P.eval (x i)=0) :
    Lagrange.nodal B x * (P /ₘ Lagrange.nodal B x)=P := by
  classical
  let H := Lagrange.nodal B x
  have id := modByMonic_add_div P H
  suffices zero : P %ₘ H=0 by simpa [zero] using id
  by_contra ne
  have low := degree_modByMonic_lt P (Lagrange.nodal_monic (s:=B) (v:=x))
  change (P %ₘ H).degree < _ at low
  rw [degree_eq_natDegree ne,Lagrange.degree_nodal] at low
  apply ne
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (x.injective.comp (Subtype.val_injective (p:=fun i => i∈B)))
  · intro i
    have eq := congrArg (Polynomial.eval (x i.val)) id
    simpa [eval_add,eval_mul,H,Lagrange.eval_nodal_at_node i.property,vanish _ i.property] using eq
  · simpa only [Fintype.card_coe, Nat.cast_lt] using low
theorem shortenedOn {L I : Type*} [Field L] [Fintype I] (x : I ↪ L)
    (n d A b m j h : ℕ) (domain : Finset I) (length : domain.card ≤ n) (lengthBound : n ≤ Fintype.card I)
    (leD : b≤d) (leA : b≤A) (positive : 1 ≤ d-b)
    (da : d-b+1≤A-b) (an : A≤n) (jbound : j≤2*(d-b)+1)
    (cert : IsJohnsonWeightedCertificate (n-b) (d-b) (A-b) m j h)
    (u v : I → L) (T : Finset L) (S : L → Finset I) (g : L → L[X])
    (B : Finset I) (cardB : B.card=b) (hB : B ⊆ domain) (hall : ∀ z ∈ T, S z ⊆ domain)
    (common : ∀ z∈T, B ⊆ S z) (size : ∀ z∈T, A≤(S z).card)
    (degree : ∀ z∈T,(g z).natDegree≤d)
    (hit : ∀ z∈T, ∀ i∈S z,(g z).eval (x i)=u i+z*v i)
    (bad : ∀ z∈T, ¬Fits x d (S z) v) :
    (T.card : ℚ) ≤ johnsonWeightedRefinedExceptionCount (n-b) (d-b) (A-b) j h := by
  classical
  let H := Lagrange.nodal B x
  let P := Lagrange.interpolate B x u
  let Q := Lagrange.interpolate B x v
  let W (z : L) := g z-(P+C z*Q)
  let Xg (z : L) := W z /ₘ H
  let U (i : I) := (u i-P.eval (x i))/H.eval (x i)
  let V (i : I) := (v i-Q.eval (x i))/H.eval (x i)
  have interp (f : I → L) (i : I) (hi : i ∈ B) := Lagrange.eval_interpolate_at_node f x.injective.injOn hi
  have dInterp (f : I → L) : (Lagrange.interpolate B x f).natDegree ≤ d := by
    have e := natDegree_le_of_degree_le (Lagrange.degree_interpolate_le f (x.injective.injOn (s:=B)))
    exact e.trans (by omega)
  have bound (z) (hz : z∈T) : (Xg z).natDegree≤d-b := by
    dsimp only [Xg,H]
    rw [natDegree_divByMonic _ (Lagrange.nodal_monic (s:=B) (v:=x)),Lagrange.natDegree_nodal,cardB]
    apply Nat.sub_le_sub_right
    exact (natDegree_sub_le _ _).trans (max_le (degree _ hz)
      ((natDegree_add_le _ _).trans (max_le (dInterp u) ((natDegree_C_mul_le _ _).trans (dInterp v)))))
  have id (z) (hz : z∈T) : H*Xg z=W z := by
    apply quotient_identity
    intro i hi
    simp only [W,P,Q,eval_sub,eval_add,eval_mul,eval_C,interp u i hi,interp v i hi,hit z hz i (common z hz hi),sub_self]
  have unit (i) (outside : i∉B) : H.eval (x i)≠0 :=
    Lagrange.eval_nodal_not_at_node (fun k hk eq => outside (x.injective eq ▸ hk))
  let R (z : L) := S z \ B
  let active : Finset I := domain \ B
  apply padded_at_least cert positive da (Nat.sub_le_sub_right an _) jbound
    x U V T R Xg active
  · unfold active
    rw [card_sdiff_of_subset hB, cardB]
    exact Nat.sub_le_sub_right length _
  · omega
  · exact fun z hz i mem => mem_sdiff.mpr ⟨hall z hz (mem_sdiff.mp mem).1,(mem_sdiff.mp mem).2⟩
  · intro z hz
    dsimp only [R]
    rw [card_sdiff_of_subset (common z hz),cardB]
    exact Nat.sub_le_sub_right (size z hz) _
  · exact bound
  · intro z hz i hi
    obtain ⟨inside,outside⟩ := mem_sdiff.mp hi
    have eq := congrArg (Polynomial.eval (x i)) (id z hz)
    simp only [W,eval_mul,eval_sub,eval_add,eval_C,hit z hz i inside] at eq
    dsimp [U,V]
    field_simp [unit i outside]
    linear_combination eq
  · intro z hz fits
    obtain ⟨q,dq,ag⟩ := fits
    apply bad z hz
    refine ⟨Q+H*q,(natDegree_add_le _ _).trans (max_le (dInterp v) (natDegree_mul_le.trans ?_)),?_⟩
    · dsimp only [H]; rw [Lagrange.natDegree_nodal,cardB]; omega
    · intro i hi
      rw [eval_add,eval_mul]
      by_cases bin : i∈B
      · simp only [H,Q,Lagrange.eval_nodal_at_node bin,interp v i bin,zero_mul,add_zero]
      · have eq := ag i (mem_sdiff.mpr ⟨hi,bin⟩)
        change q.eval (x i)=(v i-Q.eval (x i))/H.eval (x i) at eq
        have pr := (eq_div_iff (unit i bin)).mp eq
        linear_combination pr
end
end Koala73.Short
end
/- Adapted from the local Johnson83 argument with revised numerical bounds. -/

section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
namespace Koala73.Slices
open ProximityPrize.Benchmark Koala73.Protocol Polynomial
open ReedSolomon.HiddenDerivative
noncomputable section
open scoped Classical
variable {u : Words} {f : Decoders} {s : Finset K}
def SharedCap (b cap : ℕ) : Prop :=
  ∀ {u : Words} {f : Decoders} {s : Finset K}, Family u f s →
    b ≤ (common u f s).card → s.card ≤ cap
def DimCap (d cap : ℕ) : Prop :=
  ∀ {u : Words} {f : Decoders} {s : Finset K} {W : Space}, Family u f s →
    Within u f s W → Module.finrank K W ≤ d → s.card ≤ cap
theorem shortened_active {N b m j H cap : ℕ}
    (hn1 : 176547 ≤ N) (hn2 : N ≤ 262144) (hb : b < 131071) (hj : j ≤ 2*(131071-b)+1)
    (cert : IsJohnsonWeightedCertificate (N-b) (131071-b) (176547-b) m j H)
    (price : johnsonWeightedRefinedExceptionCount (N-b) (131071-b) (176547-b) j H <
       ((cap+1 : ℕ) : ℚ)) (h : Family u f s) (hg : b ≤ (common u f s).card)
    (R : Finset I) (hr : R.card ≤ N) (hh : ∀ a ∈ s, zeros u f a ⊆ R) :
    s.card ≤ cap := by
  rcases s.eq_empty_or_nonempty with hem|⟨a₀,h₀⟩
  · simp [hem]
  obtain ⟨B,hB,hn⟩ := Finset.exists_subset_card_eq hg
  have he (a : K) (ha : a ∈ s) (i : I) (hi : i ∈ zeros u f a) :
      eval (P1.node i) (f a) = u 0 i + a * u 1 i := sub_eq_zero.mp (Finset.mem_filter.mp hi).2
  have hd (a : K) (ha : a ∈ s) : (f a).natDegree ≤ 131071 := by
    by_cases h0 : f a = 0
    · simp [h0]
    exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt h0).mpr (h.deg a ha))
  have hf (a : K) (ha : a ∈ s) : ¬Short.Fits P1.node 131071 (zeros u f a) (u 1) := by
    rintro ⟨Q,hQ,hv⟩
    have hq : Q.degree < (P1.k : WithBot ℕ) :=
      degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hQ))
    apply h.bad a ha
    refine ⟨⟨f a - a • Q, (degree_sub_le _ _).trans_lt (max_lt (h.deg a ha)
      ((degree_smul_le _ _).trans_lt hq)),?_⟩,⟨Q,hq,hv⟩⟩
    intro i hi
    rw [eval_sub, eval_smul, smul_eq_mul, he a ha i hi, hv i hi, add_sub_cancel_right]
  have hc := Short.shortenedOn P1.node N 131071 176547 b m j H R hr (hn2.trans_eq IRSProfile.card_index.symm)
    (by omega) (by omega) (by omega) (by omega) hn1 hj cert (u 0) (u 1)
    s (zeros u f) f B hn
    (fun i hi => hh a₀ h₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp (hB hi)).2 a₀ h₀⟩))
    hh (fun a ha i hi =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp (hB hi)).2 a ha⟩)
    h.mass hd he hf
  have hl : s.card < cap + 1 := by exact_mod_cast hc.trans_lt price
  exact Nat.le_of_lt_succ hl
theorem shortened {b m j H cap : ℕ}
    (hb : b < 131071) (hj : j ≤ 2*(131071-b)+1)
    (cert : IsJohnsonWeightedCertificate (262144-b) (131071-b) (176547-b) m j H)
    (price : johnsonWeightedRefinedExceptionCount (262144-b) (131071-b) (176547-b) j H <
       ((cap+1 : ℕ) : ℚ)) : SharedCap b cap := by
  intro u f s h hg
  exact shortened_active (N := 262144) (by decide) le_rfl hb hj cert price h hg
    Finset.univ (le_of_eq (Finset.card_univ.trans IRSProfile.card_index)) (fun _ _ => Finset.subset_univ _)
private theorem charge {x c b t : ℕ} (hc : c ≤ b) (hb : b < 131071)
    (ha : t ≤ x) (hs : x * 176547 ≤ c*x + (262144-c)*t) :
    x * (176547-b) ≤ (262144-b)*t := by
  have hbc : c ≤ 262144 := by omega
  have hbt : b ≤ 262144 := by omega
  have hba : b ≤ 176547 := by omega
  zify [hbc,hbt,hba] at *
  linarith only [hs, mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr ha)]
theorem step {d b c v y : ℕ} (hprev : DimCap d v) (hshort : SharedCap b c)
    (hb : b < 131071) (hc : c ≤ y) (hv : v ≤ y)
    (hpay : (262144-b)*v < (y+1)*(176547-b)) : DimCap (d+1) y := by
  intro u f s W h hw hd
  by_cases hx : s.card ≤ v
  · exact hx.trans hv
  by_cases hk : b ≤ (common u f s).card
  · exact (hshort h hk).trans hc
  let C := common u f s
  have hcut (i : I) (hi : i ∉ C) : (slice u f s i).card ≤ v := by
    obtain ⟨V,hV,hv'⟩ := cut_rank hw hi
    exact hprev (h.sub (Finset.filter_subset _ _)) hv' (by omega)
  have hsum : s.card * 176547 ≤ C.card * s.card + (262144 - C.card) * v := by
    calc
      s.card * 176547 = ∑ _a ∈ s, 176547 := (Finset.sum_const_nat fun _ _ => rfl).symm
      _ ≤ ∑ a ∈ s, (zeros u f a).card := Finset.sum_le_sum h.mass
      _ = ∑ i : I, (slice u f s i).card :=
        Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun a i => err u f a i = 0)
      _ = (∑ i ∈ C, (slice u f s i).card) + ∑ i ∈ Finset.univ \ C, (slice u f s i).card :=
          (Finset.sum_add_sum_compl C (fun i => (slice u f s i).card)).symm
      _ ≤ (∑ _i ∈ C, s.card) + ∑ _i ∈ Finset.univ \ C, v :=
        Nat.add_le_add (Finset.sum_le_sum fun i _ => Finset.card_filter_le _ _)
          (Finset.sum_le_sum fun i hi => hcut i (Finset.mem_sdiff.mp hi).2)
      _ = _ := by
        rw [Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul,
          Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, IRSProfile.card_index]
  have hlt := (charge (le_of_not_ge hk) hb (le_of_not_ge hx) hsum).trans_lt hpay
  exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right hlt)
end
end Koala73.Slices
end

section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
namespace Koala73.Slices
open ProximityPrize.Benchmark Koala73.Protocol ReedSolomon.HiddenDerivative
noncomputable section
theorem cap5 : DimCap 5 811458 := by
  intro u f s W h hw hd
  exact (refined_bound h 2 hw hd).trans (by decide +kernel)
theorem shared122750 : SharedCap 122750 2072000 := by
  apply shortened (m := 1) (j := 3) (H := 7) (by decide) (by decide)
  · unfold IsJohnsonWeightedCertificate
    decide +kernel
  · norm_num [johnsonWeightedRefinedExceptionCount]
theorem shared118250 : SharedCap 118250 5197064 := by
  apply shortened (m := 1) (j := 3) (H := 13) (by decide) (by decide)
  · unfold IsJohnsonWeightedCertificate
    decide +kernel
  · norm_num [johnsonWeightedRefinedExceptionCount]
theorem shared115000 : SharedCap 115000 11995830 := by
  apply shortened (m := 2) (j := 6) (H := 11) (by decide) (by decide)
  · unfold IsJohnsonWeightedCertificate
    decide +kernel
  · norm_num [johnsonWeightedRefinedExceptionCount]
theorem shared110250 : SharedCap 110250 27191036 := by
  apply shortened (m := 2) (j := 6) (H := 20) (by decide) (by decide)
  · unfold IsJohnsonWeightedCertificate
    decide +kernel
  · norm_num [johnsonWeightedRefinedExceptionCount]
theorem shared106000 : SharedCap 106000 61746943 := by
  apply shortened (m := 3) (j := 8) (H := 28) (by decide) (by decide)
  · unfold IsJohnsonWeightedCertificate
    decide +kernel
  · norm_num [johnsonWeightedRefinedExceptionCount]
theorem shared102250 : SharedCap 102250 131098563 := by
  apply shortened (m := 4) (j := 9) (H := 46) (by decide) (by decide)
  · unfold IsJohnsonWeightedCertificate
    decide +kernel
  · norm_num [johnsonWeightedRefinedExceptionCount]
theorem shared98750 : SharedCap 98750 283146132 := by
  apply shortened (m := 5) (j := 11) (H := 72) (by decide) (by decide)
  · unfold IsJohnsonWeightedCertificate
    decide +kernel
  · norm_num [johnsonWeightedRefinedExceptionCount]
theorem shared95750 : SharedCap 95750 574709265 := by
  apply shortened (m := 7) (j := 15) (H := 97) (by decide) (by decide)
  · unfold IsJohnsonWeightedCertificate
    decide +kernel
  · norm_num [johnsonWeightedRefinedExceptionCount]
theorem shared93250 : SharedCap 93250 1115685305 := by
  apply shortened (m := 9) (j := 19) (H := 138) (by decide) (by decide)
  · unfold IsJohnsonWeightedCertificate
    decide +kernel
  · norm_num [johnsonWeightedRefinedExceptionCount]
theorem shared91000 : SharedCap 91000 2206631723 := by
  apply shortened (m := 11) (j := 23) (H := 212) (by decide) (by decide)
  · unfold IsJohnsonWeightedCertificate
    decide +kernel
  · norm_num [johnsonWeightedRefinedExceptionCount]
theorem shared89000 : SharedCap 89000 4445352060 := by
  apply shortened (m := 14) (j := 28) (H := 333) (by decide) (by decide)
  · unfold IsJohnsonWeightedCertificate
    decide +kernel
  · norm_num [johnsonWeightedRefinedExceptionCount]
theorem shared87250 : SharedCap 87250 9008027807 := by
  apply shortened (m := 18) (j := 36) (H := 502) (by decide) (by decide)
  · unfold IsJohnsonWeightedCertificate
    decide +kernel
  · norm_num [johnsonWeightedRefinedExceptionCount]
theorem shared86000 : SharedCap 86000 16568493932 := by
  apply shortened (m := 22) (j := 43) (H := 750) (by decide) (by decide)
  · unfold IsJohnsonWeightedCertificate
    decide +kernel
  · norm_num [johnsonWeightedRefinedExceptionCount]
theorem shared84750 : SharedCap 84750 33564870771 := by
  apply shortened (m := 28) (j := 55) (H := 1153) (by decide) (by decide)
  · unfold IsJohnsonWeightedCertificate
    decide +kernel
  · norm_num [johnsonWeightedRefinedExceptionCount]
theorem shared84000 : SharedCap 84000 55601568822 := by
  apply shortened (m := 34) (j := 66) (H := 1564) (by decide) (by decide)
  · unfold IsJohnsonWeightedCertificate
    decide +kernel
  · norm_num [johnsonWeightedRefinedExceptionCount]
theorem shared83000 : SharedCap 83000 125282475284 := by
  apply shortened (m := 44) (j := 85) (H := 2675) (by decide) (by decide)
  · unfold IsJohnsonWeightedCertificate
    decide +kernel
  · norm_num [johnsonWeightedRefinedExceptionCount]
theorem shared82500 : SharedCap 82500 204996175802 := by
  apply shortened (m := 52) (j := 100) (H := 3679) (by decide) (by decide)
  · unfold IsJohnsonWeightedCertificate
    decide +kernel
  · norm_num [johnsonWeightedRefinedExceptionCount]
theorem shared82250 : SharedCap 82250 289523192460 := by
  apply shortened (m := 50) (j := 96) (H := 5386) (by decide) (by decide)
  · unfold IsJohnsonWeightedCertificate
    decide +kernel
  · norm_num [johnsonWeightedRefinedExceptionCount]
theorem shared81500 : SharedCap 81500 739883535285 := by
  apply shortened (m := 79) (j := 151) (H := 8602) (by decide) (by decide)
  · unfold IsJohnsonWeightedCertificate
    decide +kernel
  · norm_num [johnsonWeightedRefinedExceptionCount]
theorem shared81000 : SharedCap 81000 1822194764742 := by
  apply shortened (m := 109) (j := 207) (H := 15286) (by decide) (by decide)
  · unfold IsJohnsonWeightedCertificate
    decide +kernel
  · norm_num [johnsonWeightedRefinedExceptionCount]
theorem shared80750 : SharedCap 80750 3222816268770 := by
  apply shortened (m := 130) (j := 247) (H := 22536) (by decide) (by decide)
  · unfold IsJohnsonWeightedCertificate
    decide +kernel
  · norm_num [johnsonWeightedRefinedExceptionCount]
theorem shared80500 : SharedCap 80500 6476219475472 := by
  apply shortened (m := 164) (j := 311) (H := 35774) (by decide) (by decide)
  · unfold IsJohnsonWeightedCertificate
    decide +kernel
  · norm_num [johnsonWeightedRefinedExceptionCount]
theorem shared80250 : SharedCap 80250 15967182661905 := by
  apply shortened (m := 220) (j := 416) (H := 65588) (by decide) (by decide)
  · unfold IsJohnsonWeightedCertificate
    decide +kernel
  · norm_num [johnsonWeightedRefinedExceptionCount]
theorem cap6 : DimCap 6 2102577 :=
  step cap5 shared122750 (by decide) (by decide) (by decide) (by decide +kernel)
theorem cap7 : DimCap 7 5197064 :=
  step cap6 shared118250 (by decide) (by decide) (by decide) (by decide +kernel)
theorem cap8 : DimCap 8 12424923 :=
  step cap7 shared115000 (by decide) (by decide) (by decide) (by decide +kernel)
theorem cap9 : DimCap 9 28466917 :=
  step cap8 shared110250 (by decide) (by decide) (by decide) (by decide +kernel)
theorem cap10 : DimCap 10 63006765 :=
  step cap9 shared106000 (by decide) (by decide) (by decide) (by decide +kernel)
theorem cap11 : DimCap 11 135596372 :=
  step cap10 shared102250 (by decide) (by decide) (by decide) (by decide +kernel)
theorem cap12 : DimCap 12 284787763 :=
  step cap11 shared98750 (by decide) (by decide) (by decide) (by decide +kernel)
theorem cap13 : DimCap 13 586494239 :=
  step cap12 shared95750 (by decide) (by decide) (by decide) (by decide +kernel)
theorem cap14 : DimCap 14 1189182779 :=
  step cap13 shared93250 (by decide) (by decide) (by decide) (by decide +kernel)
theorem cap15 : DimCap 15 2379060604 :=
  step cap14 shared91000 (by decide) (by decide) (by decide) (by decide +kernel)
theorem cap16 : DimCap 16 4705130606 :=
  step cap15 shared89000 (by decide) (by decide) (by decide) (by decide +kernel)
theorem cap17 : DimCap 17 9215305242 :=
  step cap16 shared87250 (by decide) (by decide) (by decide) (by decide +kernel)
theorem cap18 : DimCap 18 17926830558 :=
  step cap17 shared86000 (by decide) (by decide) (by decide) (by decide +kernel)
theorem cap19 : DimCap 19 34642877000 :=
  step cap18 shared84750 (by decide) (by decide) (by decide) (by decide +kernel)
theorem cap20 : DimCap 20 66684178636 :=
  step cap19 shared84000 (by decide) (by decide) (by decide) (by decide +kernel)
theorem cap21 : DimCap 21 127701267785 :=
  step cap20 shared83000 (by decide) (by decide) (by decide) (by decide +kernel)
theorem cap22 : DimCap 22 243928743606 :=
  step cap21 shared82500 (by decide) (by decide) (by decide) (by decide +kernel)
theorem cap23 : DimCap 23 465352210592 :=
  step cap22 shared82250 (by decide) (by decide) (by decide) (by decide +kernel)
theorem cap24 : DimCap 24 884437012532 :=
  step cap23 shared81500 (by decide) (by decide) (by decide) (by decide +kernel)
theorem cap25 : DimCap 25 1680939321512 :=
  step cap24 shared81500 (by decide) (by decide) (by decide) (by decide +kernel)
theorem cap26 : DimCap 26 3186830276784 :=
  step cap25 shared81000 (by decide) (by decide) (by decide) (by decide +kernel)
theorem cap27 : DimCap 27 6034342319978 :=
  step cap26 shared80750 (by decide) (by decide) (by decide) (by decide +kernel)
theorem cap28 : DimCap 28 11412142767291 :=
  step cap27 shared80500 (by decide) (by decide) (by decide) (by decide +kernel)
theorem cap29 : DimCap 29 21556230168267 :=
  step cap28 shared80250 (by decide) (by decide) (by decide) (by decide +kernel)
theorem cap30 : DimCap 30 40717249033996 :=
  step cap29 shared80250 (by decide) (by decide) (by decide) (by decide +kernel)
theorem cap31 : DimCap 31 76910218343143 :=
  step cap30 shared80250 (by decide) (by decide) (by decide) (by decide +kernel)
theorem cap32 : DimCap 32 145274590644647 :=
  step cap31 shared80250 (by decide) (by decide) (by decide) (by decide +kernel)
theorem cap33 : DimCap 33 274407057236647 :=
  step cap32 shared80250 (by decide) (by decide) (by decide) (by decide +kernel)
theorem cap34 : DimCap 34 518323491583358 :=
  step cap33 shared80250 (by decide) (by decide) (by decide) (by decide +kernel)
theorem cap35 : DimCap 35 979053689918308 :=
  step cap34 shared80250 (by decide) (by decide) (by decide) (by decide +kernel)
theorem cap36 : DimCap 36 1849320247505121 :=
  step cap35 shared80250 (by decide) (by decide) (by decide) (by decide +kernel)
theorem cap37 : DimCap 37 3493154066063288 :=
  step cap36 shared80250 (by decide) (by decide) (by decide) (by decide +kernel)
theorem cap38 : DimCap 38 6598167810965198 :=
  step cap37 shared80250 (by decide) (by decide) (by decide) (by decide +kernel)
theorem cap39 : DimCap 39 12463183025511736 :=
  step cap38 shared80250 (by decide) (by decide) (by decide) (by decide +kernel)
theorem cap40 : DimCap 40 23541524795605592 :=
  step cap39 shared80250 (by decide) (by decide) (by decide) (by decide +kernel)
theorem cap41 : DimCap 41 44467243124623649 :=
  step cap40 shared80250 (by decide) (by decide) (by decide) (by decide +kernel)
theorem cap42 : DimCap 42 83993527533674922 :=
  step cap41 shared80250 (by decide) (by decide) (by decide) (by decide +kernel)
end
end Koala73.Slices
end
