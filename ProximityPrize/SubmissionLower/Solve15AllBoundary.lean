import ProximityPrize.SubmissionLower.Solve15Boundary
import ProximityPrize.SubmissionLower.Solve15Flow

/-! Both missed boundaries in the ordinary direction. The price on the
lower graph is b² ordinary charges, paid by the strengthened rate table. -/
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
/-- This part of the proof does not use higher contact. -/
local instance (priority := low) contactSolve15AllBoundary87 : ContactRegime87 := {tier := 0}

namespace Koala6979.Solve15
noncomputable section
open Finset
open P1 (K)
open K1_13 (Row shape extend atJet InBox)
open K1_13_6 (GenericField separant partialFlow)
open Part25 (nativeRow)
open MvPolynomial (weightedTotalDegree pderiv)
open Part23 (Upper delta four)
open Koala6978.Jet4.Subcase2bCore (shape4 shape4_b_eq one_le_totalDegree_of_irreducible)
open Koala6978.Jet4.AlgGeo (cycleWeight)
open Join03 (Jets Surface Word Messages mark mark_prime)
open Crit01 (ray slices AtLeast Reads boundary)
open Proof06 (components mult)
open scoped Classical

variable {w:Word} {Γ Δ:Finset K} {s:Messages} {C P:Surface}
    {f g x:Jets} {b:ℕ} {z:ℝ} {F:Row 4}

theorem alternative (hp:P.IsPrime) (hf:f ∈ P) (hi:Irreducible f)
    (cap: (shape4 f).b ≤ 358) :
    (∃ x:Jets,(shape4 x).b ≤ (shape4 f).b ∧ x ∉ P ∧ allMarks P x) ∨
    ∃ x:Jets,(shape4 x).b ≤ (shape4 f).b ∧ x ∈ P ∧ pderiv 3 x ∉ P:=by
  obtain ⟨F,hF⟩:=Proof05.representative hi
  exact chart_or_section hp (hF.mem hf) hF.irr.ne_zero
    (show (shape F).b ≤ (shape4 f).b by rw [hF.shape_eq]) cap

theorem all_curve (hm:Part19.Messages6979 w Γ s) (sub:Δ ⊆ Γ)
    (hp:C.IsPrime) (hd:dim C = 1) (fin:Upper ordinarySlices C 1 z)
    (hi:Irreducible f) (cap: (shape4 f).b ≤ 358) (hf:f ∈ C)
    (on: ∀ a ∈ Δ,C ≤ mark s a) :
    (Δ.card:ℝ) ≤ ((shape4 f).b:ℝ)*(2*Crit01.lam+1)*delta ordinarySlices C 1:=by
  have hb:0 < (shape4 f).b:=one_le_totalDegree_of_irreducible hi
  rcases alternative hp hf hi cap with ⟨x,hx,out,h⟩ | ⟨x,hx,mem,reg⟩
  · have hit (a) (ha:a ∈ Δ):x ∈ mark s a:=h _ (on a ha)
    have hcard: (Δ.card:ℝ) ≤ ((shape4 f).b:ℝ)*delta ordinarySlices C 1:=by
      simpa using Crit01.point_mass dir13 hm sub hp fin (fun _ => 1)
        (fun a ha => (order_at_curve hp hd (on a ha)).2) hb out (ordinary_box hx) hit
    exact hcard.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right
      (Nat.cast_nonneg _) (by linarith only [Crit01.lam_pos])) fin.delta_nonneg)
  · exact ordinary_curve hm sub hp hd fin hx hb mem ⟨1,reg⟩ on

theorem all_family (hm:Part19.Messages6979 w Γ s) (hp:P.IsPrime) (hd:dim P = 2)
    (fin:Crit01.FiniteSize dir13 P) (hx:x ∉ P) (hc: (shape4 x).b ≤ b)
    (hi:0 < b) (hf:f ∈ P) (irr:Irreducible f) (cap: (shape4 f).b ≤ 358)
    (sub:Δ ⊆ Γ) (on: ∀ a ∈ Δ,cut P x ≤ mark s a) :
    (Δ.card:ℝ) ≤ ((shape4 f).b:ℝ)*(2*Crit01.lam+1) * ((b:ℝ)*Crit01.size dir13 P):=by
  let J:=cut P x
  let T:=J.minimalPrimesFinset
  have cover:Δ ⊆ T.biUnion (overMarks Δ s):=by
    intro a ha
    letI:=mark_prime s a
    obtain ⟨C,hc,l⟩:=Ideal.exists_minimalPrimes_le (on a ha)
    exact mem_biUnion.mpr ⟨C,Ideal.mem_minimalPrimesFinset.mpr hc,mem_filter.mpr ⟨ha,l⟩⟩
  obtain ⟨z,hu⟩:=fin
  have up:Upper ordinarySlices J 1 ((b:ℝ)*Crit01.size dir13 P):=by
    have scale (n:ℕ): ∀ u ∈ ordinarySlices.space n,x^1*u ∈ ordinarySlices.space (n+b):=by
      rw [pow_one]
      exact four.shift_box (ordinary_box hc) b le_rfl n
    have h:=Part23.cut_upper (Part23.RegularMod.of_prime hp hx) hi
      (by decide:0 < 1) scale (d:=1) hu.at_delta
    simp only [Nat.cast_one,div_one] at h
    exact h
  have hT (C) (hC:C ∈ T):J.IsMinimalPrime C:=Ideal.mem_minimalPrimesFinset.mp hC
  let rate:= ((shape4 f).b:ℝ)*(2*Crit01.lam+1)
  have pos:0 ≤ rate:=by have:=Crit01.lam_pos; unfold rate; positivity
  have bud:=Part23.prime_budget _ _ T hT up
  calc
    _ ≤ ∑ C ∈ T,((overMarks Δ s C).card:ℝ):=by
      exact_mod_cast (show Δ.card ≤ ∑ C ∈ T,(overMarks Δ s C).card from
        (card_le_card cover).trans card_biUnion_le)
    _ ≤ rate * (∑ C ∈ T,(cycleWeight J C:ℝ)*delta ordinarySlices C 1):=by
      rw [mul_sum]
      refine sum_le_sum fun C hC => ?_
      have minC:=hT C hC
      have hfin:=up.of_le minC.le
      have h1: (1:ℝ) ≤ cycleWeight J C:=by exact_mod_cast mult_one ordinarySlices minC
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hfin.delta_nonneg h1) pos)
      exact all_curve hm ((filter_subset _ _).trans sub) minC.isPrime
        (curve_dim hp hd hx minC) hfin irr cap (minC.le (Ideal.mem_sup_left hf))
        (fun _ h => (mem_filter.mp h).2)
    _ ≤ _:=mul_le_mul_of_nonneg_left bud pos

theorem boundary_bill (hm:Part19.Messages6979 w Γ s) (sub:Δ ⊆ Γ)
    (pair:Proof06.Pair f g) (cap: (shape4 f).b ≤ 358) (bd: (shape4 g).b ≤ b)
    (hit: ∀ a ∈ Δ,f ∈ mark s a ∧ g ∈ mark s a)
    (charge: ∀ P,(Ideal.span {f,g}).IsMinimalPrime P →
      ∃ x:Jets,(shape4 x).b ≤ (shape4 f).b ∧ x ∉ P ∧
        ∀ a ∈ Δ,P ≤ mark s a → x ∈ mark s a) :
    (Δ.card:ℝ) ≤ Crit01.ordinary (shape4 f).b * (((shape4 f).b:ℝ)*b):=by
  have cover:Δ ⊆ (components f g).biUnion (overMarks Δ s):=by
    intro a ha
    obtain ⟨P,hP,inc⟩:=Crit01.select_pair (mark_prime s a) (hit a ha).1 (hit a ha).2
    exact mem_biUnion.mpr ⟨P,hP,mem_filter.mpr ⟨ha,inc⟩⟩
  have pos:0 ≤ Crit01.ordinary (shape4 f).b:=by
    have:=Crit01.lam_pos
    unfold Crit01.ordinary
    positivity
  refine (Nat.cast_le.mpr (card_le_card cover)).trans ?_
  refine le_trans (Crit01.pair_bill dir13 pair bd (le_refl (shape4 g).j)
    (overMarks Δ s) pos ?_) ?_
  · intro P h fin _
    obtain ⟨x,hx,out,on⟩:=charge P h
    have h1: (1:ℝ) ≤ mult f g P:=by exact_mod_cast pair.positive h
    have bound:=all_family hm h.isPrime (pair.dim h) fin out hx
      (one_le_totalDegree_of_irreducible pair.irred)
      (show f ∈ P from h.le (Ideal.subset_span (by simp))) pair.irred cap
      (show overMarks Δ s P ⊆ Γ from (filter_subset _ _).trans sub)
      (fun a ha => cut_le.mpr ⟨(mem_filter.mp ha).2,
        on a (mem_filter.mp ha).1 (mem_filter.mp ha).2⟩)
    refine bound.trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left fin.nonneg h1) pos)
    exact le_of_eq (by unfold Crit01.ordinary; ring)
  · exact le_of_eq (congrArg (fun a => Crit01.ordinary (shape4 f).b * a)
      (polar_ordinary f b (shape4 g).j))

theorem closed_cutter (pair:Proof06.Pair f g) (cap: (shape4 f).b ≤ 358)
    (h: (Ideal.span {f,g}).IsMinimalPrime P)
    (hf: ∀ n:ℕ,(pderiv 3)^[n] f ∈ P) (hg: ∀ n:ℕ,(pderiv 3)^[n] g ∈ P) :
    ∃ x:Jets,(shape4 x).b ≤ (shape4 f).b ∧ x ∉ P ∧ allMarks P x:=by
  rcases alternative h.isPrime (show f ∈ P from hf 0) pair.irred cap with h' | ⟨x,_,hx,out⟩
  · exact h'
  · exact (out (closed_pair pair h hf hg x hx)).elim

theorem top_boundary (hm:Part19.Messages6979 w Γ s) (hi:Irreducible f)
    (box:InBox (shape4 f) ⟨358,155,48⟩) (ht:0 < (shape4 f).t) :
    ((boundary Γ s f).card:ℝ) ≤ Crit01.topBoundary (shape4 f).b:=by
  obtain ⟨pair,bd,_⟩:= (Crit01.slope hi box ht).pair_derivative hi ht
  have charge (P:Surface) (h: (Ideal.span {f,pderiv 3 f}).IsMinimalPrime P) :
      ∃ x:Jets,(shape4 x).b ≤ (shape4 f).b ∧ x ∉ P ∧
        ∀ a ∈ boundary Γ s f,P ≤ mark s a → x ∈ mark s a:=by
    have hf:f ∈ P:=h.le (Ideal.subset_span (by simp))
    by_cases ex:hasExit f P
    · obtain ⟨n,pre,out⟩:=first_out hf ex
      refine ⟨_,(drop_total f (n+1)).trans (Nat.sub_le _ _),out,?_⟩
      intro a ha l
      by_contra bad
      simp only [boundary,mem_filter] at ha
      exact ha.2.2.2 ⟨P,Ideal.mem_minimalPrimesFinset.mpr h,l,n,pre,bad⟩
    have all (n:ℕ): (pderiv 3)^[n] f ∈ P:=Classical.byContradiction fun e => ex ⟨n,e⟩
    obtain ⟨x,hx,out,on⟩:=closed_cutter pair box.1 h all
      (fun n => by simpa only [Function.iterate_succ_apply] using all (n+1))
    exact ⟨x,hx,out,fun _ _ l => on _ l⟩
  have hb:1 ≤ (shape4 f).b:=one_le_totalDegree_of_irreducible hi
  have sub:boundary Γ s f ⊆ Γ:=by
    intro a ha
    simp only [boundary,mem_filter] at ha
    exact ha.1
  have h:=boundary_bill hm sub pair box.1
    (b:= (shape4 f).b-1) bd
    (fun _ ha => by simp only [boundary,mem_filter] at ha; exact ⟨ha.2.1,ha.2.2.1⟩) charge
  rw [Nat.cast_sub hb,Nat.cast_one] at h
  rw [Crit01.topBoundary,mul_comm _ (Crit01.ordinary _)]
  have pos:0 ≤ Crit01.ordinary (shape4 f).b:=by
    have:=Crit01.lam_pos
    unfold Crit01.ordinary
    positivity
  refine h.trans (mul_le_mul_of_nonneg_left ?_ pos)
  rw [mul_sub,mul_one,pow_two]
  exact sub_le_sub_left (show (1:ℝ) ≤ (shape4 f).b by exact_mod_cast hb) _

private theorem constant_iter (h:f ∈ P) (hz:f.degreeOf 3 = 0) :
    ∀ n:ℕ,(pderiv 3)^[n] f ∈ P:=by
  intro n
  cases n with
  | zero => exact h
  | succ n =>
    rw [Function.iterate_succ_apply,MvPolynomial.pderiv_eq_zero_of_degreeOf_eq_zero hz]
    have he: (pderiv (3:Fin 4))^[n] (0:Jets) = 0:=by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply',ih,map_zero]
    rw [he]
    exact P.zero_mem

private theorem flow_outside (hi:Irreducible f) (rep:Proof05.Represents f F)
    (cap: (shape4 f).b ≤ 358) (hl: (shape4 f).t = 0) :
    ¬ f ∣ nativeRow (partialFlow F):=by
  intro h
  have hd:F.totalDegree = (shape4 f).b:=congrArg K1_13.Shape.b rep.shape_eq
  have hp:1 ≤ (shape4 f).b:=one_le_totalDegree_of_irreducible hi
  have absent (i:Fin 4) (hz:F.degreeOf i = 0) (j:Fin 3) (eq:j.succ = i) :
      F.degreeOf j.castSucc = 0:=by
    subst i
    have hx:nativeRow (pderiv j.succ (partialFlow F)) ∈ Ideal.span {f}:=by
      obtain ⟨q,e⟩:=rep.dvd.trans h
      rw [show nativeRow (pderiv j.succ (partialFlow F)) =
          pderiv j.succ (nativeRow (partialFlow F)) by
            simp only [Part25.nativeRow,MvPolynomial.pderiv_map],
        e,MvPolynomial.pderiv_mul,
        show pderiv j.succ (nativeRow F) = 0 by
          rw [Part25.nativeRow,MvPolynomial.pderiv_map,
            MvPolynomial.pderiv_eq_zero_of_degreeOf_eq_zero hz,map_zero],
        zero_mul,zero_add]
      exact (Ideal.span {f}).mul_mem_right _ (rep.mem (Ideal.mem_span_singleton_self _))
    have hdvd:=Ideal.mem_span_singleton.mp (flow_pull (F:=F) j hz hx)
    apply missing_var (hd.le.trans cap)
    by_contra hn
    have l:= (Proof05.box_dvd (Proof05.row_nonzero hn) hdvd).1
    rw [Proof05.row_shape] at l
    change (shape4 f).b ≤ (pderiv j.castSucc F).totalDegree at l
    have u:=MvPolynomial.weightedTotalDegree_pderiv_le_sub (1:Fin 4 → ℕ) j.castSucc F
    rw [MvPolynomial.weightedTotalDegree_one,MvPolynomial.weightedTotalDegree_one,
      Pi.one_apply] at u
    omega
  have h₃:F.degreeOf 3 = 0:=by change (shape F).t = 0; rwa [rep.shape_eq]
  have h₂:=absent 3 h₃ 2 rfl
  have h₁:=absent 2 h₂ 1 rfl
  have h₀:=absent 1 h₁ 0 rfl
  have hall (i:Fin 4):F.degreeOf i = 0:=by
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
    · exact h₃
  have h0:F.totalDegree ≤ 0:=by
    apply Finset.sup_le
    intro m hm
    have e:m = 0:=by
      ext i
      exact Nat.eq_zero_of_le_zero (MvPolynomial.degreeOf_le_iff.mp (hall i).le m hm)
    simp [e]
  omega

theorem lower_pair (hi:Irreducible f) (rep:Proof05.Represents f F)
    (box:InBox (shape4 f) ⟨358,155,48⟩) (hl: (shape4 f).t = 0) :
    ∃ g:Jets,Proof06.Pair f g ∧ (shape4 g).b ≤ (shape4 f).b ∧ (shape4 g).t = 0 ∧
      ∀ a ∈ Crit01.lowerBoundary Γ s F,g ∈ mark s a:=by
  have hF: (shape F).t = 0:=by rwa [rep.shape_eq]
  have hb:=Proof05.lower_flow_box hF (by unfold Proof05.FitsPoint; rwa [rep.shape_eq])
  have cap: (partialFlow F).totalDegree ≤ (shape4 f).b:=by
    rw [← rep.shape_eq]; exact hb.1
  have mk (g:Jets) (bd: (shape4 g).b ≤ (shape4 f).b) (hd: ¬ f ∣ g) :
      Proof06.Pair f g:=
    ⟨hi,hi.isRelPrime_iff_not_dvd.mpr hd,
      Nat.mul_le_mul box.1 ((bd.trans box.1).trans (by decide:358 ≤ 32160))⟩
  by_cases hz: (partialFlow F).degreeOf 3 = 0
  · have bd: (shape4 (nativeRow (partialFlow F))).b ≤ (shape4 f).b:=by
      rw [Proof05.row_shape]; exact cap
    refine ⟨_,mk _ bd (flow_outside hi rep box.1 hl),bd,?_,?_⟩
    · rw [Proof05.row_shape]; exact hz
    · exact fun a ha => Proof05.row_mem.mpr (Proof05.lower_flow_at hF (mem_filter.mp ha).2.1)
  let G:=separant (partialFlow F)
  have hn:G ≠ 0:=fun h => hz (missing_var (cap.trans box.1) h)
  have hd: (shape4 (nativeRow G)).b ≤ (shape4 f).b-1:=by
    rw [Proof05.row_shape]
    have d:=MvPolynomial.weightedTotalDegree_pderiv_le_sub (1:Fin 4 → ℕ) 3 (partialFlow F)
    rw [MvPolynomial.weightedTotalDegree_one,MvPolynomial.weightedTotalDegree_one,
      Pi.one_apply] at d
    exact d.trans (Nat.sub_le_sub_right cap 1)
  have nd: ¬ f ∣ nativeRow G:=by
    intro h
    have:= (Proof05.box_dvd (Proof05.row_nonzero hn) h).1.trans hd
    have hp:1 ≤ (shape4 f).b:=one_le_totalDegree_of_irreducible hi
    omega
  have bd:=hd.trans (Nat.sub_le _ _)
  refine ⟨_,mk _ bd nd,bd,?_,fun _ ha => Proof05.row_mem.mpr (mem_filter.mp ha).2.2⟩
  rw [Proof05.row_shape]
  have t: (partialFlow F).degreeOf 3 ≤ 1:=hb.2.2
  exact Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_pderiv_le_sub_one 3 (partialFlow F)).trans
    (Nat.sub_eq_zero_of_le t).le)

theorem lower_boundary (hm:Part19.Messages6979 w Γ s) (hi:Irreducible f)
    (box:InBox (shape4 f) ⟨358,155,48⟩) (hl: (shape4 f).t = 0)
    (rep:Proof05.Represents f F) :
    ((Crit01.lowerBoundary Γ s F).card:ℝ) ≤
      (↑((shape4 f).b^2:ℕ):ℝ) * Crit01.ordinary (shape4 f).b:=by
  obtain ⟨g,pair,bd,ht,hit⟩:=lower_pair (Γ:=Γ) (s:=s) hi rep box hl
  rw [Nat.cast_pow,pow_two,mul_comm]
  refine boundary_bill hm (filter_subset _ _) pair box.1 bd ?_ ?_
  · intro a ha
    obtain ⟨u,hu,he⟩:=rep.eq
    have h:nativeRow F ∈ mark s a:=Proof05.row_mem.mpr (mem_filter.mp ha).2.1
    rw [he] at h
    exact ⟨((mark s a).unit_mul_mem_iff_mem ((isUnit_iff_ne_zero.mpr hu).map MvPolynomial.C)).mp h,
      hit a ha⟩
  · intro P h
    have hf:f ∈ P:=h.le (Ideal.subset_span (by simp))
    have hg:g ∈ P:=h.le (Ideal.subset_span (by simp))
    obtain ⟨x,hx,out,on⟩:=closed_cutter pair box.1 h
      (constant_iter hf hl) (constant_iter hg ht)
    exact ⟨x,hx,out,fun _ _ l => on _ l⟩

end
end Koala6979.Solve15
