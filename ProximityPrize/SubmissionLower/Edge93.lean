import ProximityPrize.SubmissionLower.Weight93
import ProximityPrize.SubmissionLower.Solve15Rates
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
/-- This part of the proof does not use higher contact. -/
local instance (priority := low) contactEdge93 : ContactRegime87 := ⟨0⟩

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


theorem pointCost93 (f:Jets) (a:(shape4 f).b ≤ 386) (b:(shape4 f).j ≤ 167) :
    (2*Crit01.lam+1)*Crit01.polar 386 170 f 386 170 ≤ (wall96 (shape4 f).b):=by
  have hh (v w:ℕ):Proof04.axis (0:Fin 2) ![v,w] = (v:ℝ):=rfl
  have hy (v w:ℕ):Proof04.axis (1:Fin 2) ![v,w] = (w:ℝ):=rfl
  have hb:((shape4 f).b:ℝ) ≤ 386:=by exact_mod_cast a
  have hj:((shape4 f).j:ℝ) ≤ 167:=by exact_mod_cast b
  unfold Crit01.polar Proof04.pol4 Proof04.combine₄ Crit01.ray
  simp only [Proof04.p₄,AddMonoidHom.sub_apply,AddMonoidHom.smul_apply,nsmul_eq_mul,
    hh,hy,Nat.cast_one,Nat.cast_ofNat]
  unfold wall96
  norm_num [Crit01.lam,Part25.lowLambda]
  <;> linarith only [hj]

theorem priced93 (hm:Part19.Messages6979 w Γ s) (pair:Proof06.Pair f g)
    (box:InBox (shape4 f) ⟨386,167,51⟩) (bd:(shape4 g).b≤386) (ij:(shape4 g).j≤170)
    (A:Surface→Finset K) (sub:∀ P, A P ⊆ Γ)
    (charge:∀ P,(Ideal.span {f,g}).IsMinimalPrime P →
       ∃ x:Jets,(shape4 x).b ≤ (shape4 f).b ∧ (shape4 x).j ≤ 170 ∧ x ∉ P ∧
         ∀ a ∈ A P,cut P x ≤ mark s a):
    (((components f g).biUnion A).card:ℝ) ≤ (wall96 (shape4 f).b):=by
  have pos:0≤2*Crit01.lam+1:=by linarith only [Crit01.lam_pos]
  refine le_trans (Crit01.pair_bill dir93 pair bd ij A pos ?_)
    (pointCost93 f (box.1.trans (by decide)) (box.2.1.trans (by decide)))
  intro P h fin _
  obtain ⟨x,hx,jx,out,on⟩:=charge P h
  have h1: (1:ℝ) ≤ mult f g P:=by exact_mod_cast pair.positive h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left fin.nonneg h1) pos)
  exact all_family93 hm h.isPrime (pair.dim h) fin out (hx.trans (box.1.trans (by decide))) jx
    (show f∈P from h.le (Ideal.subset_span (by simp))) pair.irred box.1
    (box.2.1.trans (by decide)) (sub P) on

theorem closed_cutter93 (pair:Proof06.Pair f g) (cap: (shape4 f).b ≤ 386) (lim:(shape4 f).j≤167)
    (h: (Ideal.span {f,g}).IsMinimalPrime P)
    (hf: ∀ n:ℕ,(pderiv 3)^[n] f ∈ P) (hg: ∀ n:ℕ,(pderiv 3)^[n] g ∈ P) :
    ∃ x:Jets,(shape4 x).b ≤ (shape4 f).b ∧ (shape4 x).j ≤ 170 ∧ x ∉ P ∧ allMarks P x:=by
  rcases alternative93 h.isPrime (show f ∈ P from hf 0) pair.irred cap lim with h' | ⟨x,_,_,hx,out⟩
  · exact h'
  · exact (out (closed_pair pair h hf hg x hx)).elim

private theorem constant_iter93 (h:f ∈ P) (hz:f.degreeOf 3 = 0) :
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

private theorem flow_outside93 (hi:Irreducible f) (rep:Proof05.Represents f F)
    (cap: (shape4 f).b ≤ 386) (hl: (shape4 f).t = 0) :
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

theorem lower_pair93 (hi:Irreducible f) (rep:Proof05.Represents f F)
    (box:InBox (shape4 f) ⟨386,167,51⟩) (hl: (shape4 f).t = 0) :
    ∃ g:Jets,Proof06.Pair f g ∧ (shape4 g).b ≤ (shape4 f).b ∧ (shape4 g).j≤170 ∧ (shape4 g).t = 0 ∧
      ∀ a ∈ Crit01.lowerBoundary Γ s F,g ∈ mark s a:=by
  have hF: (shape F).t = 0:=by rwa [rep.shape_eq]
  have hb:=Proof05.lower_flow_box hF (by unfold Proof05.FitsPoint; rwa [rep.shape_eq])
  have cap: (partialFlow F).totalDegree ≤ (shape4 f).b:=by
    rw [← rep.shape_eq]; exact hb.1
  have mk (g:Jets) (bd: (shape4 g).b ≤ (shape4 f).b) (hd: ¬ f ∣ g) :
      Proof06.Pair f g:=
    ⟨hi,hi.isRelPrime_iff_not_dvd.mpr hd,
      Nat.mul_le_mul box.1 ((bd.trans box.1).trans (by decide:386 ≤ 32160))⟩
  by_cases hz: (partialFlow F).degreeOf 3 = 0
  · have bd: (shape4 (nativeRow (partialFlow F))).b ≤ (shape4 f).b:=by
      rw [Proof05.row_shape]; exact cap
    refine ⟨_,mk _ bd (flow_outside93 hi rep box.1 hl),bd,?_,?_,?_⟩
    · rw [Proof05.row_shape];exact hb.2.1.trans (by change 168 ≤ 170;decide)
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
  refine ⟨_,mk _ bd nd,bd,?_,?_,fun _ ha => Proof05.row_mem.mpr (mem_filter.mp ha).2.2⟩
  · rw [Proof05.row_shape];exact (sepIndex93 (partialFlow F) 3).trans (hb.2.1.trans (by change 168 ≤ 170;decide))
  rw [Proof05.row_shape]
  have t: (partialFlow F).degreeOf 3 ≤ 1:=hb.2.2
  exact Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_pderiv_le_sub_one 3 (partialFlow F)).trans
    (Nat.sub_eq_zero_of_le t).le)


theorem lowerBoundary93 (hm:Part19.Messages6979 w Γ s) (hi:Irreducible f)
    (box:InBox (shape4 f) ⟨386,167,51⟩) (hl:(shape4 f).t = 0)
    (rep:Proof05.Represents f F) :
    ((Crit01.lowerBoundary Γ s F).card:ℝ) ≤ (wall96 (shape4 f).b):=by
  obtain ⟨g,pair,bd,jg,ht,hit⟩:=lower_pair93 (Γ:=Γ) (s:=s) hi rep box hl
  let L:=Crit01.lowerBoundary Γ s F
  have sub:L ⊆ Γ:=filter_subset _ _
  have cover:L ⊆ (components f g).biUnion (overMarks L s):=by
    intro a ha
    obtain ⟨u,hu,he⟩:=rep.eq
    have h:nativeRow F ∈ mark s a:=Proof05.row_mem.mpr (mem_filter.mp ha).2.1
    rw [he] at h
    have hf:f ∈ mark s a:=
      ((mark s a).unit_mul_mem_iff_mem ((isUnit_iff_ne_zero.mpr hu).map MvPolynomial.C)).mp h
    obtain ⟨P,hP,inc⟩:=Crit01.select_pair (mark_prime s a) hf (hit a ha)
    exact mem_biUnion.mpr ⟨P,hP,mem_filter.mpr ⟨ha,inc⟩⟩
  refine (Nat.cast_le.mpr (card_le_card cover)).trans (priced93 hm pair box
    (bd.trans (box.1.trans (by decide))) jg _ (fun _=>(filter_subset _ _).trans sub) ?_)
  intro P h
  have hf:f ∈ P:=h.le (Ideal.subset_span (by simp))
  have hg:g ∈ P:=h.le (Ideal.subset_span (by simp))
  obtain ⟨x,hx,jx,out,on⟩:=closed_cutter93 pair box.1 (box.2.1.trans (by decide)) h
    (constant_iter93 hf hl) (constant_iter93 hg ht)
  exact ⟨x,hx,jx,out,fun _ ha=>cut_le.mpr ⟨(mem_filter.mp ha).2,on _ (mem_filter.mp ha).2⟩⟩

end
end Koala6979.Solve15
