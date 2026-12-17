import ProximityPrize.SubmissionLower.Link14Sites
import ProximityPrize.SubmissionLower.Critical10Pair

/-! The singular open of an early factor. Use the predecessor for the
chart and for descent, and the original pair for the multiplicity. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

variable [regime87 : ContactRegime87]

namespace Koala6979.Link14
noncomputable section
open Finset
open K1_13 (Geom Row atJet extend shape InBox)
open K1_13_6 (GenericField GeoJets markIdeal separant)
open P1 (K)
open Part19 (Messages6979)
open Join03 (Word Messages Surface Jets mark Head)
open Crit01 (earlyPiece Pre Positive FiniteSize size lam)
open Proof06 (Pair mult)
open Proof04 (rowMap up)
open Part26 (extendJets)
open Koala6978.Jet4.Subcase2bCore (shape4 shape4_b_eq)
open Koala6978.Jet4.AlgGeo (totalDeriv map_rename_castSucc_isPrime comap_map_rename_castSucc)
open MvPolynomial (pderiv weightedTotalDegree affineHilbertPolynomial
  principalCut_natDegree_affineHilbertPolynomial_add_one)
open scoped BigOperators Classical

local instance:Fact (Nat.Prime K1.p):= ⟨Koala6978.Jet4.AlgGeo.k1_p_prime⟩

variable {w:Word} {s:Messages} {Γ seed A:Finset K} {H:Head w}
  {f g q:Jets} {F:Row 4} {P:Surface} {b j:ℕ}

/-- The singular divisor may be nonreduced. Compute its closed fibre
using the transverse pair (g,f) on the same native prime. -/
theorem compare_pre (h:Pre f g P) (p:Pair f (pderiv 3 f))
    (hp: (Ideal.span {f,pderiv 3 f}).IsMinimalPrime P) :
    ∃ B:Ideal GeoJets,∃ hb:B.IsPrime,B.comap extendJets = P ∧
      (∀ T:Polynomial Geom,P ≤ Part25.nativeMark T → B ≤ markIdeal T) ∧
      K1_13_6.cycleLength (P.map extendJets) B hb = 1 ∧
      K1_13_6.cycleLength ((Ideal.span {f,pderiv 3 f}).map extendJets) B hb =
        (mult f (pderiv 3 f) P:ℕ∞):=by
  obtain ⟨B,hb,«over»⟩:=Crit10.above hp.isPrime
  have deg:=Join14.degree_bound h.other h.pair.irred.ne_zero h.pair.proper hb «over»
  have small: (↑(g.totalDegree * f.totalDegree):ℕ∞) < (K1.p:ℕ∞):=by
    exact_mod_cast Part26.length_guard h.pair.small
  obtain ⟨i,hi⟩:=Join14.native_direction h.other h.pair.proper h.openChart hb «over»
    (deg.trans_lt small)
  have one:=Join14.fibre_one hb «over»
    (Part26.branch_local_eq h.other h.pair.proper h.openChart i hi hb «over»)
  exact ⟨B,hb,«over»,fun _ hM => Part25.branch_le_mark «over» hM,one,
    (Join14.length_eq_of_fibre_one hp hb «over» one).symm.trans (p.length_eq hp)⟩

theorem cylinder_dim (p:Pair f q) (hp: (Ideal.span {f,q}).IsMinimalPrime P) :
    (affineHilbertPolynomial (P.map up)).natDegree = 3:=by
  letI:=hp.isPrime
  have contracted: (P.map up).comap up = P:=comap_map_rename_castSucc P
  have minimal: ((Ideal.span {f,q}).map up).IsMinimalPrime (P.map up):=by
    refine ⟨⟨map_rename_castSucc_isPrime P,Ideal.map_mono hp.le⟩,?_⟩
    intro J hJ hle
    have hj: (Ideal.span {f,q}) ≤ J.comap up:=Ideal.map_le_iff_le_comap.mp hJ.2
    exact Ideal.map_le_iff_le_comap.mpr
      (hp.2 ⟨hJ.1.comap up,hj⟩ ((Ideal.comap_mono hle).trans_eq contracted))
  rw [Ideal.map_span,Set.image_insert_eq,Set.image_singleton,Ideal.span_insert] at minimal
  have hu:=Proof04.up_prime p.irred.prime
  letI hl: (Ideal.span {up f}).IsPrime:= (Ideal.span_singleton_prime hu.ne_zero).mpr hu
  have hn:up q ∉ Ideal.span {up f}:=fun hm => p.irred.not_isUnit
    (p.proper (dvd_refl _) (Ideal.mem_span_singleton.mp ((Proof04.up_mem _ _).mp hm)))
  have h₁:=MvPolynomial.natDegree_affineHilbertPolynomial_span_singleton_add_one
    hu.ne_zero hl.ne_top
  rw [Nat.card_fin] at h₁
  have h₂:=principalCut_natDegree_affineHilbertPolynomial_add_one hn minimal
  change (affineHilbertPolynomial (Ideal.span {up f})).natDegree + 1 = 5 at h₁
  omega

theorem cone_sites (hm:Messages6979 w A s) (hb:0 < b)
    (fit:Fits F (Part23.graphCap b j)) (reg:Regular s A F)
    (p:Pair f q) (hp: (Ideal.span {f,q}).IsMinimalPrime P)
    (hs:rowMap (Proof04.slope F) ∉ P) :
    Crit02.ConeSites hb j P w s A F:=by
  have proper:rowMap (totalDeriv F) ∉ P.map up:=by
    rw [Proof04.flow_eq]
    exact Crit02.proper_over _ _ _ hs
  letI:=hp.isPrime
  letI: (P.map up).IsPrime:=map_rename_castSucc_isPrime P
  intro Q hQ L sub ne onQ
  have dim:=cylinder_dim p hp
  have step:=principalCut_natDegree_affineHilbertPolynomial_add_one proper hQ
  exact double_sites (hm.mono sub) fit (reg.mono sub) ne onQ hQ.isPrime (by omega)

theorem pre_open (hi:Irreducible f) (box:InBox (shape4 f) ⟨386,167,51⟩)
    (ht:0 < (shape4 f).t) (hP: (Ideal.span {f,pderiv 3 f}).IsMinimalPrime P)
    (ne: (earlyPiece Γ seed s f P).Nonempty) :
    ∃ g,Pre f g P ∧ (shape4 g).j ≤ (shape4 f).j ∧ g ∈ P ∧
      ∀ a ∈ earlyPiece Γ seed s f P,P ≤ mark s a ∧ pderiv 3 g ∉ mark s a:=by
  rcases Proof06.singular_charts (Crit01.slope hi box ht) hi ht hP with all |
    ⟨r,g,v,hr,prev,eq,hg,hv,out,sep,reg,wg,alt,other⟩
  · obtain ⟨a,ha⟩:=ne
    obtain ⟨_,pm,k,_,out⟩:=mem_filter.mp ha
    exact (out (pm (all (k+1)))).elim
  have hd:g ∣ (pderiv 3)^[r] f:= ⟨v,eq⟩
  have hx: (pderiv 3)^[r] f ≠ 0:=by
    rw [eq]
    exact mul_ne_zero alt.irred.ne_zero (fun he => hv (by rw [he]; exact P.zero_mem))
  have low (i:ℕ):InBox (shape4 ((pderiv 3)^[i] f)) (shape4 f):=by
    induction i with
    | zero => exact ⟨le_rfl,le_rfl,le_rfl⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨?_,(MvPolynomial.weightedTotalDegree_pderiv_le Fin.val _ _).trans ih.2.1,
        (MvPolynomial.degreeOf_pderiv_le_sub_one 3 _).trans ((Nat.sub_le _ _).trans ih.2.2)⟩
      rw [shape4_b_eq]
      exact (MvPolynomial.weightedTotalDegree_pderiv_le 1 _ _).trans
        ((shape4_b_eq _).ge.trans ih.1)
  have bd:=Proof05.box_trans (Proof05.box_dvd hx hd) (low r)
  have small:=Proof05.box_trans bd box
  refine ⟨g,⟨alt,other,sep,⟨small.1,small.2.1.trans (by decide),small.2.2⟩,
    wg,r,hr,prev,hd,out⟩,bd.2.1,hg,?_⟩
  intro a ha
  obtain ⟨_,pm,i,hprev,hout⟩:=mem_filter.mp ha
  have he:i = r:=le_antisymm
    (le_of_not_gt fun lt => out (hprev (r+1) lt))
    (le_of_not_gt fun lt => hout (pm (prev (i+1) lt)))
  subst i
  exact ⟨pm,(reg _ pm hout).1⟩

theorem lam_eq:lam = Crit02.lambda:=by
  norm_num [lam,Part25.lowLambda,Crit02.lambda]

/-- Exact singular field of EarlyCounts. The use of the geometric
length is on the original singular pair, even at split primes. -/
theorem singular (hm:Messages6979 w Γ s) (hf:f ∈ H.factors)
    (hv:Positive (shape4 f).b ((shape4 f).j+1)) (P:Surface)
    (hP: (Ideal.span {f,pderiv 3 f}).IsMinimalPrime P)
    (fin:FiniteSize hv P) (ne: (earlyPiece Γ seed s f P).Nonempty) :
    ((earlyPiece Γ seed s f P).card:ℝ) ≤
      3*lam^2*((mult f (pderiv 3 f) P:ℝ)*size hv P):=by
  let A:=earlyPiece Γ seed s f P
  have sub:A ⊆ Γ:= (filter_subset _ _).trans sdiff_subset
  have hi:=H.irr _ hf
  have ht:= (H.top _ hf).1
  have box:=Crit01.head_box hf
  have sl:=Crit01.slope hi box ht
  obtain ⟨pair,_,_⟩:=sl.pair_derivative hi ht
  obtain ⟨g,pre,hj,hg,reg⟩:=pre_open hi box ht hP ne
  obtain ⟨F,rep⟩:=Proof05.representative pre.pair.irred
  have here:Regular s A F:=fun a ha =>
    Crit01.physical_regular rep ((reg _ ha).1 hg) (reg _ ha).2
  have hb:=sl.pos
  have hd: (shape4 g).b ≤ (shape4 f).b:= (shape4_b_eq g).le.trans pre.fit.total
  have fit:Fits F (Part23.graphCap (shape4 f).b (shape4 f).j):=by
    constructor
    · intro i
      fin_cases i
      · exact hb
      · exact Nat.succ_pos _
      · exact Nat.zero_lt_one
    · rw [MvPolynomial.weightedTotalDegree_one]
      change (shape F).b ≤ (shape4 f).b+1
      rw [rep.shape_eq]
      exact hd.trans (Nat.le_succ _)
    · rw [← K1_13_1.indexDegree_eq]
      change (shape F).j ≤ (shape4 f).j+1+2
      rw [rep.shape_eq]
      exact hj.trans (by omega)
  have hs:rowMap (Proof04.slope F) ∉ P:=by
    obtain ⟨a,ha⟩:=ne
    have hsep:= (here _ ha).2
    intro h
    have hz:atJet (Proof04.slope F) (extend (s a)) = 0:=
      Proof05.row_mem.mp ((reg _ ha).1 h)
    letI:CharP Geom K1.p:=charP_of_injective_ringHom K1_13.embed.injective K1.p
    letI:CharP (Polynomial Geom) K1.p:=charP_of_injective_ringHom Polynomial.C_injective K1.p
    have nz: ((3+1:ℕ):Polynomial Geom) ≠ 0:=
      fun h0 => (by decide: ¬ K1.p ∣ 3+1) ((CharP.cast_eq_zero_iff _ K1.p _).mp h0)
    unfold Proof04.slope atJet at hz
    rw [map_mul,MvPolynomial.eval_C] at hz
    exact hsep ((mul_eq_zero.mp hz).resolve_left nz)
  have sites:=cone_sites (hm.mono sub) hb fit here pair hP hs
  have cone:=Crit02.cone_build hb pre.pair.irred rep hd hj hg ne
    (fun a ha => by rw [← Crit01.mark_eq]; exact (reg a ha).1)
    (fun a ha => by rw [← Crit01.mark_eq]; exact (reg a ha).2) sites
  obtain ⟨B,hB,«over»,_,_,len⟩:=compare_pre pre pair hP
  letI:=hB
  have incl: (Ideal.span {f,pderiv 3 f}).map extendJets ≤ B:=
    Ideal.map_le_iff_le_comap.mpr (hP.le.trans_eq «over».symm)
  have low:1 ≤ K1_13_6.cycleLength ((Ideal.span {f,pderiv 3 f}).map extendJets) B hB:=
    Koala6978.Jet4.AlgGeo.cycleLength_pos incl
  rw [len] at low
  have hw: (1:ℝ) ≤ mult f (pderiv 3 f) P:=by exact_mod_cast low
  have hn:=fin.nonneg
  obtain ⟨c,upP⟩:=fin
  have pay:=Crit02.pay_cone (hm.mono sub) hP.isPrime upP cone
  rw [lam_eq]
  exact pay.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hn hw) (by positivity))


end
end Koala6979.Link14
