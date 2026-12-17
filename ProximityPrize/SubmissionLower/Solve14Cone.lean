import ProximityPrize.SubmissionLower.Solve14Graph
import ProximityPrize.SubmissionLower.Solve14Union

/-!
# Singular predecessor surfaces

On the open where the predecessor has a nonzero last partial, the
incidence cone contracts to the given surface prime. Its prime above
the differentiated equation is a first divisor of the predecessor
graph. Apply the two-site estimate in the enlarged measuring direction.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

variable [regime87 : ContactRegime87]

namespace Koala6979.Solve14
noncomputable section
open Finset
open scoped Classical
open P1 (K I)
open K1_13 (Row extend atJet InBox)
open K1_13_6 (GenericField)
open Koala6978.Jet4.AlgGeo (map_rename_castSucc_isPrime comap_map_rename_castSucc)
open Koala6978.Jet4.Subcase2bCore (shape4 shape4_b_eq one_le_totalDegree_of_irreducible)
open Proof04 (up rowMap deg idx slope)
open Part23 (five graphCap)
open MvPolynomial (pderiv)
open Crit02 (lambda)
variable {s:Scalar} {Δ Γ:Labels} {w:I → K} {F:Row 4}
    {f g:Four} {P:Ideal Four} {Q:Ideal Five} {b j:ℕ}

-- Principal ideal theorem in the quotient, as in Fast076 at 26c6d07.
private theorem eq_of_prime_between {R:Type*} [CommRing R] [IsNoetherianRing R]
    {P I Q:Ideal R} {t:R} (hP:P.IsPrime) (hI:I.IsPrime)
    (hQ:Q ∈ (P ⊔ Ideal.span {t}).minimalPrimes) (hPI:P ≤ I) (hIQ:I ≤ Q)
    (hne:I ≠ Q):I = P:=by
  let f:R →+* R ⧸ P:=Ideal.Quotient.mk P
  have:=hQ.isPrime
  have hPQ:=hPI.trans hIQ
  have hh: (Q.map f).height ≤ 1:=Ideal.map_height_le_one_of_mem_minimalPrimes hQ
  have: (Q.map f).IsPrime:=Ideal.isPrime_map_quotientMk_of_isPrime hPQ
  have hi: (I.map f).IsPrime:=Ideal.isPrime_map_quotientMk_of_isPrime hPI
  have hlt:I.map f < Q.map f:=by
    refine lt_of_le_of_ne (Ideal.map_mono hIQ) fun he => hne ?_
    calc
      I = (I.map f).comap f:= (Ideal.comap_map_mk hPI).symm
      _ = (Q.map f).comap f:=congrArg (Ideal.comap f) he
      _ = Q:=Ideal.comap_map_mk hPQ
  have hz:= (Ideal.height_le_iff (n:=1)).mp hh (I.map f) hi hlt
  have hbot:=Ideal.height_eq_zero_iff_eq_bot.mp (Order.lt_one_iff.mp hz)
  calc
    I = (I.map f).comap f:= (Ideal.comap_map_mk hPI).symm
    _ = RingHom.ker f:=by rw [hbot,RingHom.ker_eq_comap_bot]
    _ = P:=Ideal.mk_ker

theorem cone_contract (hp:P.IsPrime) (hd:openCoord F ∉ Q)
    (hQ: (P.map up ⊔ Ideal.span {derived F}).IsMinimalPrime Q) :
    Q.comap up = P:=by
  let U:=Q.comap (up:Four →+* Five)
  have hp' : (P.map up).IsPrime:= @map_rename_castSucc_isPrime 4 GenericField _ P hp
  have hu:U.IsPrime:=hQ.isPrime.comap _
  have hu' : (U.map up).IsPrime:= @map_rename_castSucc_isPrime 4 GenericField _ U hu
  have hPU:P ≤ U:=Ideal.map_le_iff_le_comap.mp (le_sup_left.trans hQ.le)
  have hc:rowMap (slope F) ∉ U:=by
    intro e
    apply hd
    rw [openCoord,lifted,Proof04.rowMap_lift]
    exact e
  have hn:U.map up ≠ Q:=by
    intro eq
    have h:derived F ∈ U.map up:=by
      rw [eq]
      exact hQ.le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    rw [derived,Proof04.flow_eq] at h
    exact Crit02.proper_over _ _ _ hc h
  have eq:=eq_of_prime_between hp' hu' hQ (Ideal.map_mono hPU) Ideal.map_comap_le hn
  exact (comap_map_rename_castSucc U).symm.trans
    ((congrArg (Ideal.comap up) eq).trans (comap_map_rename_castSucc P))

theorem cone_face (hf:Proof05.Represents f F)
    (hp: (Ideal.span {f,g}).IsMinimalPrime P) (hd:openCoord F ∉ Q)
    (hQ: (P.map up ⊔ Ideal.span {derived F}).IsMinimalPrime Q) :
    (face F (up g)).IsMinimalPrime Q:=by
  have ctr:=cone_contract hp.isPrime hd hQ
  have hfP:f ∈ P:=hp.le (Ideal.subset_span (by simp))
  have hgP:g ∈ P:=hp.le (Ideal.subset_span (by simp))
  have hu:lifted F ∈ Q:=by
    rw [lifted,Proof04.rowMap_lift]
    exact (le_sup_left.trans hQ.le:P.map up ≤ Q) (Ideal.mem_map_of_mem up (hf.mem hfP))
  have hg:up g ∈ Q:= (le_sup_left.trans hQ.le:P.map up ≤ Q) (Ideal.mem_map_of_mem _ hgP)
  have hbase:graph F ≤ Q:=Proof04.sat_le hQ.isPrime hd
    (sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hu) (le_sup_right.trans hQ.le))
  refine ⟨⟨hQ.isPrime,sup_le hbase ((Ideal.span_singleton_le_iff_mem _).mpr hg)⟩,?_⟩
  intro R hR sub
  have hpair:Part23.pairIdeal (lifted F) (derived F) ≤ R:=
    (Proof04.le_sat _ _).trans (le_sup_left.trans hR.2)
  have hrow:rowMap F ∈ R.comap up:=by
    have e:lifted F ∈ R:=hpair (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
    rw [lifted,Proof04.rowMap_lift] at e
    exact e
  have hfg:Ideal.span {f,g} ≤ R.comap up:=by
    rw [← Part23.pairIdeal_eq,Part23.pairIdeal,sup_le_iff,
      Ideal.span_singleton_le_iff_mem,Ideal.span_singleton_le_iff_mem]
    exact ⟨(R.comap up).mem_of_dvd hf.dvd hrow,
      hR.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self (up g)))⟩
  have le:P ≤ R.comap up:=hp.2 ⟨hR.1.comap _,hfg⟩ ((Ideal.comap_mono sub).trans_eq ctr)
  exact hQ.2 ⟨hR.1,sup_le (Ideal.map_le_iff_le_comap.mpr le) (le_sup_right.trans hpair)⟩ sub

theorem graph_below (hf:Proof05.Represents f F) (pair:Proof06.Pair f g)
    (hP:f ∈ P) (hs:rowMap (slope F) ∉ P) :
    GraphBase F ∧ up g ∉ graph F:=by
  have hp:Prime (rowMap F):= (Crit02.represents_prime pair.irred hf).prime
  have hle:Ideal.span {rowMap F} ≤ P:=
    (Ideal.span_singleton_le_iff_mem _).mpr (hf.mem hP)
  have hc:rowMap (slope F) ∉ Ideal.span {rowMap F}:=fun e => hs (hle e)
  have eq:graph F = Proof04.graphPrime (rowMap F) (rowMap (Proof04.rest F))
      (rowMap (slope F)):=by
    unfold graph openCoord lifted derived
    rw [Proof04.rowMap_lift,Proof04.rowMap_lift,Proof04.flow_eq] <;> rfl
  constructor
  · constructor
    · rw [eq]
      exact Proof04.graph_prime _ hp hc
    · rw [eq]
      exact Proof04.graph_height _ hp hc
  · rw [eq,Proof04.graph_up _ _ hp hc]
    intro h
    exact hp.not_unit (pair.proper hf.dvd (Ideal.mem_span_singleton.mp h))

private theorem ordinary_field {b j:ℕ} (F:Row 4) (hb:2≤b) (hj:3≤j)
    (lt:deg (rowMap F)<b) : field91 F hb hj = Proof04.chartSlices GenericField hb hj:=by
  classical
  have off : ¬ on91 F b j := fun h => lt.ne h.2.2.1
  unfold field91 target91
  rw [ite_eq_right off]
  generalize Proof04.chartSlices GenericField hb hj = V
  cases V with
  | mk space fin mono shift =>
    have eq:∀ (x:Submodule GenericField Five),
        x ⊓ (x ⊔ (vanish91 F).restrictScalars GenericField)=x :=
      fun x => inf_eq_left.mpr le_sup_left
    simp only [trim91,eq]

theorem cone_sites (hm:Part19.Messages6979 w Δ s) (hb:0 < b)
    (hf:Proof05.Represents f F) (pair:Proof06.Pair f g)
    (bd: (shape4 f).b ≤ b) (ij: (shape4 f).j ≤ j)
    (hp: (Ideal.span {f,g}).IsMinimalPrime P) (hfP:f ∈ P)
    (inc: ∀ a ∈ Δ,P ≤ Proof06.point s a)
    (reg: ∀ a ∈ Δ,pderiv 3 f ∉ Proof06.point s a) :
    Crit02.ConeSites hb j P w s Δ F:=by
  intro Q hQ N hN ne onQ
  have siteInc (a:K) (ha:a ∈ Δ) :
      atJet F (extend (s a)) = 0 ∧ openCoord F ∉ point s a:=by
    have eq:=Crit02.prime_mark s a
    refine ⟨(row_iff hf s a).mpr (by rw [eq]; exact inc a ha hfP),?_⟩
    intro e
    apply reg a ha
    rw [← eq,← slope_iff hf]
    exact (lifted_mem _ _ _).mp e
  obtain ⟨a,ha⟩:=ne
  have hd:openCoord F ∉ Q:=fun h => (siteInc a (hN ha)).2 (onQ a ha h)
  have hs:rowMap (slope F) ∉ P:=by
    intro h
    apply hd
    rw [openCoord,lifted,Proof04.rowMap_lift]
    exact (le_sup_left.trans hQ.le:P.map up ≤ Q) (Ideal.mem_map_of_mem _ h)
  obtain ⟨base,proper⟩:=graph_below hf pair hfP hs
  have ht:0 < f.degreeOf 3:=by
    by_contra! h
    apply reg a (hN ha)
    rw [MvPolynomial.pderiv_eq_zero_of_degreeOf_eq_zero (Nat.eq_zero_of_le_zero h)]
    exact Ideal.zero_mem _
  have h1:0 < deg (rowMap F):=by
    rw [row_deg hf]
    exact one_le_totalDegree_of_irreducible pair.irred
  have h2:3 ≤ idx (rowMap F):=by
    rw [row_idx hf]
    exact (Proof04.support_range ht).1
  have fit:FlowFit F (b+1) (j+1+2):=by
    rw [FlowFit,derived,Proof04.flow_eq]
    refine five.box_mono GenericField ?_ (Proof04.flow_five (f:=F) h1 h2)
    intro i
    rw [row_deg hf,row_idx hf]
    fin_cases i
    · exact bd.trans (Nat.le_succ _)
    · exact Nat.add_le_add_right (ij.trans (Nat.le_add_right _ 3)) 1
    · exact le_rfl
  have h:=graph_double (hm.mono hN) base (show 2 ≤ b+1 by omega) (show 3 ≤ j+1+2 by omega)
    fit (fun a ha => siteInc a (hN ha)) proper (cone_face hf hp hd hQ) onQ
  rw [ordinary_field F _ _ (by rw [row_deg hf]; omega)] at h
  exact h

theorem singular_core (hm:Part19.Messages6979 w Δ s)
    (hb:0 < b) (hc:b ≤ 386) (hj:3 ≤ j)
    (hg:Irreducible g) (ht:0 < (shape4 g).t)
    (bd: (shape4 g).b = b) (ij: (shape4 g).j = j)
    (box:InBox (shape4 g) ⟨386,167,51⟩)
    (here: ∀ a ∈ Δ,g ∈ Proof06.point s a) :
    ((Crit02.core s Δ g).card:ℝ) ≤ 3*lambda^2*Crit02.singSize b j:=by
  obtain ⟨sl,_,_,hu⟩:=Crit02.sing_upper hb hc hj hg ht bd ij
  refine Crit02.pay_ordered (Ideal.span {g,pderiv 3 g}) hu (fun _ => False)
    (fun _ ha => Crit02.on_pair ha here) (by positivity) ?_
  intro P hP L hL ne inc _
  obtain ⟨f,wf,alt,ha,hf,_,fj,_,reg⟩:=Crit02.predecessor sl hg ht box hP hL ne inc
  obtain ⟨F,hF⟩:=Proof05.representative alt.irred
  have hU:=hu.of_le hP.le
  have hL' :=hm.mono (hL.trans Crit02.core_sub)
  have hbd:= (shape4_b_eq f).le.trans wf.total
  have hij:=fj.trans ij.le
  have h:=Crit02.pay_cone hL' hP.isPrime hU
    (Crit02.cone_build hb alt.irred hF hbd hij hf ne inc reg
      (cone_sites hL' hb hF alt hbd hij ha hf inc reg))
  exact h.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hU.delta_nonneg
    (by exact_mod_cast Crit02.weight_pos (Crit02.plane hb (Nat.succ_pos j)) hP)) (by positivity))

end
end Koala6979.Solve14
