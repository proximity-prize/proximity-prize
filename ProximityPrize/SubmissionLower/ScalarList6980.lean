import ProximityPrize.SubmissionLower.ScalarRegular6980

/-!
# Scalar list at 179633 agreements

The donor and regular covers use the 69.80 construction of r2wholek01, §3.
We separate the roots of a single product of terminal top derivatives
before charging any singular curves. This also pays for every factor
independent of the last jet. On the complementary set a derivative must
leave each relevant curve prime, giving a regular chart on that curve.

The first-order counting argument and the final finite-set partition
adapt our ScalarList6979. The generic elimination, chart and degree
lemmas come from the public lower foundation of SinatrasC and earlier
contributors (26c6d07), via DdCP, DdA3, DdB6, DdZeLOjNb and DdZZ6ou4c.
-/

namespace Koala6980.Join01
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

open i4 (K Source Rz H R₁ errors gap close ae8 nU BL)
open Part07 (A)
open Part11 (Msg Word)
open P5_8 (Equation caps)
open apQ (initial ahT)
open PolynomialDifferential Finset MvPolynomial
open scoped Classical BigOperators

/-- The actual order-127 point bounds after block extraction. -/
def pointShape:Source:= ⟨1,147,46,23,i4.aH1 147 46 23⟩

/-- Elimination is used only for equations independent of the last jet.
The smallest positive top cap meets the hypotheses of the generic lemma. -/
def lowerShape:Source:= ⟨1,147,46,1,i4.aH1 147 46 1⟩

private theorem shape_ok {c:ℕ} (hc:0 < c) (ht:2*c ≤ 46) :
    Rz ⟨1,147,46,c,i4.aH1 147 46 c⟩:=by
  have hm:=i4.b8U (B:=147) (J:=46) (C:=c) (by decide) ht
  refine ⟨(by decide:0 < 1),hc,ht,(by decide:46 ≤ 147),
    (by decide:max i4.N (147 * (147-1)) < i4.p),
    fun j hj => (hm j).mp hj,?_⟩
  intro j hj _
  obtain ⟨hq,hv,hu⟩:= (hm j).mp hj
  refine (hm _).mpr ⟨?_,hv,hu⟩
  change j.a - 1 + j.b + j.c ≤ 147
  change j.a + j.b + j.c ≤ 147 at hq
  omega

theorem pointShape_ok:Rz pointShape:=shape_ok (c:=23) (by decide) (by decide)

theorem lowerShape_ok:Rz lowerShape:=shape_ok (c:=1) (by decide) (by decide)

def lowFee (s:Source):ℕ:=errors A * R₁ s + gap A * H s ^ 2

private theorem add_tail (h:ℕ):h + h*(h-1) = h^2:=by
  cases h with
  | zero => rfl
  | succ h => rw [Nat.succ_sub_one]; ring

private theorem first_order {s:Source} (hs:Rz s) {word:Word} {T:Finset Msg}
    (ht: (T:Set Msg) ⊆ close A word) {Q:DifferentialPolynomial K 1}
    (hq:i4.bRZ s Q) (hroot: ∀ f ∈ T,differentialSpecialization Q f = 0) :
    gap A * T.card ≤ lowFee s:=by
  let U:=T.filter (ae8 Q)
  let V:=T.filter fun f => ¬ ae8 Q f
  obtain ⟨F,hF,hcov⟩:=byX.proof s hs Q hq
  have hcap:=i4.cOg (T:=U) (fun _ hf => ht (mem_filter.mp hf).1)
    Part07.agreement_ok (Or.inl rfl) F (cxe.proof s hs F hF)
    (fun f hf => hcov f (ht (mem_filter.mp hf).1).1 (mem_filter.mp hf).2)
  have hU:gap A * U.card ≤ errors A * R₁ s + gap A * F.count:=by
    have hcast:gap A * U.card ≤ errors A * (1 * R₁ s) + gap A * F.count:=by
      exact_mod_cast hcap
    simpa only [one_mul] using hcast
  obtain ⟨G,hG,hd,htail⟩:=cxf.proof s hs Q hq
  have hV:V.card ≤ H s * (H s - 1):=by
    apply (Polynomial.card_le_degree_of_subset_roots (p:=G) ?_).trans hd
    intro f hf
    obtain ⟨hfT,hsing⟩:=mem_filter.mp (show f ∈ V from hf)
    exact (Polynomial.mem_roots hG).mpr (htail f (ht hfT).1 (hroot f hfT) hsing)
  have hsplit:U.card + V.card = T.card:=card_filter_add_card_filter_not ..
  calc
    gap A * T.card = gap A * U.card + gap A * V.card:=by rw [← Nat.mul_add,hsplit]
    _ ≤ (errors A * R₁ s + gap A * H s) + gap A * (H s * (H s - 1)):=
      Nat.add_le_add (hU.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hF.count) _))
        (Nat.mul_le_mul_left _ hV)
    _ = lowFee s:=by rw [lowFee,add_assoc,← Nat.mul_add,add_tail]

/-- One simultaneous bound for all value and plane equations, including
the vanishing terminal derivatives of factors of positive top degree. -/
theorem lower_count {word:Word} {T:Finset Msg}
    (ht: (T:Set Msg) ⊆ close A word) {D:Equation} (hd:D ≠ 0)
    (hb: (caps D).B ≤ 147) (hj: (caps D).J ≤ 46) (hz: (caps D).C = 0)
    (hroot: ∀ f ∈ T,differentialSpecialization D f = 0) :
    T.card ≤ 5038125897:=by
  have shape:i4.ato lowerShape D:= ⟨hd,hb,hj,hz.le.trans (Nat.zero_le _)⟩
  obtain ⟨Q,hq,liftRoot⟩:=a9N.proof lowerShape lowerShape_ok D shape
  have h:=first_order lowerShape_ok ht hq (fun f hf => by
    refine liftRoot f (ht hf).1 (hroot f hf) ?_
    rintro ⟨G,_,hdiv,_,hsep⟩
    have hzero:G.degreeOf (some (Fin.last 2)) = 0:=
      Nat.eq_zero_of_le_zero ((P5_8_3.caps_dvd hdiv hd).2.2.trans_eq hz)
    have hs:separant G (Fin.last 2) = 0:=pderiv_eq_zero_of_degreeOf_eq_zero hzero
    apply hsep
    change differentialSpecializationHom (d:=2) f (separant G (Fin.last 2)) = 0
    rw [hs,map_zero])
  have hfee:lowFee lowerShape < gap A * 5038125898:=by decide
  exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left (h.trans_lt hfee))

private abbrev topDiff (G:Equation):=separant G (Fin.last 2)

private theorem diff_total (G:Equation) :
    (caps (topDiff G)).B ≤ (caps G).B - 1:=
  weightedTotalDegree_pderiv_le_sub jetDegreeWeight (some (Fin.last 2)) G

private theorem diff_index (G:Equation) :
    (caps (topDiff G)).J ≤ (caps G).J:=
  weightedTotalDegree_pderiv_le i4.indexWeight (some (Fin.last 2)) G

private theorem diff_top (G:Equation) :
    (caps (topDiff G)).C ≤ (caps G).C - 1:=
  jetDegree_separant_le_sub_one G (Fin.last 2)

private theorem diff_ne {G:Equation} (h:0 < (caps G).C) (hc: (caps G).C ≤ 23) :
    topDiff G ≠ 0:=by
  have hchar:jetDegree G (Fin.last 2) < ringChar K:=by
    rw [ringChar.eq K i4.p]
    exact hc.trans_lt (by decide)
  exact separant_ne_zero G (Fin.last 2)
    (jetDegreeCastsNeZero_of_ringChar (Or.inr hchar) _ h le_rfl)

/-- One choice of D works for every prime, including after extending
scalars. When D escapes a prime containing G, take the predecessor of
the first escaping derivative. -/
private structure Terminal (G D:Equation):Prop where
  ne:D ≠ 0
  total: (caps D).B ≤ (caps G).B
  index: (caps D).J ≤ (caps G).J
  top: (caps D).C = 0
  fixed: (caps G).C = 0 → D = G
  chart: ∀ P:Ideal (BL 2),initial G ∈ P → initial D ∉ P →
    ∃ L:Equation,(caps L).B ≤ (caps G).B ∧ (caps L).J ≤ (caps G).J ∧
      initial L ∈ P ∧ initial (topDiff L) ∉ P

private theorem terminal_base {G:Equation} (hg:G ≠ 0) (hc: (caps G).C = 0) :
    Terminal G G:=
  ⟨hg,le_rfl,le_rfl,hc,fun _ => rfl,fun _ hm hn => (hn hm).elim⟩

private theorem terminal_exists (n:ℕ) (G:Equation) (hg:G ≠ 0)
    (hc: (caps G).C ≤ 23) (hn: (caps G).C ≤ n) :
    ∃ D:Equation,Terminal G D:=by
  induction n generalizing G with
  | zero => exact ⟨G,terminal_base hg (Nat.eq_zero_of_le_zero hn)⟩
  | succ n ih =>
    by_cases hz: (caps G).C = 0
    · exact ⟨G,terminal_base hg hz⟩
    have htop:=diff_top G
    have hb: (caps (topDiff G)).B ≤ (caps G).B:=
      (diff_total G).trans (Nat.sub_le _ _)
    have hj:=diff_index G
    obtain ⟨D,hd⟩:=ih (topDiff G) (diff_ne (Nat.pos_of_ne_zero hz) hc)
      (by omega) (by omega)
    refine ⟨D,hd.ne,hd.total.trans hb,hd.index.trans hj,hd.top,
      fun h => (hz h).elim,?_⟩
    intro P hP hD
    by_cases hm:initial (topDiff G) ∈ P
    · obtain ⟨L,hl,hi,he,hs⟩:=hd.chart P hm hD
      exact ⟨L,hl.trans hb,hi.trans hj,he,hs⟩
    · exact ⟨G,le_rfl,le_rfl,hP,hm⟩

private theorem initial_total (G:Equation): (initial G).totalDegree = (caps G).B:=
  congrArg P5_8.Jn.B (P5_8_3.initial_caps G)

private theorem initial_zero (G:Equation) (f:Msg) :
    aeval (ahT f) (initial G) = 0 ↔ differentialSpecialization G f = 0:=by
  rw [MvPolynomial.aeval_eq_eval,apQ.bHS]
  exact ⟨fun h => apQ.bch (h.trans (map_zero apQ.RG).symm),
    fun h => by rw [h,map_zero]⟩

/-- Forget the index constraint on a Taylor test. For a positive prefix
length l, its total degree 1 + 292(l-3) is at most 294l. -/
private theorem predecessor_chart {word:Word} {T:Finset Msg}
    (ht: (T:Set Msg) ⊆ close A word) {G:Equation}
    (hb: (caps G).B ≤ 147) (hj: (caps G).J ≤ 46) :
    Part11.OrdinaryChart word T ahT 147 (initial G) (initial (topDiff G)):=by
  intro U hu hreg
  have hU: (U:Set Msg) ⊆ close A word:=fun _ hf => ht (hu hf)
  have hs (f:Msg) (hf:f ∈ U):MvPolynomial.eval (ahT f) (apQ.T4 G) ≠ 0:=by
    have h:= (hreg f hf).2
    rw [MvPolynomial.aeval_eq_eval,apQ.bHS] at h
    rw [apQ.eom]
    exact h
  have tests:=regular_tests (G:=G) hU hb hj (by decide:2 ≤ 46)
    (fun f hf => (initial_zero G f).mp (hreg f hf).1) hs
  intro S hS hm i hi
  obtain ⟨q,hq,he⟩:=tests S hS hm i hi
  refine ⟨q,?_,he⟩
  have hlt:=Part11.common_lt (w:=word) (S:=S) (fun _ hf => hU (hS hf)) hm
  have hd:q.totalDegree ≤ 1 + 292 * (CJ0.k - (Part11.common word S).card - 3):=by
    rw [totalDegree,Finset.sup_le_iff]
    exact fun _ hu' => (hq hu').1
  change q.totalDegree ≤ 2 * 147 * (CJ0.k - (Part11.common word S).card)
  omega

private def curveCost:ℚ:=147 * (2 * Part11.rate + 1)
private def degreeCost:ℚ:=146 * curveCost

private theorem curveCost_nonneg:0 ≤ curveCost:=by
  norm_num [curveCost,Part11.rate]

private theorem degreeCost_nonneg:0 ≤ degreeCost:=by
  norm_num [degreeCost,curveCost,Part11.rate]

/-- This bound is only required on the curves lying on both equations. -/
private def CurveBound (S:Finset Msg) (g c:BL 2):Prop:=
  ∀ P:Ideal (BL 2),P.IsPrime → (affineHilbertPolynomial P).natDegree = 1 →
    g ∈ P → c ∈ P → ∀ U ⊆ S,(∀ f ∈ U,ahT f ∈ zeroLocus nU P) →
      (U.card:ℚ) ≤ affineDegree P * curveCost

private theorem terminal_curves {G D:Equation} (hd:Terminal G D)
    (hb: (caps G).B ≤ 147) (hj: (caps G).J ≤ 46)
    {word:Word} {T:Finset Msg} (ht: (T:Set Msg) ⊆ close A word)
    (hoff: ∀ f ∈ T,differentialSpecialization D f ≠ 0) :
    CurveBound T (initial G) (initial (topDiff G)):=by
  intro P hp hdim hg _ U hu hon
  rcases U.eq_empty_or_nonempty with he | ⟨f,hf⟩
  · rw [he,card_empty,Nat.cast_zero]
    exact mul_nonneg (affineDegree_nonneg P) curveCost_nonneg
  have hescape:initial D ∉ P:=
    fun hm => hoff f (hu hf) ((initial_zero D f).mp (hon f hf _ hm))
  obtain ⟨L,hl,hi,he,hs⟩:=hd.chart P hg hescape
  have hdeg: (initial (topDiff L)).totalDegree ≤ 147:=by
    rw [initial_total]
    exact (diff_total L).trans ((Nat.sub_le _ _).trans (hl.trans hb))
  have hU: (U:Set Msg) ⊆ close A word:=fun _ ha => ht (hu ha)
  have chart:=predecessor_chart hU (hl.trans hb) (hi.trans hj)
  simpa only [curveCost,Nat.cast_ofNat] using
    Part11.curve_chart_count hU jets_injective.injOn hp hdim hon
      (by decide:0 < 147) he hs hdeg chart

/-- Factor only the first equation over the extension field. The native
separant remains proper on each resulting component by relative primality. -/
private theorem prime_piece {S U:Finset Msg} {g c q:BL 2}
    (rel:IsRelPrime g c) (deg:c.totalDegree ≤ 146)
    (curves:CurveBound S g c) (hc: ∀ f ∈ S,aeval (ahT f) c = 0)
    (sub:U ⊆ S) (irr:Irreducible q) (dvd:q ∣ g)
    (hz: ∀ f ∈ U,aeval (ahT f) q = 0) :
    (U.card:ℚ) ≤ q.totalDegree * degreeCost:=by
  let P:=Ideal.span {q}
  have hp:P.IsPrime:= (Ideal.span_singleton_prime irr.ne_zero).mpr irr.prime
  have hdim: (affineHilbertPolynomial P).natDegree + 1 = 3:=by
    simpa only [Nat.card_fin] using
      natDegree_affineHilbertPolynomial_span_singleton_add_one irr.ne_zero hp.ne_top
  have hproper:c ∉ P:=fun h =>
    irr.isRelPrime_iff_not_dvd.mp (rel.of_dvd_left dvd) (Ideal.mem_span_singleton.mp h)
  have hon (f:Msg) (hf:f ∈ U):ahT f ∈ zeroLocus nU P:=
    mem_zeroLocus_iff_le_ker_aeval.mpr
      ((Ideal.span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr (hz f hf)))
  have bound: (U.card:ℚ) ≤ (146:ℕ) * affineDegree P * curveCost:=by
    refine Part11.cut_bound hp hproper deg hon (fun f hf => hc f (sub hf))
      curveCost_nonneg ?_
    intro Q hQ hdrop V hv hvq
    have hg:g ∈ Q:= (le_sup_left.trans hQ.le)
      (show g ∈ P from Ideal.mem_span_singleton.mpr dvd)
    have hsep:c ∈ Q:= (le_sup_right.trans hQ.le) (Ideal.mem_span_singleton_self _)
    exact curves Q hQ.isPrime (by omega) hg hsep V (hv.trans sub) hvq
  have ha:affineDegree P = q.totalDegree:=affineDegree_span_singleton irr.ne_zero
  simp only [ha,Nat.cast_ofNat] at bound
  exact bound.trans_eq (by unfold degreeCost; ring)

private theorem cut_pieces {S:Finset Msg} {g c:BL 2}
    (rel:IsRelPrime g c) (deg:c.totalDegree ≤ 146)
    (curves:CurveBound S g c) (hc: ∀ f ∈ S,aeval (ahT f) c = 0)
    (p:BL 2) :
    p ≠ 0 → p ∣ g → ∀ U ⊆ S,(∀ f ∈ U,aeval (ahT f) p = 0) →
      (U.card:ℚ) ≤ p.totalDegree * degreeCost:=by
  induction p using WfDvdMonoid.induction_on_irreducible with
  | zero => intro hn; exact (hn rfl).elim
  | unit p hp =>
    intro _ _ U _ hz
    have he:U = ∅ :=by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro f hf
      exact (hp.map (aeval (R:=nU) (ahT f)).toRingHom).ne_zero (hz f hf)
    rw [he,card_empty,Nat.cast_zero]
    exact mul_nonneg (Nat.cast_nonneg _) degreeCost_nonneg
  | mul a q ha iq ih =>
    intro _ hd U hu hz
    let V:=U.filter fun f => aeval (ahT f) q = 0
    let W:=U.filter fun f => ¬ aeval (ahT f) q = 0
    have hv:V ⊆ U:=filter_subset _ _
    have hw:W ⊆ U:=filter_subset _ _
    have hvq:=prime_piece rel deg curves hc (hv.trans hu) iq
      ((dvd_mul_right q a).trans hd) (fun _ hf => (mem_filter.mp hf).2)
    have hwa: ∀ f ∈ W,aeval (ahT f) a = 0:=by
      intro f hf
      have hz' :=hz f (hw hf)
      rw [map_mul] at hz'
      exact (mul_eq_zero.mp hz').resolve_left (mem_filter.mp hf).2
    have hwa' :=ih ha ((dvd_mul_left a q).trans hd) W (hw.trans hu) hwa
    have sum:V.card + W.card = U.card:=card_filter_add_card_filter_not ..
    rw [← sum,Nat.cast_add,totalDegree_mul_of_isDomain iq.ne_zero ha,
      Nat.cast_add,add_mul]
    exact add_le_add hvq hwa'

private theorem singular_factor {G D:Equation} (hg:Irreducible G) (hd:Terminal G D)
    (hb: (caps G).B ≤ 147) (hj: (caps G).J ≤ 46) (hc: (caps G).C ≤ 23)
    {word:Word} {T:Finset Msg} (ht: (T:Set Msg) ⊆ close A word)
    (hz: ∀ f ∈ T,differentialSpecialization G f = 0)
    (hs: ∀ f ∈ T,differentialSpecialization (topDiff G) f = 0)
    (hoff: ∀ f ∈ T,differentialSpecialization D f ≠ 0) :
    (T.card:ℚ) ≤ (caps G).B * degreeCost:=by
  rcases T.eq_empty_or_nonempty with he | ⟨f,hf⟩
  · rw [he,card_empty,Nat.cast_zero]
    exact mul_nonneg (Nat.cast_nonneg _) degreeCost_nonneg
  have hpos:0 < (caps G).C:=by
    apply Nat.pos_of_ne_zero
    intro h
    exact hoff f hf (by rw [hd.fixed h]; exact hz f hf)
  have hrel:IsRelPrime G (topDiff G):=by
    apply hg.isRelPrime_iff_not_dvd.mpr
    intro hdiv
    have hle:= (P5_8_3.caps_dvd hdiv (diff_ne hpos hc)).2.2
    have hlt:=diff_top G
    omega
  have hdeg: (initial (topDiff G)).totalDegree ≤ 146:=by
    rw [initial_total]
    exact (diff_total G).trans (Nat.sub_le_sub_right hb 1)
  have bound:=cut_pieces (q0KdFsb.proof _ _ hrel) hdeg
    (terminal_curves hd hb hj ht hoff)
    (fun u hu => (initial_zero _ _).mpr (hs u hu)) (initial G) (apQ.b6j hg.ne_zero)
    (dvd_refl _) T (Subset.refl T) (fun u hu => (initial_zero _ _).mpr (hz u hu))
  rw [initial_total] at bound
  exact bound

private theorem terminal_product {S:Finset Equation} {D:Equation → Equation}
    (hd: ∀ G ∈ S,Terminal G (D G)) (hb:Part07.total S ≤ 147)
    (hj:Part07.index S ≤ 46) :
    (∏ G ∈ S,D G) ≠ 0 ∧ (caps (∏ G ∈ S,D G)).B ≤ 147 ∧
      (caps (∏ G ∈ S,D G)).J ≤ 46 ∧ (caps (∏ G ∈ S,D G)).C = 0:=by
  have hn: ∀ G ∈ S,D G ≠ 0:=fun G h => (hd G h).ne
  refine ⟨prod_ne_zero_iff.mpr hn,?_,?_,?_⟩
  · calc
      _ = ∑ G ∈ S,(caps (D G)).B:=weightedTotalDegree_prod jetDegreeWeight S D hn
      _ ≤ Part07.total S:=sum_le_sum (fun G h => (hd G h).total)
      _ ≤ 147:=hb
  · calc
      _ = ∑ G ∈ S,(caps (D G)).J:=weightedTotalDegree_prod i4.indexWeight S D hn
      _ ≤ Part07.index S:=sum_le_sum (fun G h => (hd G h).index)
      _ ≤ 46:=hj
  · change (∏ G ∈ S,D G).degreeOf (some (Fin.last 2)) = 0
    rw [← weightedTotalDegree_piSingle,weightedTotalDegree_prod _ S D hn]
    exact sum_eq_zero (fun G h => by rw [weightedTotalDegree_piSingle]; exact (hd G h).top)

private theorem special_of_dvd {G Q:Equation} {f:Msg} (hd:G ∣ Q)
    (hz:differentialSpecialization G f = 0) :
    differentialSpecialization Q f = 0:=by
  obtain ⟨R,he⟩:=hd
  have hg0:differentialSpecializationHom (d:=2) f G = 0:=hz
  rw [he]
  change differentialSpecializationHom (d:=2) f (G * R) = 0
  rw [map_mul,hg0,zero_mul]

/-- Only the factors whose terminal derivatives are nonzero at a given
message need a curve bound there. Their total degree is charged once. -/
private theorem off_product {word:Word} {T:Finset Msg} {S:Finset Equation}
    {D:Equation → Equation} (ht: (T:Set Msg) ⊆ close A word)
    (hi: ∀ G ∈ S,Irreducible G) (hd: ∀ G ∈ S,Terminal G (D G))
    (hcap: ∀ G ∈ S,(caps G).B ≤ 147 ∧ (caps G).J ≤ 46 ∧ (caps G).C ≤ 23)
    (hsum:Part07.total S ≤ 147)
    (hroot: ∀ f ∈ T,∃ G ∈ S,differentialSpecialization G f = 0 ∧
      differentialSpecialization (topDiff G) f = 0)
    (hoff: ∀ f ∈ T,differentialSpecialization (∏ G ∈ S,D G) f ≠ 0) :
    T.card ≤ 1206930830937:=by
  let U (G:Equation):=T.filter fun f => differentialSpecialization G f = 0 ∧
    differentialSpecialization (topDiff G) f = 0
  have hcover:T ⊆ S.biUnion U:=by
    intro f hf
    obtain ⟨G,hg,h⟩:=hroot f hf
    exact mem_biUnion.mpr ⟨G,hg,mem_filter.mpr ⟨hf,h⟩⟩
  have hpart (G:Equation) (hg:G ∈ S): ((U G).card:ℚ) ≤ (caps G).B * degreeCost:=by
    obtain ⟨hb,hj,hc⟩:=hcap G hg
    have hu:U G ⊆ T:=filter_subset _ _
    exact singular_factor (word:=word) (T:=U G) (hi G hg) (hd G hg) hb hj hc
      (fun _ hf => ht (hu hf)) (fun _ hf => (mem_filter.mp hf).2.1)
      (fun _ hf => (mem_filter.mp hf).2.2)
      (fun f hf hz => hoff f (hu hf) (special_of_dvd (dvd_prod_of_mem D hg) hz))
  have hcard:T.card ≤ ∑ G ∈ S,(U G).card:= (card_le_card hcover).trans card_biUnion_le
  have hprice: (T.card:ℚ) < 1206930830938:=by
    calc
      _ ≤ ∑ G ∈ S,((U G).card:ℚ):=by exact_mod_cast hcard
      _ ≤ ∑ G ∈ S,((caps G).B:ℚ) * degreeCost:=sum_le_sum hpart
      _ = (Part07.total S:ℚ) * degreeCost:=by
        rw [← Finset.sum_mul,Part07.total,Nat.cast_sum]
      _ ≤ 147 * degreeCost:=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hsum) degreeCost_nonneg
      _ < _:=by norm_num [degreeCost,curveCost,Part11.rate]
  exact Nat.le_of_lt_succ (by exact_mod_cast hprice)

/-- The split into one lower-order product and the singular curves saves
3,228,523,630 from the integer allowance for all nonregular messages. -/
theorem nonregular_count {word:Word} {T:Finset Msg}
    (ht: (T:Set Msg) ⊆ close A word) {Q:Equation} (hq:i4.ato pointShape Q)
    (hroot: ∀ f ∈ T,differentialSpecialization Q f = 0 ∧ ¬ ae8 Q f) :
    T.card ≤ 1211968956834:=by
  obtain ⟨S,C,F⟩:=Part07.donor_transfer word hq.1
  have hdiv (G:Equation) (hg:G ∈ S):G ∣ Q:=
    (dvd_prod_of_mem id hg).trans F.divides
  have hcap (G:Equation) (hg:G ∈ S) :
      (caps G).B ≤ 147 ∧ (caps G).J ≤ 46 ∧ (caps G).C ≤ 23:=by
    have h:=P5_8_3.caps_dvd (hdiv G hg) hq.1
    exact ⟨h.1.trans hq.2.1,h.2.1.trans hq.2.2.1,h.2.2.trans hq.2.2.2⟩
  have hex (G:Equation) (hg:G ∈ S): ∃ D:Equation,Terminal G D:=
    terminal_exists 23 G (F.irreducible G hg).ne_zero (hcap G hg).2.2 (hcap G hg).2.2
  choose! D hd using hex
  have hb:Part07.total S ≤ 147:=F.total_le.trans hq.2.1
  have hj:Part07.index S ≤ 46:=F.index_le.trans hq.2.2.1
  obtain ⟨hne,hB,hJ,hC⟩:=terminal_product hd hb hj
  let E:= ∏ G ∈ S,D G
  let U:=T.filter fun f => differentialSpecialization E f = 0
  let V:=T.filter fun f => ¬ differentialSpecialization E f = 0
  have hu:U ⊆ T:=filter_subset _ _
  have hv:V ⊆ T:=filter_subset _ _
  have hU:U.card ≤ 5038125897:=lower_count (word:=word) (T:=U) (fun _ hf => ht (hu hf))
    hne hB hJ hC (fun _ hf => (mem_filter.mp hf).2)
  have hV:V.card ≤ 1206930830937:=by
    refine off_product (word:=word) (T:=V) (fun _ hf => ht (hv hf)) F.irreducible hd hcap hb ?_
      (fun _ hf => (mem_filter.mp hf).2)
    intro f hf
    obtain ⟨hz,hn⟩:=hroot f (hv hf)
    obtain ⟨G,hg,hr⟩:=F.covers f hz
    refine ⟨G,hg,hr,?_⟩
    by_contra hs
    exact hn ⟨G,F.irreducible G hg,hdiv G hg,hr,hs⟩
  have sum:U.card + V.card = T.card:=card_filter_add_card_filter_not ..
  omega

/-- The exact integer part of the three charges in §3, before the
improvement from the terminal product. -/
theorem scalar_price :
    let r:=Part11.rate
    let price:ℚ:= ((5411:ℚ)/4) * r^2 + 32762317 * r + 147^3 * (2*r+1)
    (56975027576757:ℚ) ≤ price ∧ price < 56975027576758:=by
  norm_num [Part11.rate]

private theorem regular_split {P R:Equation} {f:Msg}
    (h:ae8 (P * R) f):ae8 P f ∨ ae8 R f:=by
  obtain ⟨G,hg,hd,hz,hs⟩:=h
  rcases hg.prime.dvd_or_dvd hd with hp | hr
  · exact Or.inl ⟨G,hg,hp,hz,hs⟩
  · exact Or.inr ⟨G,hg,hr,hz,hs⟩

/-- Give the common product priority at a message regular for both products.
Charge the nonregular set only once for the entire squarefree product. -/
theorem scalar_card {word:Word} {T:Finset Msg}
    (ht: (T:Set Msg) ⊆ close A word) :
    T.card ≤ 56975027576757:=by
  obtain ⟨Q,S,C,hq,hd,F,_,_,hroot⟩:=factor_supply word
  let P:= ∏ G ∈ S,G
  let L:= ∏ G ∈ C,G
  let R:= ∏ G ∈ S \ C,G
  have hsub:C ⊆ S:=fun G hg => ((F.membership G).mp hg).1
  have hprod:R * L = P:=Finset.prod_sdiff (f:=id) hsub
  have hc:=P5_8_3.caps_dvd F.divides hq
  have hp:i4.ato pointShape P:= ⟨ne_zero_of_dvd_ne_zero hq F.divides,
    hc.1.trans hd.1,hc.2.1.trans hd.2.1,hc.2.2.trans hd.2.2⟩
  let U:=T.filter (ae8 P)
  let V:=T.filter fun f => ¬ ae8 P f
  let W:=U.filter (ae8 L)
  let Ypart:=U.filter fun f => ¬ ae8 L f
  have hU: (U:Set Msg) ⊆ close A word:=fun _ hf => ht (mem_filter.mp hf).1
  have hW:=common_regular (T:=W) F (fun _ hf => hU (mem_filter.mp hf).1)
    (fun _ hf => (mem_filter.mp hf).2)
  have hR (f:Msg) (hf:f ∈ Ypart):ae8 R f:=by
    obtain ⟨hu,hl⟩:=mem_filter.mp hf
    have hr:ae8 (R * L) f:=by
      rw [hprod]
      exact (mem_filter.mp hu).2
    exact (regular_split hr).resolve_right hl
  have hY:=proper_regular (T:=Ypart) F hq hd (fun _ hf => hU (mem_filter.mp hf).1) hR
  have hV:V.card ≤ 1211968956834:=by
    refine nonregular_count (T:=V) (fun _ hf => ht (mem_filter.mp hf).1) hp ?_
    intro f hf
    obtain ⟨htf,hn⟩:=mem_filter.mp hf
    obtain ⟨G,hg,hz⟩:=hroot f (ht htf)
    exact ⟨special_of_dvd (dvd_prod_of_mem id hg) hz,hn⟩
  have hs:U.card + V.card = T.card:=card_filter_add_card_filter_not ..
  have hs' :W.card + Ypart.card = U.card:=card_filter_add_card_filter_not ..
  omega

theorem scalar_list_bound:CJ0.ScalarList 179633 56975027576757:=by
  intro word
  have hf: (CJ0.close 179633 word).Finite:=
    ReedSolomon.closePolynomialSet_finite CJ0.node word (show CJ0.k ≤ 179633 by decide)
  refine ⟨hf,?_⟩
  rw [Set.ncard_eq_toFinset_card _ hf]
  exact scalar_card (word:=word) (T:=hf.toFinset) (fun _ h => hf.mem_toFinset.mp h)


end
end Koala6980.Join01
