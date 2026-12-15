import ProximityPrize.SubmissionLower.ScalarTaylor6980

/-!
# Regular parts of the scalar list

Split the squarefree native equation into the product of its common
top factors and the complementary product. Pass to geometric factors
only after that split. This keeps the index charge on the common side
and permits a different paid cut for every other native factor.

Adapted from our ScalarRegular6979 with the common rows from
r2wholek01 §3, checked by the corrected box count in r2wholek02 §3.
The geometric factorization and separant tools come from the public
SubmissionLower foundation of SinatrasC and earlier contributors at
26c6d07. The proper cover uses the doubled embedding in Part11.
-/

namespace Koala6980.Join01
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

open i4 (K nU BL ae8 close)
open Part07 (A FactorCover)
open Part11 (Msg Word RegularPiece Covered)
open P5_8 (Equation caps)
open apQ (initial ahT T4)
open PolynomialDifferential MvPolynomial Finset
open scoped Classical BigOperators

/-- Each possible denominator of a regular chart has a source involving
the second jet. In particular a factor in the first two variables never
needs a companion. -/
private theorem top_of_regular {G:Equation} {g:BL 2}
    (h: ¬ g ∣ T4 G):0 < (caps G).C:=by
  by_contra! hz
  have he:T4 G = initial (separant G (Fin.last 2)):=by
    rw [T4,initialJetSeparant,initial,apQ.dR,apQ.dR,map_separant] <;> rfl
  have ht:G.degreeOf (some (Fin.last 2)) = 0:=by
    change (caps G).C = 0
    omega
  have hs:separant G (Fin.last 2) = 0:=
    pderiv_eq_zero_of_degreeOf_eq_zero ht
  apply h
  rw [he,hs,apQ.b6h,map_zero,map_zero]
  exact dvd_zero _

/-- An actual companion polynomial for each active native factor. -/
def Cuts (word:Word) (Q:Equation):Prop:=
  ∀ G:Equation,Irreducible G → G ∣ Q → 0 < (caps G).C →
    ∃ R:BL 2,IsRelPrime (initial G) R ∧
      R ∈ restrictSupport nU (Part11.box 6251 1960) ∧
      ∀ f ∈ close A word,aeval (ahT f) R = 0

private theorem divides_factor {G:Equation} (hg:Irreducible G) (S:Finset Equation)
    (hd:G ∣ ∏ H ∈ S,H): ∃ H ∈ S,G ∣ H:=by
  induction S using Finset.induction_on with
  | empty =>
    rw [prod_empty] at hd
    exact (hg.not_isUnit (isUnit_of_dvd_one hd)).elim
  | insert H S hH ih =>
    rw [prod_insert hH] at hd
    rcases hg.prime.dvd_or_dvd hd with h | h
    · exact ⟨H,mem_insert_self _ _,h⟩
    · obtain ⟨P,hp,hgp⟩:=ih h
      exact ⟨P,mem_insert_of_mem hp,hgp⟩

theorem cuts_complement {word:Word} {Q:Equation} {S C:Finset Equation}
    (F:FactorCover word Q S C) :
    Cuts word (∏ H ∈ S \ C,H):=by
  intro G hg hd ht
  obtain ⟨H,hH,hGH⟩:=divides_factor hg _ hd
  obtain ⟨hS,hC⟩:=mem_sdiff.mp hH
  have htH:=ht.trans_le (P5_8_3.caps_dvd hGH (F.irreducible H hS).ne_zero).2.2
  obtain ⟨R,_,hr,hrel,hzero⟩:=F.cuts H hS htH hC
  have hpair:IsRelPrime G R:=hrel.of_dvd_left hGH
  refine ⟨initial R,q0KdFsb.proof _ _ hpair,?_,?_⟩
  · have hb:=P5_8_3.mem_nativeBand.mp hr
    rw [← P5_8_3.initial_caps] at hb
    exact in_box hb.1 (hb.2.1.trans (by decide:1959 ≤ 1960))
  · intro f hf
    rw [MvPolynomial.aeval_eq_eval,apQ.bHS,hzero f hf,map_zero]

/-- The geometric cover carries the sum of degrees of its geometric
equations. Prefixes are constructed using the native source at each
chart, so no separability after base change is needed. -/
theorem regular_cover {word:Word} {Q:Equation} {T:Finset Msg}
    {B J:ℕ} {proper:Bool} (hq:Q ≠ 0)
    (hb: (caps Q).B ≤ B) (hj: (caps Q).J ≤ J) (hj2:2 ≤ J)
    (ht: (T:Set Msg) ⊆ close A word) (hreg: ∀ f ∈ T,ae8 Q f)
    (hcuts:proper = true → Cuts word Q) :
    Covered T B J (RegularPiece nU word (2*B-2) (2*J-3) proper):=by
  obtain ⟨F⟩:=cxa.proof Q hq
  let U (i:Fin F.count):=T.filter fun f =>
    differentialSpecialization (F.source i) f = 0 ∧
    MvPolynomial.eval (ahT f) (F.equation i) = 0 ∧
    MvPolynomial.eval (ahT f) (T4 (F.source i)) ≠ 0
  have shape:i4.ato (⟨1,B,J,(caps Q).C,i4.aH1 B J (caps Q).C⟩:i4.Source) Q:=
    ⟨hq,hb,hj,le_rfl⟩
  obtain ⟨hsum,hidx,_⟩:=apQ.d52 shape F
  refine ⟨F.count,U,fun i => (F.equation i).totalDegree,
    fun i => (F.equation i).weightedTotalDegree Fin.val,?_,?_,hsum,hidx⟩
  · intro f hf
    obtain ⟨i,h⟩:=F.Eh f (hreg f hf)
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hf,h⟩⟩
  · intro i
    have hsub:U i ⊆ T:=filter_subset _ _
    have hs: (U i:Set Msg) ⊆ close A word:=fun _ hf => ht (hsub hf)
    have hc:=P5_8_3.caps_dvd (F.source_dvd i) hq
    have hroot (f:Msg) (hf:f ∈ U i):differentialSpecialization (F.source i) f = 0:=
      (mem_filter.mp hf).2.1
    have hsep (f:Msg) (hf:f ∈ U i) :
        MvPolynomial.eval (ahT f) (T4 (F.source i)) ≠ 0:= (mem_filter.mp hf).2.2.2
    refine ⟨hsub,ahT,F.equation i,jets_injective.injOn,(F.irreducible i).prime,?_,
      in_box le_rfl le_rfl,regular_tests hs (hc.1.trans hb) (hc.2.1.trans hj) hj2 hroot hsep,
      ?_⟩
    · intro f hf
      rw [MvPolynomial.aeval_eq_eval]
      exact (mem_filter.mp hf).2.2.1
    · intro hp
      obtain ⟨R,hrel,hbox,hvan⟩:=hcuts hp (F.source i) (F.source_irreducible i)
        (F.source_dvd i) (top_of_regular (F.regular i))
      refine ⟨R,?_,hbox,fun f hf => hvan f (hs hf)⟩
      intro he
      exact (F.irreducible i).isRelPrime_iff_not_dvd.mp
        (hrel.of_dvd_left (F.component i)) (Ideal.mem_span_singleton.mp he)

private theorem choose_row {S:Finset Equation}
    (h:S.Nonempty → 2 ≤ Part07.index S ∧ Part07.index S ≤ 6 ∧
      Part07.total S ≤ Part07.maxTotal (Part07.index S)) :
    ∃ B J:ℕ,Part07.total S ≤ B ∧ Part07.index S ≤ J ∧
      2 ≤ J ∧ Part11.Row B J (2*B-2) (2*J-3):=by
  by_cases hn:S.Nonempty
  · obtain ⟨hl,hu,hb⟩:=h hn
    refine ⟨_,_,hb,le_rfl,hl,?_⟩
    generalize Part07.index S = j at hl hu ⊢
    interval_cases j <;> norm_num [Part07.maxTotal,Part11.Row]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
    refine ⟨24,2,?_,?_,le_rfl,Or.inl ⟨rfl,rfl,rfl,rfl⟩⟩
    · simp [Part07.total]
    · simp [Part07.index]

theorem product_caps {S:Finset Equation} (hirr: ∀ G ∈ S,Irreducible G) :
    (∏ G ∈ S,G) ≠ 0 ∧ (caps (∏ G ∈ S,G)).B = Part07.total S ∧
      (caps (∏ G ∈ S,G)).J = Part07.index S:=by
  have hn (G:Equation) (hg:G ∈ S):G ≠ 0:= (hirr G hg).ne_zero
  exact ⟨prod_ne_zero_iff.mpr hn,weightedTotalDegree_prod jetDegreeWeight S id hn,
    weightedTotalDegree_prod i4.indexWeight S id hn⟩

theorem common_regular {word:Word} {Q:Equation} {S C:Finset Equation}
    (F:FactorCover word Q S C) {T:Finset Msg} (ht: (T:Set Msg) ⊆ close A word)
    (hr: ∀ f ∈ T,ae8 (∏ G ∈ C,G) f) :
    T.card ≤ 49493138338935:=by
  obtain ⟨B,J,hb,hj,hj2,hrow⟩:=choose_row F.budget
  obtain ⟨hn,he,hi⟩:=product_caps (S:=C)
    (fun G hg => F.irreducible G ((F.membership G).mp hg).1)
  have cover:=regular_cover (proper:=false) hn (he.trans_le hb) (hi.trans_le hj)
    hj2 ht hr (by simp)
  have h:=Part11.common_cover_count ht hrow cover
  have hlt: (T.card:ℚ) < 49493138338936:=h.trans_lt (by norm_num [Part11.rate])
  exact Nat.le_of_lt_succ (by exact_mod_cast hlt)

theorem proper_regular {word:Word} {Q:Equation} {S C:Finset Equation}
    (F:FactorCover word Q S C) (hq:Q ≠ 0)
    (hd:P5_8_3.dM (caps Q) Part07.pointCaps)
    {T:Finset Msg} (ht: (T:Set Msg) ⊆ close A word)
    (hr: ∀ f ∈ T,ae8 (∏ G ∈ S \ C,G) f) :
    T.card ≤ 6266691757357:=by
  let P:= ∏ G ∈ S \ C,G
  have hp:P ∣ Q:=
    (Finset.prod_dvd_prod_of_subset _ _ id (show S \ C ⊆ S from sdiff_subset)).trans F.divides
  have hc:=P5_8_3.caps_dvd hp hq
  have cover:Covered T 147 46 (RegularPiece nU word 292 89 true):=
    regular_cover (B:=147) (J:=46) (proper:=true)
      (ne_zero_of_dvd_ne_zero hq hp) (hc.1.trans hd.1) (hc.2.1.trans hd.2.1)
      (by decide) ht hr (fun _ => cuts_complement F)
  have h:=Part11.proper_cover_count ht cover
  have hlt: (T.card:ℚ) < 6266691757358:=h.trans_lt (by norm_num [Part11.rate])
  exact Nat.le_of_lt_succ (by exact_mod_cast hlt)


end
end Koala6980.Join01
