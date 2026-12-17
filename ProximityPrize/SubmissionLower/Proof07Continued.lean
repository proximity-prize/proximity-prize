import ProximityPrize.SubmissionLower.Proof07Geometry
import ProximityPrize.SubmissionLower.Port79_26
import ProximityPrize.SubmissionLower.Merge03Singular
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
namespace Koala6979.Proof07
noncomputable section
open Finset
open K1 (K)
open K1_13 (Geom Row Shape shape InBox extend atJet TrueWeightLE taylorLength)
open K1_13_6 (GeoJets GenericField markIdeal separant toGeneric Invariant membershipTest
  intersectionIdeal cycleLength)
open K1_13_6_3 (SimpleCut)
open Koala6978.Jet4.Subcase2bCore
open Koala6978.Jet4.Subcase2b (GenJets toGen genToGeo genToGeo_comp_toGen)
open Koala6978.Jet4.Subcase2bSing (LocalCube79 integrate_local_cube79)
open Koala6978.Jet4.Subcase2bRow4 (continued_marks_of_integration_79)
open Koala6978.Jet4.Descent (ContinuedMark77)
open Part19 (Messages6979)
open scoped Classical BigOperators

/-- At an incident prime only the class modulo the chart matters.
The numerator multiplying the chart need not vanish at the prime. -/
theorem cube_of_parameter {«Z» :Site} {F Q:Row 4} {t:GenJets} {n:ℕ}
    (ht:t ∈ «Z».comap genToGeo) (hn:3 ≤ n)
    (h:Part26.ParameterForm («Z».comap genToGeo) (toGen F) t (toGen Q) n) :
    LocalCube79 «Z» F Q:=by
  obtain ⟨d,u,b,hd,_,he⟩:=h
  refine ⟨d,b,hd,?_⟩
  rw [he,add_sub_cancel_left]
  exact («Z».comap genToGeo ^ 3).mul_mem_left _
    (Ideal.pow_le_pow_right hn (Ideal.pow_mem_pow ht n))

/-- A native intersection length of at least three supplies the cubic
without guessing a transverse coordinate. -/
theorem cube_of_length {«Z» :Site} [hp: («Z».comap genToGeo).IsPrime]
    {F Q:Row 4} (hir:Irreducible (toGen F)) (hproper: ¬ toGen F ∣ toGen Q)
    (hf:toGeneric F ∈ «Z») (hq:toGeneric Q ∈ «Z») (hs:toGeneric (separant F) ∉ «Z»)
    (hsm:Algebra.FormallySmooth GenericField
      (IsLocalRing.ResidueField (Localization.AtPrime («Z».comap genToGeo))))
    {n:ℕ} (hl:Part25.nativeLength («Z».comap genToGeo) (toGen F) (toGen Q) = (n:ℕ∞))
    (hn:3 ≤ n):LocalCube79 «Z» F Q:=by
  let B:= «Z».comap genToGeo
  have hf' :toGen F ∈ B:=by
    change genToGeo (toGen F) ∈ «Z»
    rwa [genToGeo_comp_toGen]
  have hq' :toGen Q ∈ B:=by
    change genToGeo (toGen Q) ∈ «Z»
    rwa [genToGeo_comp_toGen]
  have hs' :MvPolynomial.pderiv 3 (toGen F) ∉ B:=by
    have he:MvPolynomial.pderiv 3 (toGen F) = toGen (separant F):=MvPolynomial.pderiv_map
    change genToGeo (MvPolynomial.pderiv 3 (toGen F)) ∉ «Z»
    rwa [he,genToGeo_comp_toGen]
  have hcop (d:GenJets) (hd:d ∉ B): ¬ toGen F ∣ d * toGen Q:=
    fun h => hd (B.mem_of_dvd ((hir.prime.dvd_or_dvd h).resolve_right hproper) hf')
  obtain ⟨i,hi⟩:=Part25.exists_direction hf' hq' hs' hcop hsm
  obtain ⟨t,ht,_,hform⟩:=Part25.leading_of_length hf' hq' hs' hcop hl i hi
  exact cube_of_parameter ht hn hform

private theorem cancel_power {A:Type*} [CommRing A] [IsDomain A]
    {z x y:A} (hp:Prime z) (hx: ¬ z ∣ x) (n:ℕ) (h:z^n ∣ x*y) :
    z^n ∣ y:=by
  induction n generalizing y with
  | zero => simp
  | succ n ih =>
    have hd:= (dvd_pow_self z (Nat.succ_ne_zero n)).trans h
    obtain ⟨w,rfl⟩:= (hp.dvd_or_dvd hd).resolve_left hx
    obtain ⟨u,hu⟩:=h
    rw [pow_succ',mul_left_comm x z,mul_assoc] at hu
    obtain ⟨v,hv⟩:=ih (y:=w) ⟨u,mul_left_cancel₀ hp.ne_zero hu⟩
    exact ⟨v,by rw [hv,pow_succ',mul_assoc]⟩

/-- Specialize a cubic contact from a generic surface to a prime above
it. The denominator is allowed to vanish at the latter prime. The only
factorization needed is for this branch in this one localized chart. -/
theorem specialize_cube {B C:Surface} (hb:B.IsPrime) [hc:C.IsPrime] (hle:B ≤ C)
    {g q:GenJets} (hg:g ∈ B) (hir:Irreducible g)
    (hs: ∃ z,B.map (Part26.chartMap C g) = Ideal.span {z})
    (h: ∃ d b:GenJets,d ∉ B ∧ d*q-b*g ∈ B ^ 3) :
    ∃ d b:GenJets,d ∉ C ∧ d*q-b*g ∈ C ^ 3:=by
  let φ:=Part26.chartMap C g
  let L:=Localization.AtPrime C
  haveI: ((Ideal.span {g}).map (algebraMap GenJets L)).IsPrime:=
    IsLocalization.isPrime_of_isPrime_disjoint C.primeCompl L _
      ((Ideal.span_singleton_prime hir.ne_zero).mpr hir.prime)
      (Set.disjoint_compl_left_iff_subset.mpr
        ((Ideal.span_singleton_le_iff_mem _).mpr (hle hg)))
  haveI:IsDomain (Part26.ChartRing C g):=by
    unfold Part26.ChartRing
    infer_instance
  obtain ⟨d,b,hd,he⟩:=h
  obtain ⟨hp,hback⟩:=Part26.chart_prime C g hb hle hg
  obtain ⟨z,hz⟩:=hs
  have hn:φ d ∉ B.map φ:=by
    change d ∉ (B.map φ).comap φ
    rwa [hback]
  have hmul:φ d * φ q ∈ (B.map φ) ^ 3:=by
    have h' :=Ideal.mem_map_of_mem φ he
    rw [Ideal.map_pow,map_sub,map_mul,map_mul,show φ g = 0 from Part26.chart_zero C g,
      mul_zero,sub_zero] at h'
    exact h'
  have hq:φ q ∈ (B.map φ) ^ 3:=by
    by_cases h0:z = 0
    · have hle3: (B.map φ)^3 ≤ B.map φ:=by
        have hlu: (B.map φ)^3 ≤ (B.map φ)^1:=Ideal.pow_le_pow_right (by decide)
        rwa [pow_one] at hlu
      have hq' := (hp.mem_or_mem (hle3 hmul)).resolve_left hn
      rw [hz,h0,Ideal.span_singleton_zero] at hq' ⊢
      rw [Ideal.mem_bot.mp hq']
      exact Ideal.zero_mem _
    · rw [hz] at hp
      have hz' := (Ideal.span_singleton_prime h0).mp hp
      rw [hz,Ideal.mem_span_singleton] at hn
      rw [hz,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at hmul ⊢
      exact cancel_power hz' hn 3 hmul
  have hle' :B.map φ ≤ C.map φ:=Ideal.map_mono hle
  have hl:=Part26.chart_order C g (x:=q) (n:=3)
    (Ideal.pow_right_mono hle' 3 hq)
  obtain ⟨e,he',hem⟩:= (IsLocalization.algebraMap_mem_map_algebraMap_iff
    C.primeCompl L (C ^ 3 ⊔ Ideal.span {g}) q).mp hl
  obtain ⟨a,ha,v,hv,hav⟩:=Submodule.mem_sup.mp hem
  obtain ⟨c,rfl⟩:=Ideal.mem_span_singleton.mp hv
  refine ⟨e,c,he',?_⟩
  rw [← hav,mul_comm c g,add_sub_cancel_right]
  exact ha

structure Cut where
  F:Row 4
  Q:Row 4
  l:ℕ
  b:ℕ

namespace Cut
variable (c:Cut)

/-- Includes both the membership components and the simple curves. -/
def paid (Γ:Finset K) (s:Scalar):Finset K:=
  Γ.filter fun a => ContinuedMark77 c.F c.Q c.l (extend (s a))

def regular («Z» :Site) (S:Polynomial Geom):Prop:=
  ∃ hz: (intersectionIdeal c.F c.Q).IsMinimalPrime «Z»,
    (c.l:ℕ∞) ≤ cycleLength (intersectionIdeal c.F c.Q) «Z» hz.isPrime ∧
    toGeneric c.F ∈ «Z» ∧ Invariant c.F «Z» ∧ «Z» ≤ markIdeal S ∧ atJet (separant c.F) S ≠ 0

/-- This is the complement implication at the very same branch.
It excludes every simple cut, without assuming a unique incident mark. -/
theorem open_of_unpaid {s:Scalar} {Γ:Finset K} {a:K} (ha:a ∈ Γ)
    (hn:a ∉ c.paid Γ s) {«Z» :Site} (h:c.regular «Z» (extend (s a))) :
    OpenMark c.F «Z» (extend (s a)):=by
  obtain ⟨hz,hl,hf,hi,hm,hr⟩:=h
  refine ⟨hf,hi,hm,hr,?_,?_⟩
  · exact fun hb => hn (mem_filter.mpr ⟨ha,«Z»,hz,hl,hi,hm,hr,Or.inl hb⟩)
  · exact fun C hc hm' => hn (mem_filter.mpr ⟨ha,«Z»,hz,hl,hi,hm,hr,Or.inr ⟨C,hc,hm'⟩⟩)

/-- The geometric test on a heavy second equation is restricted to
branches attained by the integral occupancy proof. -/
def weightTest:Prop:=
  TrueWeightLE c.Q 2130706432 ∨
  (TrueWeightLE c.Q 5000000000 ∧
    ∀ («Z» :Site) (hz: (intersectionIdeal c.F c.Q).IsMinimalPrime «Z»),
      (c.l:ℕ∞) ≤ cycleLength (intersectionIdeal c.F c.Q) «Z» hz.isPrime →
      ∀ P:Site,P.IsPrime → «Z» ≤ P → toGeneric c.F ∈ P → toGeneric c.Q ∈ P →
      toGeneric (separant c.F) ∉ P → toGeneric (membershipTest c.F) ∈ P →
      Invariant c.F P → (P = «Z» ∨ SimpleCut c.F «Z» P) → LocalCube79 P c.F c.Q)

theorem heavy (hw:TrueWeightLE c.Q 5000000000)
    (hir:Irreducible (toGen c.F))
    (h: ∀ («Z» :Site) (hz: (intersectionIdeal c.F c.Q).IsMinimalPrime «Z»),
      (c.l:ℕ∞) ≤ cycleLength (intersectionIdeal c.F c.Q) «Z» hz.isPrime →
      toGeneric (separant c.F) ∉ «Z» →
      toGen c.F ∈ «Z».comap genToGeo ∧ LocalCube79 «Z» c.F c.Q)
    (principal: ∀ («Z» P:Site) (hp:P.IsPrime),SimpleCut c.F «Z» P →
      toGeneric (separant c.F) ∉ P →
      letI:=hp
      letI: (P.comap genToGeo).IsPrime:=Ideal.comap_isPrime genToGeo P
      ∃ z,(«Z».comap genToGeo).map (Part26.chartMap (P.comap genToGeo) (toGen c.F)) =
        Ideal.span {z}) :
    c.weightTest:=by
  refine Or.inr ⟨hw,?_⟩
  intro «Z» hz hlen P hp hzp _ _ hs _ _ hcase
  obtain ⟨hf,hcube⟩:=h «Z» hz hlen (fun h' => hs (hzp h'))
  rcases hcase with rfl | hc
  · exact hcube
  letI:P.IsPrime:=hp
  letI: «Z».IsPrime:=hz.isPrime
  letI: (P.comap genToGeo).IsPrime:=Ideal.comap_isPrime genToGeo P
  exact specialize_cube (Ideal.comap_isPrime genToGeo «Z») (Ideal.comap_mono hzp) hf hir
    (principal «Z» P hp hc hs) hcube

structure Valid:Prop where
  ir:Irreducible c.F
  top:0 < (shape c.F).t
  deg: (shape c.F).b ≤ c.b
  proper: ¬ c.F ∣ c.Q
  bank: (shape c.Q).b ≤ 32160
  pos:1 ≤ c.l
  light:TrueWeightLE c.F 2130706432
  test:c.weightTest

theorem charge {w:Word} {s:Scalar} {Γ:Finset K} (hm:Messages6979 w Γ s)
    (h:c.Valid) (hb:c.b ≤ 386) :
    (c.paid Γ s).card ≤ 6628890723840 * c.b:=by
  have hp:c.b * 32160 < K1.p:= (Nat.mul_le_mul_right _ hb).trans_lt (by decide)
  have hu:=continued_marks_of_integration_79 hm c.F c.Q h.ir h.top h.deg h.proper h.bank
    hp h.pos (by
      intro «Z» hz hn P hP hZP hF hQ hs hm' hi hcut
      refine integrate_local_cube79 (F:=c.F) (q_a:=c.F) (q_b:=c.Q) (H:=c.F)
        hP h.light ?_ h.light hF hQ hF hs hF hs hm' hi
      rcases h.test with hq | ⟨hq,hc⟩
      · exact Or.inl hq
      exact Or.inr ⟨hq,hc «Z» hz hn P hP hZP hF hQ hs hm' hi hcut⟩)
    (c.paid Γ s) (filter_subset _ _) (fun _ ha => (mem_filter.mp ha).2)
  refine Nat.le_of_mul_le_mul_left ?_ h.pos
  refine hu.trans ?_
  have h₁:1 + 2*taylorLength*(c.b-1) ≤ c.l*(1 + 2*taylorLength*385):=by
    have:=h.pos
    unfold taylorLength
    omega
  refine (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right (c.b*32160) h₁))
    (le_refl (2*c.l*(133671*(c.b*32160))))).trans ?_
  unfold taylorLength
  apply le_of_eq
  ring

end Cut

variable {ι:Type*} {w:Word} {s:Scalar} {Γ:Finset K}

def continuations (Γ:Finset K) (s:Scalar) (A:Finset ι) (c:ι → Cut):Finset K:=
  A.biUnion fun i => (c i).paid Γ s

theorem continued_payment (hm:Messages6979 w Γ s) (A:Finset ι) (c:ι → Cut)
    (h: ∀ i ∈ A,(c i).Valid) (budget: (∑ i ∈ A,(c i).b) ≤ 386) :
    continuations Γ s A c ⊆ Γ ∧ (continuations Γ s A c).card ≤ 2558751819402240:=by
  constructor
  · intro a ha
    obtain ⟨i,_,h'⟩:=mem_biUnion.mp ha
    exact (mem_filter.mp h').1
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ i ∈ A,6628890723840 * (c i).b:=
      sum_le_sum fun i hi => (c i).charge hm (h i hi)
        ((single_le_sum (f:=fun j => (c j).b) (fun _ _ => Nat.zero_le _) hi).trans budget)
    _ = 6628890723840 * ∑ i ∈ A,(c i).b:= (mul_sum _ _ _).symm
    _ ≤ 2558751819402240:=Nat.mul_le_mul_left _ budget

/-- In the assignment input it suffices to find an invariant regular
branch. There is no extra exclusion test for the labels left over. -/
theorem assign_after_continuations (hm:Messages6979 w Γ s) (A:Finset ι) (c:ι → Cut)
    (U:Finset K) (hu:U ⊆ Γ) (T:Finset Surface) (lift:Surface → Site)
    (hz: ∀ P ∈ T,(lift P).IsPrime ∧ (lift P).height = 2 ∧ (lift P).comap genToGeo = P)
    (hcov: ∀ a ∈ U,∃ i ∈ A,∃ P ∈ T,InBox (shape (c i).F) ⟨600,400,100⟩ ∧
      (c i).regular (lift P) (extend (s a))) :
    ∃ D:Retained hm,D.T ⊆ T ∧ D.over = lift ∧ D.paid ⊆ U \ continuations Γ s A c ∧
      ((U \ continuations Γ s A c) \ D.paid).card ≤ T.card:=by
  apply assign hm _ (fun _ h => hu (mem_sdiff.mp h).1) T lift hz
  intro a ha
  obtain ⟨ha',hn⟩:=mem_sdiff.mp ha
  obtain ⟨i,hi,P,hp,hbox,hr⟩:=hcov a ha'
  exact ⟨P,hp,(c i).F,hbox,(c i).open_of_unpaid (hu ha')
    (fun h => hn (mem_biUnion.mpr ⟨i,hi,h⟩)) hr⟩

end
end Koala6979.Proof07
