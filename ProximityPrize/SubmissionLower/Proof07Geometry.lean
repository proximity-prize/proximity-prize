import ProximityPrize.SubmissionLower.Port79_19
import ProximityPrize.SubmissionLower.Port79_25
import ProximityPrize.SubmissionLower.Port79_27
import ProximityPrize.SubmissionLower.Port79_41
import ProximityPrize.SubmissionLower.Port79_42
import ProximityPrize.SubmissionLower.Merge03Geometry
/-!
Allocation 01, §§8–9. The indices in the sums are native primes.
Geometric primes are chosen over them, one per index. An individual
label may use a different chart from every other label in its bin.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

namespace Koala6979.Proof07
noncomputable section

open Finset
open K1 (K I)
open K1_13 (Geom Row Shape shape InBox extend embed atJet taylorLength)
open K1_13_6 (GeoJets GenericField markIdeal separant toGeneric Invariant membershipTest)
open K1_13_6_3 (SimpleCut)
open MvPolynomial (pderiv)
open Koala6978.Jet4.Subcase2b
open Koala6978.Jet4.Subcase2bCore
open Part19 (Messages6979)
open scoped Classical BigOperators

abbrev Surface:=Ideal GenJets
abbrev Site:=Ideal GeoJets
abbrev Scalar:=K → Polynomial K
abbrev Word:=I → K

local instance:Infinite GenericField:=
  Infinite.of_injective (algebraMap (Polynomial Geom) GenericField)
    (IsFractionRing.injective (Polynomial Geom) GenericField)

/-- Precisely the open part left after paying membership components and
simple curves on this chart. -/
def OpenMark (F:Row 4) («Z» :Site) (S:Polynomial Geom):Prop:=
  toGeneric F ∈ «Z» ∧ Invariant F «Z» ∧ «Z» ≤ markIdeal S ∧ atJet (separant F) S ≠ 0 ∧
    toGeneric (membershipTest F) ∉ «Z» ∧
    ∀ C:Site,SimpleCut F «Z» C → ¬ C ≤ markIdeal S

def Incident («Z» :Site) (S:Polynomial Geom):Prop:=
  ∃ F:Row 4,InBox (shape F) ⟨600,400,100⟩ ∧ OpenMark F «Z» S

private theorem sep_regular {F:Row 4} {S:Polynomial Geom}
    (hr:atJet (separant F) S ≠ 0) {«Z» :Site} (hz: «Z» ≤ markIdeal S) :
    toGeneric (separant F) ∉ «Z» :=
  fun h => hr (K1_13_6_1.mem_markIdeal.mp (hz h))

theorem OpenMark.transfer {F g:Row 4} {«Z» :Site} {S:Polynomial Geom}
    (h:OpenMark F «Z» S) (hz: «Z».IsPrime) (hg:toGeneric g ∈ «Z»)
    (hreg:atJet (separant g) S ≠ 0):OpenMark g «Z» S:=by
  obtain ⟨hf,hinv,hmark,hr,hn,hc⟩:=h
  obtain ⟨hginv,he⟩:=invariant_and_jet_transfer_2b hz hf (sep_regular hr hmark)
    hinv hg (sep_regular hreg hmark)
  refine ⟨hg,hginv,hmark,hreg,fun h' => hn ((he taylorLength).mp h'),?_⟩
  intro C hcut hm
  have hzc: «Z» ≤ C:=le_sup_left.trans hcut.minimal.le
  have heq:=simpleCut_iff_of_invariant_2b hz hcut.minimal.isPrime hzc hf
    (sep_regular hr hm) hinv hg (sep_regular hreg hm)
  exact hc C (heq.mp hcut) hm

private theorem sep_native (F:Row 4) :
    pderiv 3 (toGen F) = toGen (separant F):=by
  unfold toGen separant
  exact MvPolynomial.pderiv_map

private theorem sep_image {F:Row 4} {g:GenJets} {u:GenericField}
    (eq:toGen F = MvPolynomial.C u * g) :
    toGeneric (separant F) = genToGeo (MvPolynomial.C u) * genToGeo (pderiv 3 g):=by
  rw [← genToGeo_comp_toGen,← sep_native,eq,MvPolynomial.pderiv_mul,
    MvPolynomial.pderiv_C,zero_mul,zero_add,map_mul]

/-- Avoid all the assigned mark ideals at once, clear the denominator of
the selected irreducible factor, and transport the geometric exclusions. -/
theorem common_surface {w:Word} {Γ B:Finset K} {s:Scalar}
    (hm:Messages6979 w Γ s) {«Z» :Site} (hz: «Z».IsPrime) (hht: «Z».height = 2)
    (hb:B ⊆ Γ) (hne:B.Nonempty)
    (hi: ∀ a ∈ B,Incident «Z» (extend (s a))) :
    Nonempty (GoodSurface79 hm «Z» B):=by
  let P:= «Z».comap genToGeo
  let M (a:K):= (markIdeal (extend (s a))).comap genToGeo
  let V:=P.restrictScalars GenericField ⊓ Box4Submodule GenericField 600 400 100
  letI: «Z».IsPrime:=hz
  have hp:P.IsPrime:=Ideal.comap_isPrime genToGeo «Z»
  have hon (a:K) (ha:a ∈ B): «Z» ≤ markIdeal (extend (s a)):=by
    obtain ⟨_,_,_,_,h,_⟩:=hi a ha
    exact h
  have hreg (a:K) (ha:a ∈ B): ∃ f ∈ V,pderiv 3 f ∉ M a:=by
    obtain ⟨F,hbox,hfz,_,_,hr,_⟩:=hi a ha
    refine ⟨toGen F,⟨?_,mem_box4Submodule_iff.mpr ?_⟩,?_⟩
    · change genToGeo (toGen F) ∈ «Z»
      rwa [genToGeo_comp_toGen]
    · rw [shape4_toGen]
      exact hbox
    · change genToGeo (pderiv 3 (toGen F)) ∉ markIdeal (extend (s a))
      rw [sep_native,genToGeo_comp_toGen]
      exact sep_regular hr le_rfl
  obtain ⟨g,q,hg,hgp,hv,hsep,hq,hgood⟩:=
    Part27.common_chart B hne M hp (fun a ha => Ideal.comap_mono (hon a ha))
      V (fun _ h => h.1) (pderiv 3) hreg
  have hqn:q ≠ 0:=fun he => hq (he.symm ▸ P.zero_mem)
  have hmul:=shape4_mul_eq hg.ne_zero hqn
  have hbox:=mem_box4Submodule_iff.mp hv.2
  have hb' :InBox (shape4 g) ⟨600,400,100⟩:=by
    change (shape4 g).b ≤ 600 ∧ (shape4 g).j ≤ 400 ∧ (shape4 g).t ≤ 100
    omega
  have htop:1 ≤ (shape4 g).t:=by
    by_contra he
    have hd:g.degreeOf 3 = 0:=by change (shape4 g).t = 0; omega
    exact hsep (by rw [MvPolynomial.pderiv_eq_zero_of_degreeOf_eq_zero hd]; exact P.zero_mem)
  obtain ⟨F,u,hirr,hu,he,_,hshape⟩:=clearDenom_irred_genToRow4 hg
  have hf:toGeneric F ∈ «Z» :=by
    rw [← genToGeo_comp_toGen,he,map_mul]
    exact «Z».mul_mem_left _ hgp
  have hreg' (a:K) (ha:a ∈ B):atJet (separant F) (extend (s a)) ≠ 0:=by
    intro hzero
    have hbad:=K1_13_6_1.mem_markIdeal.mpr hzero
    rw [sep_image he] at hbad
    have hp' : (markIdeal (extend (s a))).IsPrime:=RingHom.ker_isPrime (K1_13_6.evalGeneric (extend (s a)))
    have hunit:= ((isUnit_iff_ne_zero.mpr hu).map (MvPolynomial.C:GenericField →+* GenJets)).map genToGeo
    exact (hgood a ha).1 ((hp'.mem_or_mem hbad).resolve_left
      (fun hx => hp'.ne_top ((markIdeal (extend (s a))).eq_top_of_isUnit_mem hx hunit)))
  have hop (a:K) (ha:a ∈ B):OpenMark F «Z» (extend (s a)):=by
    obtain ⟨f,_,ho⟩:=hi a ha
    exact ho.transfer hz hf (hreg' a ha)
  obtain ⟨a,ha⟩:=hne
  refine ⟨⟨hz,hht,hb,hon,F,hirr,by rw [hshape]; exact htop,by rw [hshape]; exact hb',hf,
    sep_regular (hreg' a ha) (hon a ha),(hop a ha).2.1,(hop a ha).2.2.2.2.1,hreg',?_⟩⟩
  exact fun x hx => (hop x hx).2.2.2.2.2

/-- The same bins are used for all weights and all cuts. -/
structure Retained {w:Word} {Γ:Finset K} {s:Scalar} (hm:Messages6979 w Γ s) where
  T:Finset Surface
  bin:Surface → Finset K
  over:Surface → Site
  back: ∀ P ∈ T,(over P).comap genToGeo = P
  good: ∀ P ∈ T,GoodSurface79 hm (over P) (bin P)
  many: ∀ P ∈ T,2 ≤ (bin P).card
  disj: ∀ P Q,P ≠ Q → Disjoint (bin P) (bin Q)

variable {w:Word} {Γ:Finset K} {s:Scalar} {hm:Messages6979 w Γ s}

namespace Retained
variable (D:Retained hm)

def paid:Finset K:=D.T.biUnion D.bin

theorem paid_sub:D.paid ⊆ Γ:=by
  intro a ha
  obtain ⟨P,hP,ha'⟩:=mem_biUnion.mp ha
  exact (D.good P hP).hΓ_sub ha'

theorem paid_card:D.paid.card = ∑ P ∈ D.T,(D.bin P).card:=by
  unfold paid
  exact card_biUnion (fun P _ Q _ h => D.disj P Q h)

theorem prime (P:Surface) (hP:P ∈ D.T):P.IsPrime:=by
  haveI: (D.over P).IsPrime:= (D.good P hP).hZ_prime
  rw [← D.back P hP]
  exact Ideal.comap_isPrime genToGeo (D.over P)

theorem height (P:Surface) (hP:P ∈ D.T):P.height = 2:=by
  have h:=height_comap_genToGeo_eq (D.good P hP).hZ_prime
  rw [D.back P hP,(D.good P hP).hZ_ht] at h
  exact h

theorem over_inj:Set.InjOn D.over (D.T:Set Surface):=by
  intro P hP Q hQ he
  exact (D.back P hP).symm.trans ((congrArg (fun «Z» :Site => «Z».comap genToGeo) he).trans (D.back Q hQ))

theorem free (P:Surface) (hP:P ∈ D.T):Part27.FreePair P Part27.primeSize:=by
  let G:=D.good P hP
  letI: (D.over P).IsPrime:=G.hZ_prime
  obtain ⟨x,hx,y,hy,hne⟩:=one_lt_card.mp (show 1 < (D.bin P).card from D.many P hP)
  intro f hf hlow
  by_contra hne'
  have hmem:f ∈ (D.over P).comap genToGeo:=by rwa [D.back P hP]
  refine row2_impossible_on_invariant_79 hm G.hZ_ht G.hF_mem G.hF_sep G.hF_inv
    ⟨x,G.hΓ_sub hx,y,G.hΓ_sub hy,hne,G.hΓ_on x hx,G.hΓ_on y hy⟩ hne' hmem ?_ ?_ ?_
  · rw [MvPolynomial.degreeOf_eq_sup]
    exact Nat.eq_zero_of_le_zero (Finset.sup_le fun m h => (hlow m h).1.le)
  · rw [MvPolynomial.degreeOf_eq_sup]
    exact Nat.eq_zero_of_le_zero (Finset.sup_le fun m h => (hlow m h).2.1.le)
  · rw [MvPolynomial.degreeOf_eq_sup]
    have hle:f.support.sup (fun m => m 1) ≤ Part27.primeSize - 1:=
      Finset.sup_le fun m h => by have:= (hlow m h).2.2; omega
    exact hle.trans_lt (by decide)

/-- Local orders are measured before extension to the geometric field. -/
def data:Part41.Surfaces GenericField Surface where
  T:=D.T
  P:=id
  prime:=D.prime
  w P:= (D.bin P).card
  v:=orderAtPrimeGen0
  outside P hP f hf:=by
    letI:P.IsPrime:=D.prime P hP
    rw [orderAtPrimeGen0_of_isPrime]
    exact orderAtPrimeGen_zero_of_not_mem P hf
  order P hP r f hf hr:=by
    letI:P.IsPrime:=D.prime P hP
    rw [orderAtPrimeGen0_of_isPrime]
    exact orderAtPrimeGen_ge_of_mem_symPow P r f hf hr

theorem additive:Part41.AdditiveOrders D.data:=by
  intro P hP f g hf hg
  letI:P.IsPrime:=D.prime P hP
  change orderAtPrimeGen0 P (f*g) = orderAtPrimeGen0 P f + orderAtPrimeGen0 P g
  simp only [orderAtPrimeGen0_of_isPrime]
  exact orderAtPrimeGen_mul P (D.height P hP) hf hg

private theorem image_good {S:Finset Surface} (hS:S ⊆ D.T)
    («Z» :Site) (hZ: «Z» ∈ S.image D.over) :
    Nonempty (GoodSurface79 hm «Z» (D.bin («Z».comap genToGeo))):=by
  obtain ⟨P,hP,rfl⟩:=mem_image.mp hZ
  rw [D.back P (hS hP)]
  exact ⟨D.good P (hS hP)⟩

/-- Formula (9.1) for the actual native weights. No earlier-profile
message hypothesis enters the two occupancy calls. -/
theorem mixed89 (S:Finset Surface) (hS:S⊆D.T) (c:Shape) (hc:Part41.CommonChart D.data S c)
    (f q:GenJets) (hf:f≠0) (hq:q≠0) (hrel:IsRelPrime f q)
    (a:Shape) (hbo:InBox (shape4 q) a) (hab:a.j≤a.b) (hat:3*a.t≤a.j) :
    1920 * (∑ i∈S,D.data.v i f * D.data.v i q * D.data.w i) ≤ B_A c (shape4 f) a:=by
  obtain ⟨hb,ht,hj,g,hg,hgt,hgp,hbox,hh⟩:=hc
  have hmem («Z» :Site) (hZ: «Z» ∈ S.image D.over):g ∈ «Z».comap genToGeo:=by
    obtain ⟨P,hP,rfl⟩:=mem_image.mp hZ
    rw [D.back P (hS hP)]
    exact hh P hP
  have h:=bent_mixed_weighted_89 hm (S.image D.over) (fun «Z» => D.bin («Z».comap genToGeo))
    (fun «Z» hZ => Classical.choice (D.image_good hS «Z» hZ))
    c g hg hgt hgp hmem hbox hb ht hj f q hf hq hrel a hbo hab hat
  rw [sum_image (D.over_inj.mono hS)] at h
  refine le_trans ?_ h
  apply Nat.mul_le_mul_left
  exact Finset.sum_le_sum fun P hP => by rw [D.back P (hS hP)]; exact le_rfl

theorem mixed:Part41.MixedPairs D.data:= D.mixed89

theorem price_on_charts89 {κ:Type*}
    (A:Finset κ) (part:κ → Finset Surface) (c:κ → Shape)
    (hcover:D.T = A.biUnion part) (hdis: (A:Set κ).PairwiseDisjoint part)
    (hc: ∀ z ∈ A,Part41.CommonChart D.data (part z) (c z))
    {f q:GenJets} (hf:f ≠ 0) (hq:q ≠ 0) (hrel:IsRelPrime f q)
    {u:ℕ} (hqbox:InBox (shape4 q) Part41.bank) (hr:Part41.OnAll D.data u q) :
    1920 * u * Part41.mass D.data D.T f ≤ ∑ z ∈ A,B_A (c z) (shape4 f) Part41.bank:=by
  unfold Part41.mass
  rw [hcover,Finset.sum_biUnion hdis,Finset.mul_sum]
  refine Finset.sum_le_sum fun z hz => ?_
  have hsub:part z ⊆ D.T:=by
    rw [hcover]
    exact fun _ hi => Finset.mem_biUnion.mpr ⟨z,hz,hi⟩
  refine le_trans ?_ (D.mixed89 _ hsub _ (hc z hz) f q hf hq hrel Part41.bank hqbox (by decide) (by decide))
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [← mul_assoc,mul_comm u]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (D.data.order i (hsub hi) u q hq (hr i (hsub hi))))

theorem indices {P:Surface} (hP:P ∈ D.T) {f:GenJets} (hf:f ≠ 0) (hmem:f ∈ P) :
    2 ≤ (shape4 f).j ∧ 1 ≤ (shape4 f).b:=by
  let G:=D.good P hP
  letI: (D.over P).IsPrime:=G.hZ_prime
  obtain ⟨x,hx,y,hy,hne⟩:=one_lt_card.mp (show 1 < (D.bin P).card from D.many P hP)
  exact hnoncyl_of_invariant_79 hm G.hZ_ht G.hF_mem G.hF_sep G.hF_inv
    ⟨x,G.hΓ_sub hx,y,G.hΓ_sub hy,hne,G.hΓ_on x hx,G.hΓ_on y hy⟩ f
    (by rwa [D.back P hP]) hf

/-- A single primitive lift simultaneously covers all incidences on a
lower equation, even if its order is paid in several different sums. -/
theorem lower_lift {f:GenJets} (hf:Irreducible f) (ht: (shape4 f).t = 0)
    (hp: (shape4 f).b < K1.p) (hi: ∃ P ∈ D.T,f ∈ P) :
    ∃ g:GenJets,Irreducible g ∧ (shape4 g).t = 1 ∧
      InBox (shape4 g) (Part41.lowerBox (shape4 f)) ∧
      ∀ P ∈ D.T,f ∈ P → g ∈ P ∧ pderiv 3 g ∉ P:=by
  let S:=D.T.filter fun P => f ∈ P
  have hs:S ⊆ D.T:=filter_subset _ _
  have hm' («Z» :Site) (hZ: «Z» ∈ S.image D.over):f ∈ «Z».comap genToGeo:=by
    obtain ⟨P,hP,rfl⟩:=mem_image.mp hZ
    rw [D.back P (hs hP)]
    exact (mem_filter.mp hP).2
  have many' («Z» :Site) (hZ: «Z» ∈ S.image D.over):2 ≤ (D.bin («Z».comap genToGeo)).card:=by
    obtain ⟨P,hP,rfl⟩:=mem_image.mp hZ
    rw [D.back P (hs hP)]
    exact D.many P (hs hP)
  obtain ⟨P,hP,hfP⟩:=hi
  have hne: (S.image D.over).Nonempty:=
    ⟨D.over P,mem_image.mpr ⟨P,mem_filter.mpr ⟨hP,hfP⟩,rfl⟩⟩
  obtain ⟨g,hg,hbox,hinc,_⟩:=row3_lift_79 hm (S.image D.over) (fun «Z» => D.bin («Z».comap genToGeo))
    (fun «Z» hZ => Classical.choice (D.image_good hs «Z» hZ)) many' f hf ht hm' hp hne.ne_empty
  refine ⟨g,hg,hbox.2.2,⟨hbox.1,hbox.2.1,hbox.2.2.le⟩,?_⟩
  intro Q hQ hfQ
  have h:=hinc (D.over Q) (mem_image.mpr ⟨Q,mem_filter.mpr ⟨hQ,hfQ⟩,rfl⟩)
  rwa [D.back Q hQ] at h

end Retained

/-- Keep an actual subset of labels after removing singleton bins.
The image of every bin is contained in the original set of survivors. -/
theorem assign (hm' :Messages6979 w Γ s) (U:Finset K) (hu:U ⊆ Γ)
    (candidates:Finset Surface) (lift:Surface → Site)
    (hz: ∀ P ∈ candidates,(lift P).IsPrime ∧ (lift P).height = 2 ∧
      (lift P).comap genToGeo = P)
    (hcov: ∀ a ∈ U,∃ P ∈ candidates,Incident (lift P) (extend (s a))) :
    ∃ D:Retained hm',D.T ⊆ candidates ∧ D.over = lift ∧ D.paid ⊆ U ∧
      (U \ D.paid).card ≤ candidates.card:=by
  obtain ⟨T,A,hsub,hcount,hbin,hd⟩:=Part27.retained_assignment U candidates
    (fun a P => Incident (lift P) (extend (s a))) hcov
  have good (P:Surface) (hP:P ∈ T):Nonempty (GoodSurface79 hm' (lift P) (A P)):=
    common_surface hm' (hz P (hsub hP)).1 (hz P (hsub hP)).2.1
      (fun _ h => hu ((hbin P hP).2 _ h).1)
      (card_pos.mp (lt_of_lt_of_le (by decide:0 < 2) (hbin P hP).1))
      (fun a ha => ((hbin P hP).2 a ha).2)
  let D:Retained hm' :=
    ⟨T,A,lift,fun P hP => (hz P (hsub hP)).2.2,fun P hP => Classical.choice (good P hP),
      fun P hP => (hbin P hP).1,hd⟩
  have hpaid:D.paid ⊆ U:=by
    intro a ha
    obtain ⟨P,hP,h⟩:=mem_biUnion.mp ha
    exact ((hbin P hP).2 a h).1
  refine ⟨D,hsub,rfl,hpaid,?_⟩
  have hc:=card_sdiff_add_card_eq_card hpaid
  have he:D.paid.card = ∑ P ∈ T,(A P).card:=D.paid_card
  omega

end
end Koala6979.Proof07
