import ProximityPrize.SubmissionLower.DynamicSizes
import ProximityPrize.SubmissionLower.LowPrices6979
import ProximityPrize.SubmissionLower.Port79_41
import ProximityPrize.SubmissionLower.Solve14Bank
import ProximityPrize.SubmissionLower.ExtendedHead
import ProximityPrize.SubmissionLower.Link14Boundary
import ProximityPrize.SubmissionLower.Link14Singular

section Pack
/- A delay of four supplies a fourth-variable cut which can be used simultaneously
   at all marks. We differentiate at the true multiplicity in the ambient ring. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 15000
namespace Koala6979.Proof04.Dynamic
noncomputable section
open Part23 MvPolynomial Finset
open K1_13_6 (GenericField)
open K1_13 (Geom extend jet)
open Koala6978.Jet4 (evalGeneric5 jetPoint5)
open Koala6978.Jet4.Subcase2bCore
open Koala6978.Jet4.Row4Bank24000
open scoped BigOperators
abbrev Four := Jets GenericField 4
def shift (v : Fin 4 → GenericField) : Four →+* Four :=
  eval₂Hom C (fun i => MvPolynomial.X i + C (v i))

private theorem products (M : Ideal Four) (t : Fin 4 → Four)
    (ht : ∀ i, t i ∈ M) (e : Fin 4 →₀ ℕ) (A : Finset (Fin 4)) :
    (∏ i ∈ A, t i ^ e i) ∈ M ^ (∑ i ∈ A, e i) := by
  induction A using Finset.induction_on with
  | empty => simp [Ideal.one_eq_top]
  | @insert i A hi ih =>
    rw [prod_insert hi,sum_insert hi,pow_add]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (ht i) (e i)) ih

theorem order_mem {R : Four} {S : Polynomial Geom} {d : ℕ}
    (ho : Part21.GenericOrder R S d) : R ∈ (Ideal.comap up (mark5 S)) ^ d := by
  let y := fun i : Fin 4 => Part21.coeffMap (jet S i)
  let ψ := shift (-y)
  let T := shift y R
  have hψ : ψ.comp (shift y) = RingHom.id Four := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [ψ,shift]
    · intro i
      simp [ψ,shift,add_assoc]
  have he : ψ T = R := DFunLike.congr_fun hψ R
  have hx (i : Fin 4) : ψ (MvPolynomial.X i) ∈ Ideal.comap up (mark5 S) := by
    change evalGeneric5 S (up (ψ (MvPolynomial.X i))) = 0
    have h : jetPoint5 S i.castSucc = y i := rfl
    simp [ψ,shift,up,evalGeneric5,h]
  rw [← he, MvPolynomial.as_sum T, map_sum]
  apply Ideal.sum_mem
  intro e hm
  refine Ideal.pow_le_pow_right (ho e hm) ?_
  rw [MvPolynomial.monomial_eq, map_mul]
  apply Ideal.mul_mem_left
  simp only [Finsupp.prod,map_prod,map_pow]
  exact products _ (fun i => ψ (MvPolynomial.X i)) hx e e.support
private theorem deriv_power {k R:Type*} [CommRing k] [CommRing R] [Algebra k R]
    (D:Derivation k R R) (M:Ideal R) (r:ℕ) :
    ∀ x ∈ M ^ (r+1),D x ∈ M ^ r:=by
  induction r with
  | zero => intro x _; simp [Ideal.one_eq_top]
  | succ r ih =>
    intro x hx
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      rw [D.leibniz,smul_eq_mul,smul_eq_mul]
      apply Ideal.add_mem
      · exact Ideal.mul_mem_right _ _ ha
      · rw [pow_succ,mul_comm b]
        exact Ideal.mul_mem_mul (ih a ha) hb
    · intro a b ha hb
      rw [map_add]
      exact Ideal.add_mem _ ha hb

theorem iterate_mem {W : Four} {a d : ℕ} (I : Ideal Four)
    (ho : W ∈ I^(d+a)) : (pderiv 3)^[a] W ∈ I^d := by
  induction a generalizing d with
  | zero => exact ho
  | succ a ih =>
    rw [Function.iterate_succ_apply']
    exact deriv_power (pderiv 3) I d _ (ih (d:=d+1) (by rwa [show d+1+a=d+(a+1) by omega]))

theorem iterate_le (W : Four) (a : ℕ) (v : Fin 4 → ℕ) :
    weightedTotalDegree v ((pderiv 3)^[a] W) ≤ weightedTotalDegree v W := by
  induction a with
  | zero => exact le_rfl
  | succ a ih =>
    rw [Function.iterate_succ_apply']
    exact (weightedTotalDegree_pderiv_le _ 3 _).trans ih

theorem cut {w : P1.I → P1.K} {Γ : Finset P1.K} {s : P1.K → Polynomial P1.K}
    (h : Part21.Good w Γ s) {f : Four} (hf : Irreducible f)
    (ht : 0 < f.degreeOf 3) (hp : f.degreeOf 3 < K1.p) (hd : 4 ≤ Join03.delay w f) :
    ∃ u : Four, ¬ f ∣ u ∧ deg u ≤ 32160 ∧ idx u ≤ 13920 ∧
       ∀ γ ∈ Γ, u ∈ (Ideal.comap up (mark5 (extend (s γ))))^4 := by
  obtain ⟨W,r,a,hW,_,hr,hfa,hn⟩ := Join03.attaining (by decide : 0 < 4) hd
  let Q := Part21.generic W
  have hm : Q ∈ Part21.U w r := Part21.generator_mem hW
  have box := Join03.bank_box r hm
  unfold K1_13.InBox at box
  rw [shape4_b_eq,shape4_j_eq,shape4_t_eq,weightedTotalDegree_piSingle] at box
  have hnq : Q ≠ 0 := fun hz => hn (by change f^(a+1) ∣ Q; rw [hz]; exact dvd_zero _)
  have ha : a < K1.p := by
    have hw : (f^a).degreeOf 3 ≤ Q.degreeOf 3 := by
      rw [← weightedTotalDegree_piSingle,← weightedTotalDegree_piSingle]
      exact weightedTotalDegree_le_of_dvd _ hfa hnq
    rw [degreeOf_pow_eq 3 f a hf.ne_zero] at hw
    have htop : Q.degreeOf 3 ≤ 4320 := box.2.2
    have := Nat.mul_le_mul_left a ht
    change a * 1 ≤ _ at this
    have hp' : 4320 < K1.p := by decide
    omega
  refine ⟨(pderiv 3)^[a] Q,?_,(iterate_le Q a 1).trans box.1,
    (iterate_le Q a Fin.val).trans box.2.1,?_⟩
  · have hs : ¬ f ∣ pderiv 3 f := Part41.proper_partial hf.ne_zero _ ht hp
    obtain ⟨g,hg⟩ := hfa
    have hg' : ¬ f ∣ g := by
      rintro ⟨z,rfl⟩
      exact hn ⟨z,by rw [hg,pow_succ,mul_assoc]⟩
    unfold Q
    rw [hg]
    exact Part41.exact_partial hf 3 hs ha hg'
  · intro γ hγ
    have ord := order_mem (Part21.simultaneous h hm γ hγ)
    exact iterate_mem _ (Ideal.pow_le_pow_right (show 4+a ≤ r by omega) ord)
end
end Koala6979.Proof04.Dynamic
#print axioms Koala6979.Proof04.Dynamic.cut
end Pack

section Pack
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false
namespace Koala6979.Solve14
noncomputable section
open P1 (K I)
open K1_13 (Geom extend Row atJet)
open K1_13_6 (GenericField)
open Koala6978.Jet4.AlgGeo (liftRow totalDeriv)
open Proof04 (rowMap up mark5 slope deg idx chartSlices)
open Part23 (five pairIdeal)
variable [regime87 : ContactRegime87]

def delayed (u : Four) : SectionData := ⟨up (u^3150), Proof04.Dynamic.rCost⟩

theorem delayed_geom {F:Row 4} {u : Four}
    (hf:Irreducible F) (ht:0 < F.degreeOf 3) (hp:F.degreeOf 3 < K1.p)
    (hb:2 ≤ deg (rowMap F)) (hb' :deg (rowMap F) ≤ 79380000) (hj:3 ≤ idx (rowMap F))
    (hu:¬ rowMap F ∣ u) (hd:deg u ≤ 32160) (hi:idx u ≤ 13920) :
    Geometry F (delayed u) hb hj := by
  have ht' :0 < (rowMap F).degreeOf 3:=by rw [Proof04.rowMap_deg]; exact ht
  have prime:=Proof04.rowMap_prime hf ht
  have proper:=Proof04.slope_proper (n:=3) hf ht hp (by decide)
  have flow:=Proof04.flow_five (f:=F) (by omega) hj
  obtain ⟨sz,upB⟩ := Proof04.Dynamic.graph_sizes prime ht' proper hb hb' flow hu hd hi
  constructor
  · constructor
    · unfold graph openCoord lifted derived
      rw [Proof04.rowMap_lift,Proof04.rowMap_lift,Proof04.flow_eq]
      exact sz.prime
    · unfold graph openCoord lifted derived
      rw [Proof04.rowMap_lift,Proof04.rowMap_lift,Proof04.flow_eq]
      exact sz.graphHeight
    · unfold sectionOf openCoord lifted derived
      rw [Proof04.rowMap_lift,Proof04.rowMap_lift,Proof04.flow_eq]
      exact fun P hP => (sz.sectionPrimes P hP).1
  · unfold graph openCoord lifted derived
    rw [Proof04.rowMap_lift,Proof04.rowMap_lift,Proof04.flow_eq]
    exact (Proof04.graph_pair prime proper hb hj flow).2
  · unfold sectionOf openCoord lifted derived
    rw [Proof04.rowMap_lift,Proof04.rowMap_lift,Proof04.flow_eq]
    exact upB

theorem delayed_through {s : Scalar} {F : Row 4} {a : K} {u : Four}
    (hf : atJet F (extend (s a)) = 0) (hs : atJet (slope F) (extend (s a)) ≠ 0)
    (ho : u ∈ (Ideal.comap up (mark5 (extend (s a))))^4) :
    Through s F (delayed u) a := by
  have hd:openCoord F ∉ point s a:=mt (lifted_mem _ _ _).mp hs
  have hp: (point s a).IsPrime:=RingHom.ker_isPrime _
  refine ⟨Proof04.sat_le hp hd ?_,hd,?_⟩
  · rw [pairIdeal,sup_le_iff,Ideal.span_singleton_le_iff_mem,Ideal.span_singleton_le_iff_mem]
    refine ⟨(lifted_mem _ _ _).mpr hf,?_⟩
    exact (Koala6978.Jet4.atJet_eq_zero_iff_evalGeneric5 (totalDeriv F) _).mp
      (Koala6978.Jet4.AlgGeo.totalDeriv_atJet_eq_zero hf)
  · have hrs : 1 ≤ contactOrder87 ∧ contactOrder87 ≤ 4*3150 := by
      rcases contactOrder87_cases with h | h | h | h | h <;> omega
    exact Proof04.Dynamic.marked_section (N:=3150) hrs.1 hrs.2 hf hs ho
end
end Koala6979.Solve14
#print axioms Koala6979.Solve14.delayed_geom
#print axioms Koala6979.Solve14.delayed_through
end Pack

section Pack
/- Price an incident set without requesting a three-variable pair. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
variable [regime87 : ContactRegime87]
namespace Koala6979.Companion
noncomputable section
open Finset
open P1 (K I)
open K1_13 (Row Geom extend atJet shape TrueWeightLE)
open K1_13_6 (separant GenericField)
open Proof04 (deg idx rowMap slope)
open Join03 (Word Messages Jets Head mark incident)
open Koala6978.Jet4.Subcase2bCore (shape4 shape4_b_eq)
open Crit01 (earlyOpen earlyPiece boundary lam)
open Part19 (Messages6979)
open MvPolynomial (pderiv)
open scoped Classical
local instance : CharP Geom K1.p :=
  charP_of_injective_ringHom K1_13.embed.injective K1.p
local instance : CharP (Polynomial Geom) K1.p :=
  charP_of_injective_ringHom (Polynomial.C_injective (R:=Geom)) K1.p
variable {w : Word} {s : Messages} {Γ seed : Finset K} {f : Jets} {H : Head w}

def fee (u : Solve14.SectionData) (b j : ℕ) :=
  let d : ℝ := 133500
  let z := Proof04.Z b j
  max (z*73*d^2) (u.cost b j * (d+5625)*(d+12525) + z*d*(lam^2/5626))

def Regular : Prop :=
  ∀ {w : Word} {s : Messages} {Δ : Finset K} {F:Row 4} {u:Solve14.SectionData}
    {hb : 2 ≤ deg (rowMap F)} {hj : 3 ≤ idx (rowMap F)},
    Messages6979 w Δ s → Solve14.Geometry F u hb hj →
    (∀ a ∈ Δ,Solve14.Through s F u a) → TrueWeightLE F 31140849 →
    (Δ.card:ℝ) ≤ fee u (deg (rowMap F)) (idx (rowMap F))

def charge (b j : ℕ) :=
  max (Proof04.Z b j * 73 * (133500:ℝ)^2)
    (Proof04.Dynamic.rCost b j * (133500+5625)*(133500+12525) +
      Proof04.Z b j * 133500 * (lam^2/5626))
private theorem union_price {A B : Finset K} {x y : ℝ}
    (ha : (A.card : ℝ) ≤ x) (hb : (B.card : ℝ) ≤ y) : ((A ∪ B).card : ℝ) ≤ x+y :=
  le_trans (by exact_mod_cast card_union_le A B :
    ((A ∪ B).card : ℝ) ≤ A.card + (B.card : ℝ)) (add_le_add ha hb)

theorem open_bound (pay : Regular) (hm:Messages6979 w Γ s)
    (hf : f ∈ H.factors) (hb : 2 ≤ (shape4 f).b) (hd : 4 ≤ Join03.delay w f) :
    ((earlyOpen Γ seed s f).card:ℝ) ≤ charge (shape4 f).b (shape4 f).j := by
  have good : Part21.Good w Γ s := fun a ha => ⟨hm.degree a ha,hm.hits a ha⟩
  obtain ⟨u,hu,hdg,hi,ord⟩ := Proof04.Dynamic.cut good (H.irr f hf) (H.top f hf).1
    (H.top f hf).2 hd
  obtain ⟨F,rep,small,light,_,onRow⟩ := Crit01.early_row hf
  have ht : 0 < F.degreeOf 3 := by
    change 0 < (shape F).t
    rw [rep.shape_eq]
    exact (H.top f hf).1
  have hp : F.degreeOf 3 < K1.p := by
    change (shape F).t < K1.p
    rw [rep.shape_eq]
    exact (H.top f hf).2
  have e : shape4 (rowMap F) = shape4 f := (Proof05.row_shape F).trans rep.shape_eq
  have eb : deg (rowMap F) = (shape4 f).b :=
    (shape4_b_eq (rowMap F)).symm.trans (congrArg K1_13.Shape.b e)
  have ej : idx (rowMap F) = (shape4 f).j := congrArg K1_13.Shape.j e
  have proper : ¬ rowMap F ∣ u := by
    intro h
    apply hu
    obtain ⟨c,_,hc⟩ := rep.eq
    exact dvd_trans (show f ∣ Part25.nativeRow F from hc.symm ▸ dvd_mul_left _ _) h
  have ht' : 0 < (rowMap F).degreeOf 3 := by rw [Proof04.rowMap_deg]; exact ht
  rw [rep.shape_eq] at small
  have geo := Solve14.delayed_geom rep.irr ht hp (by omega) (by omega)
    (Proof04.support_range ht').1 proper hdg hi
  have sub : earlyOpen Γ seed s f ⊆ Γ \ seed :=
    (filter_subset _ _).trans (filter_subset _ _)
  have inc (a:K) (ha:a ∈ earlyOpen Γ seed s f) :
      Solve14.Through s F (Solve14.delayed u) a := by
    obtain ⟨hMark,sep⟩ := mem_filter.mp ha
    obtain ⟨hγ,mem⟩ := mem_filter.mp hMark
    obtain ⟨hit,reg⟩ := Crit01.physical_regular rep mem sep
    have hs : atJet (slope F) (extend (s a)) ≠ 0 := by
      have cast : ((3+1 : ℕ) : Polynomial Geom) ≠ 0 :=
        fun he => (by decide : ¬ K1.p ∣ (3+1)) ((CharP.cast_eq_zero_iff _ K1.p _).mp he)
      unfold Proof04.slope atJet
      rw [map_mul,MvPolynomial.eval_C]
      exact mul_ne_zero cast reg
    exact Solve14.delayed_through hit hs (ord a (mem_sdiff.mp hγ).1)
  have paid := pay (hm.mono (sub.trans sdiff_subset)) geo inc light
  rw [eb,ej] at paid
  exact paid

theorem early_bound (pay : Regular) (hm:Messages6979 w Γ s)
    (hf : f ∈ H.factors) (hb : 2 ≤ (shape4 f).b) (hd : 4 ≤ Join03.delay w f) :
    ((incident Γ seed s f).card : ℝ) ≤ charge (shape4 f).b (shape4 f).j +
      3*lam^2*Proof04.Y (shape4 f).b (shape4 f).j + Crit01.topBoundary (shape4 f).b := by
  have reg := open_bound (seed:=seed) pay hm hf hb hd
  have sl := Crit01.slope (H.irr f hf) (Crit01.head_box hf) (H.top f hf).1
  have hv := Crit01.positive sl.pos (Nat.succ_pos (shape4 f).j)
  obtain ⟨pair,bd,jd⟩ := sl.pair_derivative (H.irr f hf) (H.top f hf).1
  have sing := Crit01.pair_bill («X» := (shape4 f).b-1) («Y» := (shape4 f).j-3) hv pair bd jd
    (earlyPiece Γ seed s f) (by positivity : 0 ≤ 3*lam^2) (Link14.singular hm hf hv)
  have sub : ((incident Γ seed s f).card : ℝ) ≤
      ((earlyOpen Γ seed s f ∪ (Proof06.components f (pderiv 3 f)).biUnion (earlyPiece Γ seed s f) ∪
        boundary (Γ \ seed) s f).card : ℝ) := by
    exact_mod_cast card_le_card (Crit01.early_cover Γ seed s f)
  have miss := Link14.missed (hm.mono (show Γ \ seed ⊆ Γ from sdiff_subset))
    (H.irr f hf) (Crit01.head_box hf) (H.top f hf).1
  exact sub.trans (union_price (union_price reg sing) miss)

theorem dynamic_fibre (pay : Regular) (hm : Messages6979 w Γ s)
    (hf : f ∈ H.factors) (state : Solve12.State (shape4 f).b (shape4 f).j)
    (hb : 2 ≤ (shape4 f).b) (hd : 4 ≤ Join03.delay w f)
    (hnew : Solve12.oldLastB (shape4 f).j < (shape4 f).b)
    (which : regime87.tier = tier88 (shape4 f).b) :
    (incident Γ seed s f).card ≤
      Solve12.price (shape4 f).b (shape4 f).j + Solve12.Vol.surcharge (shape4 f).j := by
  have bill := early_bound (seed:=seed) pay hm hf hb hd
  have eq:Crit01.lam = Solve12.Vol.lam:=by
    norm_num [Crit01.lam,Part25.lowLambda,Solve12.Vol.lam]
  have lt : charge (shape4 f).b (shape4 f).j + 3*lam^2*Proof04.Y (shape4 f).b (shape4 f).j +
      Crit01.topBoundary (shape4 f).b <
      ((Solve12.price (shape4 f).b (shape4 f).j + Solve12.Vol.surcharge (shape4 f).j:ℕ):ℝ)+1 := by
    unfold charge Crit01.topBoundary Crit01.ordinary
    rw [eq]
    have vol := (Solve12.Vol.dynamic_bound state hb hnew which).1
    push_cast at vol ⊢
    exact vol
  exact Nat.le_of_lt_succ (by exact_mod_cast bill.trans_lt lt)
end
end Koala6979.Companion
#print axioms Koala6979.Companion.dynamic_fibre
end Pack
