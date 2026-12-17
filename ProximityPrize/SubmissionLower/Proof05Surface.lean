import ProximityPrize.SubmissionLower.Proof05
import ProximityPrize.SubmissionLower.Merge03Division
/-!
Physical representatives, regular and singular candidate lists, and
the local implicit-cut costs of allocation 01 §8. All candidates are
contractions of actual minimal primes of the given physical pair.
-/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false

namespace Koala6979.Proof05
noncomputable section

open Finset
open MvPolynomial (C pderiv)
open K1_13 (Geom Row jet atJet extend shape Shape InBox TrueWeightLE OrderAt)
open K1_13_6 (GenericField GeoJets toGeneric separant intersectionIdeal markIdeal)
open Koala6978.Jet4.Subcase2bCore
open Koala6978.Jet4.Subcase2b (toGen toGen_injective shape4_toGen clearDenom_irred_genToRow4)
open Koala6978.Jet4.Subcase2bAncLead (pow_dvd_row4_of_toGen_pow_dvd natDegree_pow_dvd_row4)
open Koala6978.Jet4.Subcase2bAncillaryCore (minPrimes_card_le_mul_b)
open Koala6978.Jet4.Subcase2bSing (shape_iter_separant_le)
open Part25 (NativeJets nativeRow nativeMark base Assigned)
open scoped Classical

abbrev Labels:=Finset K1.K
abbrev Scalar:=K1.K → Polynomial K1.K
abbrev Surface:=Ideal NativeJets

local instance:CharP Geom K1.p:=charP_of_injective_ringHom K1_13.embed.injective K1.p
local instance:CharP (Polynomial Geom) K1.p:=
  charP_of_injective_ringHom (Polynomial.C_injective (R:=Geom)) K1.p
local instance:CharP GenericField K1.p:=
  charP_of_injective_ringHom (IsFractionRing.injective (Polynomial Geom) GenericField) K1.p

def point (s:Scalar) (a:K1.K):=nativeMark (extend (s a))

theorem point_prime (s:Scalar) (a:K1.K): (point s a).IsPrime:=by
  letI: (markIdeal (extend (s a))).IsPrime:=RingHom.ker_isPrime _
  exact Ideal.comap_isPrime base (markIdeal (extend (s a)))

theorem row_mem {R:Row 4} {S:Polynomial Geom} :
    nativeRow R ∈ nativeMark S ↔ atJet R S = 0:=by
  rw [Part25.nativeMark,Ideal.mem_comap,Part25.base_row]
  exact K1_13_6_1.mem_markIdeal

theorem row_nonzero {R:Row 4} (h:R ≠ 0):nativeRow R ≠ 0:=
  fun hz => h (toGen_injective (show toGen R = toGen 0 from hz.trans (map_zero nativeRow).symm))

theorem row_shape (R:Row 4):shape4 (nativeRow R) = shape R:=shape4_toGen R

theorem row_sep (R:Row 4):nativeRow (separant R) = pderiv 3 (nativeRow R):=by
  simp only [Part25.nativeRow,separant,MvPolynomial.pderiv_map]

theorem row_iterate (R:Row 4) (a:ℕ) :
    nativeRow (separant^[a] R) = (pderiv 3)^[a] (nativeRow R):=by
  induction a with
  | zero => rfl
  | succ a ih => rw [Function.iterate_succ_apply',row_sep,ih,Function.iterate_succ_apply']

section MarkOrder

open MvPolynomial

private def translate (x:Fin 4 → Polynomial Geom):Row 4 →+* Row 4:=
  eval₂Hom C (fun i => MvPolynomial.X i + C (x i))

private theorem translate_C (x:Fin 4 → Polynomial Geom) (c:Polynomial Geom) :
    translate x (C c) = C c:=by rw [translate,eval₂Hom_C]

private theorem translate_X (x:Fin 4 → Polynomial Geom) (i:Fin 4) :
    translate x (MvPolynomial.X i) = MvPolynomial.X i + C (x i):=by rw [translate,eval₂Hom_X']

private theorem undo (x:Fin 4 → Polynomial Geom) (R:Row 4) :
    translate (-x) (translate x R) = R:=by
  have h: (translate (-x)).comp (translate x) = RingHom.id (Row 4):=by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [RingHom.comp_apply,translate_C,translate_C,RingHom.id_apply]
    · intro i
      rw [RingHom.comp_apply,translate_X,map_add,translate_X,translate_C,
        show (-x) i = -(x i) from rfl,map_neg,add_assoc,neg_add_cancel,add_zero,
        RingHom.id_apply]
  exact DFunLike.congr_fun h R

private theorem product_order (M:Surface) (y:Fin 4 → NativeJets)
    (hy: ∀ i,y i ∈ M) (e:Fin 4 →₀ ℕ) (T:Finset (Fin 4)) :
    (∏ i ∈ T,(y i) ^ e i) ∈ M ^ (∑ i ∈ T,e i):=by
  induction T using Finset.induction_on with
  | empty => simp [Ideal.one_eq_top]
  | @insert i T hi ih =>
    rw [prod_insert hi,sum_insert hi,pow_add]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (hy i) (e i)) ih

/-- Convert the shifted-support order into membership in the ordinary
power of the native rational mark. There is no localization denominator. -/
theorem native_order {R:Row 4} {S:Polynomial Geom} {r:ℕ}
    (h:OrderAt R S r):nativeRow R ∈ nativeMark S ^ r:=by
  let x:Fin 4 → Polynomial Geom:=jet S
  let ψ:=nativeRow.comp (translate (-x))
  let T:=translate x R
  have he:ψ T = nativeRow R:=by
    change nativeRow (translate (-x) (translate x R)) = nativeRow R
    rw [undo]
  have hy (i:Fin 4):ψ (MvPolynomial.X i) ∈ nativeMark S:=by
    apply row_mem.mpr
    change eval x (translate (-x) (MvPolynomial.X i)) = 0
    rw [translate_X,map_add,eval_X,eval_C,show (-x) i = -(x i) from rfl,
      add_neg_cancel]
  rw [← he,MvPolynomial.as_sum T,map_sum]
  apply Ideal.sum_mem
  intro e hm
  have hr:=h e hm
  refine Ideal.pow_le_pow_right hr ?_
  rw [monomial_eq,map_mul]
  apply Ideal.mul_mem_left
  simp only [Finsupp.prod,map_prod,map_pow]
  exact product_order _ (fun i => ψ (MvPolynomial.X i)) hy e e.support

theorem drop_power {M:Surface} {Q:NativeJets} {r a:ℕ}
    (h:Q ∈ M^(r+a)): (pderiv 3)^[a] Q ∈ M^r:=by
  have prod (x y:NativeJets):Part25.coord 3 (x*y) =
      Part25.coord 3 x*y + x*Part25.coord 3 y:=by
    change pderiv 3 (x*y) = pderiv 3 x * y + x * pderiv 3 y
    rw [pderiv_mul]
  have h' :=Part25.iterate_contact (Part25.coord 3) prod M
    (map_zero (Part25.coord (F:=GenericField) 3)) a r
    (show Q ∈ Part25.contact M 0 (r+a) from Ideal.mem_sup_left h)
  simp only [Part25.contact,Ideal.span_singleton_eq_bot.mpr (rfl: (0:NativeJets) = 0),
    sup_bot_eq] at h'
  exact h'

end MarkOrder

section Representatives

/-- The physical representative differs by a scalar of the rational field. -/
structure Represents (f:NativeJets) (R:Row 4):Prop where
  irr:Irreducible R
  eq: ∃ u:GenericField,u ≠ 0 ∧ nativeRow R = C u * f
  shape_eq:shape R = shape4 f

theorem representative {f:NativeJets} (hi:Irreducible f) :
    ∃ R,Represents f R:=by
  obtain ⟨R,u,hir,hu,he,_,hs⟩:=clearDenom_irred_genToRow4 hi
  exact ⟨R,hir,⟨u,hu,he⟩,hs⟩

variable {f:NativeJets} {R:Row 4}

theorem Represents.dvd (h:Represents f R):nativeRow R ∣ f:=by
  obtain ⟨u,hu,he⟩:=h.eq
  rw [he]
  have hunit:IsUnit (C u:NativeJets):= (isUnit_iff_ne_zero.mpr hu).map C
  exact hunit.mul_left_dvd.mpr (dvd_refl _)

theorem Represents.mem (h:Represents f R) {P:Surface} (hf:f ∈ P):nativeRow R ∈ P:=by
  obtain ⟨u,_,he⟩:=h.eq
  rw [he]
  exact P.mul_mem_left _ hf

theorem Represents.proper (h:Represents f R) {Q:Row 4} (hd: ¬ f ∣ nativeRow Q) :
    ¬ R ∣ Q:=by
  intro hv
  obtain ⟨u,_,he⟩:=h.eq
  have hdiv:f ∣ nativeRow R:=by rw [he]; exact dvd_mul_left _ _
  exact hd (hdiv.trans (map_dvd nativeRow hv))

theorem Represents.point_weight (h:Represents f R) (ht:0 < (shape4 f).t)
    {W:Row 4} (hn:W ≠ 0) (hd:f ∣ nativeRow W) (hw:TrueWeightLE W (K1.p-1)) :
    TrueWeightLE R (K1.p-1):=by
  have ht' :1 ≤ (shape R).t:=by rw [h.shape_eq]; exact ht
  have hd' :R ∣ W:=Koala6978.Jet4.Subcase2bAncLead.dvd_row4_of_toGen_dvd h.irr ht'
    (h.dvd.trans hd)
  exact Koala6978.Jet4.Subcase2bAncAux.trueWeight_of_dvd_row4 hn hd' hw

private theorem power_total {g:NativeJets} (hg:g ≠ 0) (k:ℕ) :
    (shape4 (g^k)).b = k*(shape4 g).b:=by
  induction k with
  | zero => simp [shape4]
  | succ k ih =>
    rw [pow_succ,(shape4_mul_eq (pow_ne_zero k hg) hg).1,ih,Nat.succ_mul]

/-- All early factors have a light physical representative. 255 is
the actual multiplicity forced at the deep generator, not the number
of occurrences of this factor in the point equation. -/
theorem Represents.early_weight (h:Represents f R) (ht:0 < (shape4 f).t)
    {W:Row 4} (hn:W ≠ 0) (hd:f^255 ∣ nativeRow W)
    (hw:TrueWeightLE W 4313947679) (hb: (shape W).b ≤ 32160) :
    R^255 ∣ W ∧ (shape R).b ≤ 126 ∧ TrueWeightLE R 33759987 ∧ TrueWeightLE R (K1.p-1):=by
  have ht' :1 ≤ (shape R).t:=by rw [h.shape_eq]; exact ht
  have hpow:= (pow_dvd_pow_of_dvd h.dvd 255).trans hd
  have hd' :R^255 ∣ W:=pow_dvd_row4_of_toGen_pow_dvd h.irr ht' hpow
  have hdeg:= (box_dvd (row_nonzero hn) hpow).1
  rw [power_total (row_nonzero h.irr.ne_zero),row_shape,row_shape] at hdeg
  have h99: (shape R).b ≤ 126:=by omega
  have hx:=natDegree_pow_dvd_row4 (D_x:=4313947679) (by decide:0 < 255) hn hd'
    (fun m hm => (Nat.le_add_right _ _).trans (hw m hm))
  have hw' :TrueWeightLE R 33759987:=by
    intro m hm
    have hms:m.sum (fun _ a => a) ≤ 126:=
      (Finset.le_sup (f:=fun e:Fin 4 →₀ ℕ => e.sum fun _ a => a) hm).trans h99
    have hm' :m.sum (fun i a => (133671 - i.val) * a) ≤ 133671*126:=by
      calc
        _ ≤ m.sum (fun _ a => 133671 * a):=by
          unfold Finsupp.sum
          exact sum_le_sum fun i _ => Nat.mul_le_mul_right _ (Nat.sub_le _ _)
        _ = 133671 * m.sum (fun _ a => a):=by unfold Finsupp.sum; rw [mul_sum]
        _ ≤ _:=Nat.mul_le_mul_left _ hms
    exact (Nat.add_le_add (hx m hm) hm').trans (by decide)
  exact ⟨hd',h99,hw',fun m hm => (hw' m hm).trans (by decide)⟩

end Representatives

section Companion

variable {Γ:Labels} {s:Scalar} {e:ℕ} {R Q:Row 4}

structure Companion (Γ:Labels) (s:Scalar) (e:ℕ) (R Q:Row 4):Prop where
  proper: ¬ R ∣ Q
  box:InBox (shape Q) Part41.bank
  weight:TrueWeightLE Q 4313947679
  orders: ∀ γ ∈ Γ,nativeRow Q ∈ point s γ ^ e

/-- Use the true multiplicity and the *same* physical generator for the
weight, the coprimality and all labels' contact estimates. -/
theorem physical_companion {f:NativeJets} (hi:Irreducible f)
    (ht:0 < (shape4 f).t) (hp: (shape4 f).t < K1.p) (hR:Represents f R)
    {W:Row 4} {a:ℕ} (hw:TrueWeightLE W 4313947679)
    (hb:InBox (shape W) Part41.bank)
    (ho: ∀ γ ∈ Γ,OrderAt W (extend (s γ)) (e+a))
    (hd:f^a ∣ nativeRow W) (hnext: ¬ f^(a+1) ∣ nativeRow W) :
    Companion Γ s e R (separant^[a] W):=by
  have hn:nativeRow W ≠ 0:=fun hz => hnext (by rw [hz]; exact dvd_zero _)
  have hdeg:= (box_dvd hn hd).1
  rw [power_total hi.ne_zero,row_shape] at hdeg
  have ha:a < K1.p:=by
    have hb' : (shape W).b ≤ 32160:=hb.1
    have ha' :a ≤ a * (shape4 f).b:=
      Nat.le_mul_of_pos_right _ (one_le_totalDegree_of_irreducible hi)
    exact ((ha'.trans hdeg).trans hb').trans_lt (by decide)
  obtain ⟨g,hg⟩:=hd
  have hg' : ¬ f ∣ g:=by
    rintro ⟨t,ht'⟩
    exact hnext ⟨t,by rw [hg,ht',pow_succ,mul_assoc]⟩
  refine ⟨hR.proper ?_,?_,Koala6978.Jet4.Subcase2b5D.trueWeight_iter_separant hw a,?_⟩
  · rw [row_iterate,hg]
    exact Part41.exact_partial hi 3 (Part41.proper_partial hi.ne_zero 3 ht hp) ha hg'
  · have h' :=shape_iter_separant_le (b:=32160) (j:=13920) (t:=4320) hb a
    exact ⟨h'.1.trans (Nat.sub_le _ _),h'.2.1.trans (Nat.sub_le _ _),
      h'.2.2.trans (Nat.sub_le _ _)⟩
  · intro γ hγ
    rw [row_iterate]
    exact drop_power (native_order (ho γ hγ))

theorem Companion.vanishes (h:Companion Γ s e R Q) (he:0 < e)
    {γ:K1.K} (hγ:γ ∈ Γ):atJet Q (extend (s γ)) = 0:=by
  apply row_mem.mp
  have hm:nativeRow Q ∈ point s γ ^ 1:=
    Ideal.pow_le_pow_right (show 1 ≤ e from he) (h.orders γ hγ)
  rw [pow_one] at hm
  exact hm

theorem proper_sep (hn:R ≠ 0) (ht:0 < (shape R).t) (hp: (shape R).t < K1.p) :
    ¬ R ∣ separant R:=by
  intro hd
  have h:=map_dvd nativeRow hd
  rw [row_sep] at h
  rw [← row_shape] at ht hp
  exact Part41.proper_partial (row_nonzero hn) 3 ht hp h

end Companion

section Candidates

open K1_13_6 (cycleLength)

/-- Each element of this finite set is already a native contraction.
Conjugate geometric components count only once. -/
def candidates (R Q:Row 4):Finset Surface:=
  (intersectionIdeal R Q).minimalPrimesFinset.image (fun «Z» => «Z».comap base)

structure Pair (R Q:Row 4):Prop where
  irr:Irreducible R
  top:0 < (shape R).t
  proper: ¬ R ∣ Q
  left: (shape R).b ≤ 386
  right: (shape Q).b ≤ 32160

def Over (R Q:Row 4) (P:Surface):Prop:=
  ∃ «Z» :Ideal GeoJets,(intersectionIdeal R Q).IsMinimalPrime «Z» ∧ «Z».comap base = P

def SmoothBranch (P:Surface):Prop:=
  ∃ («Z» :Ideal GeoJets) (hz: «Z».IsPrime),«Z».comap base = P ∧ «Z».height = 2 ∧
    cycleLength ((«Z».comap base).map base) «Z» hz < (K1.p:ℕ∞)

variable {R Q:Row 4} {P:Surface} {S:Polynomial Geom}

theorem mem_candidates:P ∈ candidates R Q ↔ Over R Q P:=by
  simp only [candidates,mem_image,Ideal.mem_minimalPrimesFinset,Over]
  rfl

theorem Pair.count (h:Pair R Q) :
    (candidates R Q).card ≤ (shape R).b * (shape Q).b:=
  card_image_le.trans (minPrimes_card_le_mul_b h.irr h.top h.proper)

theorem Over.left (h:Over R Q P):nativeRow R ∈ P:=by
  obtain ⟨«Z»,hz,rfl⟩:=h
  rw [Ideal.mem_comap,Part25.base_row]
  exact hz.le (Ideal.subset_span (by simp))

theorem Over.right (h:Over R Q P):nativeRow Q ∈ P:=by
  obtain ⟨«Z»,hz,rfl⟩:=h
  rw [Ideal.mem_comap,Part25.base_row]
  exact hz.le (Ideal.subset_span (by simp))

theorem Over.prime (h:Over R Q P):P.IsPrime:=by
  obtain ⟨«Z»,hz,rfl⟩:=h
  letI:=hz.isPrime
  exact Ideal.comap_isPrime base «Z»

/-- No separability postulate on the finite list. The degree product
bounds the closed fibre length in characteristic p. -/
theorem Pair.branch (h:Pair R Q) (hp:P ∈ candidates R Q):SmoothBranch P:=by
  obtain ⟨«Z»,hz,he⟩:=mem_candidates.mp hp
  have hn:toGeneric R ≠ 0:=K1_13_6_3_6.toGeneric_ne_zero h.irr.ne_zero
  have hh: «Z».height = 2:=K1_13_6_1_2.pair_height hn
    (K1_13_7_1.proper_generic R Q h.irr h.proper) hz
  have hlen:= (Koala6978.Jet4.Descent.cutCycle_bounds_77 h.irr h.top h.proper).1 «Z» hz
  have hnum: (shape R).b * (shape Q).b < K1.p:=
    (Nat.mul_le_mul h.left h.right).trans_lt (by decide)
  have hlt:cycleLength (intersectionIdeal R Q) «Z» hz.isPrime < (K1.p:ℕ∞):=
    hlen.2.2.trans_lt (by exact_mod_cast hnum)
  exact ⟨«Z»,hz.isPrime,he,hh,
    Koala6978.Jet4.Subcase2bRow4.cycleLength_comap_map_lt_p hz hlt⟩

theorem candidate_at (hr:atJet R S = 0) (hq:atJet Q S = 0) :
    ∃ P ∈ candidates R Q,Assigned P S:=by
  letI: (markIdeal S).IsPrime:=RingHom.ker_isPrime _
  have hle:intersectionIdeal R Q ≤ markIdeal S:=by
    apply Ideal.span_le.mpr
    intro x hx
    rcases Set.mem_insert_iff.mp hx with h | h
    · rw [h]
      exact K1_13_6_1.mem_markIdeal.mpr hr
    · rw [Set.mem_singleton_iff.mp h]
      exact K1_13_6_1.mem_markIdeal.mpr hq
  obtain ⟨«Z»,hz,hm⟩:=Ideal.exists_minimalPrimes_le hle
  exact ⟨«Z».comap base,mem_candidates.mpr ⟨«Z»,hz,rfl⟩,«Z»,hz.isPrime,rfl,hm⟩

def both (R Q:Row 4):=candidates R Q ∪ candidates R (separant R)

theorem Pair.singular (h:Pair R Q):Pair R (separant R):=by
  have ht: (shape R).t < K1.p:=by
    have ht' : (shape R).t ≤ (shape R).b:=R.degreeOf_le_totalDegree 3
    exact (ht'.trans h.left).trans_lt (by decide)
  have hb:=Koala6978.Jet4.Subcase2bSing.shape_separant_le
    (g:=R) (b:= (shape R).b) (j:= (shape R).j) (t:= (shape R).t)
    ⟨le_rfl,le_rfl,le_rfl⟩
  exact ⟨h.irr,h.top,proper_sep h.irr.ne_zero h.top ht,h.left,
    ((hb.1.trans (Nat.sub_le _ _)).trans h.left).trans (by decide)⟩

theorem Pair.both_count (h:Pair R Q) :
    (both R Q).card ≤ (shape R).b * (32160 + (shape R).b + 1):=by
  have hb:=Koala6978.Jet4.Subcase2bSing.shape_separant_le
    (g:=R) (b:= (shape R).b) (j:= (shape R).j) (t:= (shape R).t)
    ⟨le_rfl,le_rfl,le_rfl⟩
  refine (card_union_le _ _).trans ((Nat.add_le_add h.count h.singular.count).trans ?_)
  rw [← Nat.mul_add]
  exact Nat.mul_le_mul_left _ ((Nat.add_le_add h.right (hb.1.trans (Nat.sub_le _ _))).trans
    (Nat.le_succ _))

theorem Pair.both_branch (h:Pair R Q) (hp:P ∈ both R Q):SmoothBranch P:=
  (mem_union.mp hp).elim h.branch h.singular.branch

/-- Choose the singular pair on the separant locus and the regular pair
elsewhere. The flags remain valid on the whole fibre of the choice. -/
def Routed (s:Scalar) (R Q:Row 4) (γ:K1.K) (P:Surface):Prop:=
  Assigned P (extend (s γ)) ∧
  ((atJet (separant R) (extend (s γ)) = 0 ∧ Over R (separant R) P) ∨
   (atJet (separant R) (extend (s γ)) ≠ 0 ∧ Over R Q P))

variable {Γ:Labels} {s:Scalar} {e:ℕ}

theorem route_pair (h:Companion Γ s e R Q) (he:0 < e)
    (hr: ∀ γ ∈ Γ,atJet R (extend (s γ)) = 0) :
    ∃ A:Surface → Labels,Fibres Γ (both R Q) (Routed s R Q) A:=by
  apply choose_fibres
  intro γ hγ
  by_cases hs:atJet (separant R) (extend (s γ)) = 0
  · obtain ⟨P,hp,ha⟩:=candidate_at (hr γ hγ) hs
    exact ⟨P,mem_union_right _ hp,ha,Or.inl ⟨hs,mem_candidates.mp hp⟩⟩
  · obtain ⟨P,hp,ha⟩:=candidate_at (hr γ hγ) (h.vanishes he hγ)
    exact ⟨P,mem_union_left _ hp,ha,Or.inr ⟨hs,mem_candidates.mp hp⟩⟩

theorem route_early_singular (Γ:Labels) (s:Scalar) (R:Row 4)
    (hr: ∀ γ ∈ Γ,atJet R (extend (s γ)) = 0) :
    ∃ A:Surface → Labels,
      Fibres (Γ.filter fun γ => atJet (separant R) (extend (s γ)) = 0)
        (candidates R (separant R)) (fun γ P => Assigned P (extend (s γ))) A:=by
  apply choose_fibres
  intro γ hγ
  exact candidate_at (hr γ (mem_filter.mp hγ).1) (mem_filter.mp hγ).2

end Candidates


end
end Koala6979.Proof05
