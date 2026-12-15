import ProximityPrize.SubmissionLower.DdZZ6ou4c
import ProximityPrize.SubmissionLower.Shadow

/-!
# Scalar donor for agreement 179633

This adapts the team's independent Port79_07 proof to the list argument in
r2wholek01, §§2–3. The imported 69.78 foundation by SinatrasC and earlier
contributors supplies the bo8 rectangle, its moment and rank certificates,
the native filtration, contact lemmas and cofactor counting tools.

At this agreement the rank surplus yields 17015 layers. Summing the
three-jet losses through order 127 and bounding the tail by monotonicity
gives at least 114349 independent directions at that order. The common
product bounds change at indices 5 and 6. The extracted point equation
has caps (147, 46, 23).
-/

namespace Koala6980.Part07
noncomputable section

set_option maxRecDepth 12000
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

open i4 (K Node node N n p gap close)
open P5_8 (Equation Jn bo8 donor_shape donorCaps caps Gq)
open P5_8_3 (rows nativeBand mem_rows mem_nativeBand dM layerBound layerCost)
open PolynomialDifferential
open scoped BigOperators

abbrev A:ℕ:=179633
def step:ℕ:=gap A + 2
def lastCut:ℕ:=bo8.m * A - 1
def orderAt (T:ℕ):ℕ:= (lastCut - T) / step + 1
abbrev margin:ℕ:=23356545898533340
abbrev mass:ℕ:=480943618700

theorem agreement_ok:i4.aRk A:= ⟨by decide,by decide,by decide,by decide⟩
theorem donor_width:bo8.m ≤ bo8.m * A - N * bo8.B:=by decide
theorem step_eq:step = 48564:=rfl
theorem lastCut_eq:lastCut = 826311799:=rfl
theorem layer_count:orderAt 0 = 17015:=rfl

/-- The two sides certify the exact rounding used both for the donor
layers and for the cofactor bound on the common product. -/
theorem mass_ceiling:step * (mass - 1) < margin ∧ margin ≤ step * mass:=by decide

private theorem mass_of_margin {x:ℕ} (h:margin ≤ step * x):mass ≤ x:=by
  by_contra! hx
  exact (not_le_of_gt mass_ceiling.1)
    (h.trans (Nat.mul_le_mul_left step (Nat.le_sub_one_of_lt hx)))

section Rank
open i4 (Vv apU)

-- Prove that the tail is empty while the source and its support are abstract.
private theorem full_prefix_rank {a r:ℕ} {s:i4.Source} (hs:i4.Rz s)
    (hw:s.m ≤ s.m * a - N * s.B) (hr:i4.aWw s (s.B + 1) ≤ r)
    (w:Node → K):Vv a s w ≤ n * r:=by
  have silent:i4.axY s (s.B + 1):=by
    intro j hj hq
    exact False.elim (Nat.not_succ_le_self s.B (hq.trans (hs.support j hj).1))
  exact (cw9.proof a s hs hw w).trans
    (Nat.mul_le_mul_left n ((a9M.proof a s (s.B + 1) hs hw le_rfl silent).trans hr))

/-- Subtracting the certified rank ceiling from the exact number of
columns leaves the stated margin. The actual rank can be smaller. -/
theorem donor_accounting :
    i4.aWw bo8 (bo8.B + 1) ≤ 0x62703852f02 ∧
    Fintype.card (apU A bo8) = n * 0x62703852f02 + margin:=by
  obtain ⟨hr,ht,hs,hv⟩:=
    P5_8_2.of_children qHvCGFa.proof qNtJgmd.proof qZtSHva.proof P6_8_1.proof
  have dim:=i4.cqa A bo8 donor_shape donor_width
  rw [ht,hs,hv] at dim
  have balance:n * 0x62703852f02 + margin + N * 0x1098bf757c00 =
      bo8.m * A * 0x12e20e912 + 0x5e143ee4d6c:=by decide
  exact ⟨hr,Nat.add_right_cancel (dim.trans balance.symm)⟩

theorem donor_surplus (w:Node → K) :
    Vv A bo8 w + margin ≤ Fintype.card (apU A bo8):=by
  have rank:Vv A bo8 w ≤ n * 0x62703852f02:=
    full_prefix_rank donor_shape donor_width donor_accounting.1 w
  exact (Nat.add_le_add_right rank margin).trans_eq donor_accounting.2.symm

theorem donor_dimension (w:Node → K) :
    margin ≤ Module.finrank K (rows w lastCut):=by
  have dim:=qmRQvQa.matrix_dimension A bo8 donor_shape (by decide) (by decide) w
    (rows w lastCut) (fun _ hb ht hl =>
      mem_rows.mpr ⟨hb,Nat.le_sub_one_of_lt ht,hl⟩)
  exact Nat.le_of_add_le_add_left ((donor_surplus w).trans dim)

end Rank

/-- Commonness is tested simultaneously across the entire filtration. -/
def Common (w:Node → K) (G:Equation):Prop:=
  ∀ T ≤ lastCut,∀ R ∈ rows w T,G ^ orderAt T ∣ R

section Capacity
open Finset

private theorem layer_le (a:Jn) (l:ℕ):layerBound a l ≤ layerCost a l:=by
  unfold layerBound layerCost
  split
  · exact qfaXGOd.proof _
  · exact le_rfl

/-- Each weight quotient injects into the symbol box left after division.
Each positive order occurs at most 48564 times. -/
theorem common_capacity {w:Node → K} {G:Equation} (hg:G ≠ 0)
    (hb:0 < (caps G).B) (hc:Common w G):mass ≤ Gq (caps G):=by
  have bound:margin ≤ step * Gq (caps G):=by
    refine (donor_dimension w).trans ?_
    refine (qmRQvQa.telescope w lastCut (fun T => layerBound (caps G) (orderAt T)) ?_).trans ?_
    · intro T ht
      rw [layerBound,← qmRQvQa.caps_pow G hg]
      exact qmRQvQa.S6 w T _ (pow_ne_zero _ hg) (hc T ht)
    · refine (sum_le_sum (fun T _ => layer_le (caps G) (orderAt T))).trans ?_
      rw [P5_8_3.cofactor_eq _ hb]
      refine P5_8_3.group_cutoffs lastCut step (donorCaps.B / (caps G).B)
        (by decide) (fun i => layerCost (caps G) (i + 1)) ?_
      intro i hi
      exact ite_eq_right (fun h => (Nat.not_succ_le_self i)
        (((Nat.le_div_iff_mul_le hb).mpr h.1).trans hi))
  exact mass_of_margin bound

end Capacity

section Exclusions
open P5_8_6 (capRow cofactor_index dNb emptySum extendSum)

/- Gq decreases in all caps. For each index from 2 through 6 we
   exclude the first total above the frontier. At index 7 any feasible
   total is at least 4. Each block below counts at most 32 powers. -/
private theorem exclude2:Gq ⟨25,2,0⟩ < mass:=by
  rw [cofactor_index 25 2 (by decide)]
  have h:=emptySum (capRow 25 2)
  have h:=extendSum (n:=32) (y:=145154276304) h rfl
  have h:=extendSum (n:=32) (y:=114332949456) h rfl
  have h:=extendSum (n:=32) (y:=86712695760) h rfl
  have h:=extendSum (n:=32) (y:=62142520272) h rfl
  have h:=extendSum (n:=32) (y:=40471428048) h rfl
  have h:=extendSum (n:=32) (y:=21549025969) h rfl
  have h:=extendSum (n:=32) (y:=6265974692) h rfl
  have h:=extendSum (n:=26) (y:=280280104) h rfl
  exact h.le.trans_lt (by decide:476909150605 < mass)

private theorem exclude3:Gq ⟨23,3,0⟩ < mass:=by
  rw [cofactor_index 23 3 (by decide)]
  have h:=emptySum (capRow 23 3)
  have h:=extendSum (n:=32) (y:=143947403848) h rfl
  have h:=extendSum (n:=32) (y:=111717079368) h rfl
  have h:=extendSum (n:=32) (y:=83947581512) h rfl
  have h:=extendSum (n:=32) (y:=60334561096) h rfl
  have h:=extendSum (n:=32) (y:=40573668936) h rfl
  have h:=extendSum (n:=32) (y:=24360555848) h rfl
  have h:=extendSum (n:=32) (y:=11394058138) h rfl
  have h:=extendSum (n:=32) (y:=2370882184) h rfl
  have h:=extendSum (n:=15) (y:=28228760) h rfl
  exact h.le.trans_lt (by decide:478674019690 < mass)

private theorem exclude4:Gq ⟨21,4,0⟩ < mass:=by
  rw [cofactor_index 21 4 (by decide)]
  have h:=emptySum (capRow 21 4)
  have h:=extendSum (n:=32) (y:=142713660016) h rfl
  have h:=extendSum (n:=32) (y:=108911253104) h rfl
  have h:=extendSum (n:=32) (y:=80649914992) h rfl
  have h:=extendSum (n:=32) (y:=57451495024) h rfl
  have h:=extendSum (n:=32) (y:=38837842544) h rfl
  have h:=extendSum (n:=32) (y:=24330806896) h rfl
  have h:=extendSum (n:=32) (y:=13452237424) h rfl
  have h:=extendSum (n:=32) (y:=5724035751) h rfl
  have h:=extendSum (n:=32) (y:=1004329925) h rfl
  have h:=extendSum (n:=9) (y:=2822850) h rfl
  exact h.le.trans_lt (by decide:473078398526 < mass)

private theorem exclude5:Gq ⟨18,5,0⟩ < mass:=by
  rw [cofactor_index 18 5 (by decide)]
  have h:=emptySum (capRow 18 5)
  have h:=extendSum (n:=32) (y:=141907435928) h rfl
  have h:=extendSum (n:=32) (y:=107065682584) h rfl
  have h:=extendSum (n:=32) (y:=78439793560) h rfl
  have h:=extendSum (n:=32) (y:=55420284056) h rfl
  have h:=extendSum (n:=32) (y:=37397669272) h rfl
  have h:=extendSum (n:=32) (y:=23762464408) h rfl
  have h:=extendSum (n:=32) (y:=13905184664) h rfl
  have h:=extendSum (n:=32) (y:=7216345240) h rfl
  have h:=extendSum (n:=32) (y:=3086461336) h rfl
  have h:=extendSum (n:=32) (y:=906048152) h rfl
  have h:=extendSum (n:=27) (y:=81417251) h rfl
  exact h.le.trans_lt (by decide:469188786451 < mass)

private theorem exclude6:Gq ⟨12,6,0⟩ < mass:=by
  rw [cofactor_index 12 6 (by decide)]
  have h:=emptySum (capRow 12 6)
  have h:=extendSum (n:=32) (y:=142383978576) h rfl
  have h:=extendSum (n:=32) (y:=108138663504) h rfl
  have h:=extendSum (n:=32) (y:=79700755536) h rfl
  have h:=extendSum (n:=32) (y:=56560646736) h rfl
  have h:=extendSum (n:=32) (y:=38208729168) h rfl
  have h:=extendSum (n:=32) (y:=24135394896) h rfl
  have h:=extendSum (n:=32) (y:=13831035984) h rfl
  have h:=extendSum (n:=32) (y:=6786044496) h rfl
  have h:=extendSum (n:=32) (y:=2490812496) h rfl
  have h:=extendSum (n:=32) (y:=435732048) h rfl
  have h:=extendSum (n:=6) (y:=1794366) h rfl
  exact h.le.trans_lt (by decide:472673587806 < mass)

private theorem exclude7:Gq ⟨4,7,0⟩ < mass:=by
  rw [cofactor_index 4 7 (by decide)]
  have h:=emptySum (capRow 4 7)
  have h:=extendSum (n:=32) (y:=143619529776) h rfl
  have h:=extendSum (n:=32) (y:=110575310896) h rfl
  have h:=extendSum (n:=32) (y:=81930437680) h rfl
  have h:=extendSum (n:=32) (y:=57646374960) h rfl
  have h:=extendSum (n:=32) (y:=37684587568) h rfl
  have h:=extendSum (n:=32) (y:=22006540336) h rfl
  have h:=extendSum (n:=32) (y:=10573698096) h rfl
  have h:=extendSum (n:=32) (y:=3347525680) h rfl
  have h:=extendSum (n:=23) (y:=277310948) h rfl
  exact h.le.trans_lt (by decide:467661315940 < mass)

def maxTotal:ℕ → ℕ
  | 2 => 24
  | 3 => 22
  | 4 => 20
  | 5 => 17
  | 6 => 11
  | _ => 0

private theorem reject {a:Jn} (h:mass ≤ Gq a) {b j:ℕ}
    (hp:0 < b) (hb:b ≤ a.B) (hj:j ≤ a.J)
    (he:Gq ⟨b,j,0⟩ < mass):False:=
  (not_le_of_gt he) (h.trans
    (dNb (a:= ⟨b,j,0⟩) hp hb hj (Nat.zero_le a.C)))

theorem allocation {a:Jn} (h:mass ≤ Gq a) (ht:0 < a.C)
    (htb:a.C ≤ a.B) (htj:2 * a.C ≤ a.J) (hj:a.J ≤ a.B + a.C) :
    2 ≤ a.J ∧ a.J ≤ 6 ∧ a.B ≤ maxTotal a.J:=by
  have lo:2 ≤ a.J:=by omega
  have hi:a.J ≤ 6:=by
    by_contra! h7
    exact reject h (by decide:0 < 4) (by omega) (show 7 ≤ a.J by omega) exclude7
  refine ⟨lo,hi,?_⟩
  have he:Gq ⟨maxTotal a.J + 1,a.J,0⟩ < mass:=by
    generalize a.J = j at lo hi ⊢
    interval_cases j
    · exact exclude2
    · exact exclude3
    · exact exclude4
    · exact exclude5
    · exact exclude6
  by_contra! hb
  exact reject h (Nat.succ_pos (maxTotal a.J)) hb le_rfl he

theorem common_bounds {w:Node → K} {G:Equation} (hg:G ≠ 0)
    (ht:0 < (caps G).C) (hc:Common w G) :
    2 ≤ (caps G).J ∧ (caps G).J ≤ 6 ∧ (caps G).B ≤ maxTotal (caps G).J:=by
  have h:=P5_8_3.actual_caps (apQ.initial G)
  rw [P5_8_3.initial_caps] at h
  exact allocation (common_capacity hg (ht.trans_le h.1) hc) ht h.1 h.2.1 h.2.2

end Exclusions

section Contact
open Polynomial ReedSolomon.HiddenDerivative gR
open aR (ao embed extend af jet Z8 wU)
open qC8CERb (coeffForm specialize Yw shift_jetDerivative coeff_iterate_zero atJet_eq_const)

theorem order_budget {T j:ℕ} (ht:T ≤ lastCut) (hj:j < orderAt T) :
    T + step * j ≤ lastCut:=by
  have hm:= (Nat.le_div_iff_mul_le (by decide:0 < step)).mp
    (Nat.le_of_lt_succ (show j < (lastCut - T) / step + 1 from hj))
  rw [Nat.mul_comm step j]
  omega

/-- The coefficient of a perturbation of order j may spend j additional
copies of the difference between the locator-plus-quadratic and N. -/
private def Budget (F:Polynomial (Polynomial ao)) (b:ℕ):Prop:=
  ∀ j,(F.coeff j).natDegree ≤ b + step * j

private theorem budget_const (c:Polynomial ao) :
    Budget (Polynomial.C c) c.natDegree:=by
  intro j
  by_cases hj:j = 0 <;> simp [coeff_C,hj]

private theorem budget_mul {F G:Polynomial (Polynomial ao)} {a b:ℕ}
    (hf:Budget F a) (hg:Budget G b):Budget (F * G) (a + b):=by
  intro j
  rw [Polynomial.coeff_mul]
  apply natDegree_sum_le_of_forall_le
  intro ij hij
  refine natDegree_mul_le.trans ((Nat.add_le_add (hf ij.1) (hg ij.2)).trans ?_)
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hij,Nat.mul_add]
  omega

private theorem budget_pow {F:Polynomial (Polynomial ao)} {a:ℕ}
    (hf:Budget F a) (m:ℕ):Budget (F ^ m) (a * m):=by
  induction m with
  | zero => simpa using budget_const (1:Polynomial ao)
  | succ m ih =>
    rw [pow_succ,Nat.mul_succ]
    exact budget_mul ih hf

private theorem budget_product (s:Finset (Fin 3)) (F:Fin 3 → Polynomial (Polynomial ao))
    (b:Fin 3 → ℕ) (h: ∀ i,Budget (F i) (b i)) :
    Budget (∏ i ∈ s,F i) (∑ i ∈ s,b i):=by
  induction s using Finset.induction_on with
  | empty => simpa using budget_const (1:Polynomial ao)
  | insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi]
    exact budget_mul (h i) ih

private abbrev wt (i:Fin 3):ℕ:=N - i.val

private theorem line_degree (P:af 3) (S U:Polynomial ao) (T:ℕ)
    (hp: ∀ e ∈ P.support,(P.coeff e).natDegree + e.sum (fun i r => wt i * r) ≤ T)
    (hs:S.natDegree ≤ N) (hu:U.natDegree ≤ A + 2) (j:ℕ) :
    ((anj.line P S U).coeff j).natDegree ≤ T + step * j:=by
  let F (i:Fin 3):=Polynomial.C (jet S i) + Polynomial.C (jet U i) * Polynomial.X
  have hf (i:Fin 3):Budget (F i) (wt i):=by
    have h0: (jet S i).natDegree ≤ wt i:=
      (natDegree_hasseDeriv_le S i.val).trans (Nat.sub_le_sub_right hs _)
    have h1: (jet U i).natDegree ≤ wt i + step:=by
      refine (natDegree_hasseDeriv_le U i.val).trans ((Nat.sub_le_sub_right hu _).trans ?_)
      have:=i.isLt
      change 179635 - i.val ≤ (131071 - i.val) + 48564
      omega
    intro r
    dsimp only [F]
    rw [Polynomial.coeff_add,Polynomial.coeff_C,Polynomial.coeff_C_mul_X]
    by_cases hr:r = 0
    · simpa [hr] using h0
    · by_cases hr' :r = 1
      · simpa [hr'] using h1
      · simp [hr,hr']
  unfold anj.line
  rw [MvPolynomial.eval₂_eq,Polynomial.finsetSum_coeff]
  apply natDegree_sum_le_of_forall_le
  intro m hm
  have h:=budget_mul (budget_const (P.coeff m))
    (budget_product m.support (fun i => F i ^ m i) (fun i => wt i * m i)
      (fun i => budget_pow (hf i) (m i))) j
  exact h.trans (Nat.add_le_add_right (hp m hm) _)

/-- Translated order in *all* three jets. The set of A hits is selected
for each close polynomial separately, before varying the quadratic. -/
theorem donor_order {w:Node → K} {T:ℕ} {R:Equation}
    (hr:R ∈ rows w T) (ht:T ≤ lastCut)
    {f:Polynomial K} (hf:f ∈ close A w) :
    wU (coeffForm (MvPolynomial.map embed R)) (extend f) (orderAt T):=by
  classical
  let P:=coeffForm (MvPolynomial.map embed R)
  let S:=extend f
  have hs:S.natDegree ≤ N:=by
    apply Polynomial.natDegree_map_le.trans
    by_cases hz:f = 0
    · simp [hz]
    · exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt hz).2 hf.1)
  obtain ⟨s,hsub,ha⟩:=Finset.exists_subset_card_eq hf.2
  let x (i:Node):ao:=embed (node i)
  let L:=mL x s
  apply anj.bfX P S L (S8 x s).ne_zero
  intro V hv j hj
  have hu: (L * V).natDegree ≤ A + 2:=by
    apply natDegree_mul_le.trans
    change (mL x s).natDegree + V.natDegree ≤ A + 2
    rw [ZQ,ha]
    exact Nat.add_le_add_left hv _
  have hd: ((anj.line P S (L * V)).coeff j).natDegree < bo8.m * s.card:=by
    rw [ha]
    exact ((line_degree P S _ T (Yw hr) hs hu j).trans (order_budget ht hj)).trans_lt
      (by decide:lastCut < bo8.m * A)
  have hx:Function.Injective x:= (RingHom.injective embed).comp node.injective
  apply bzr.cX8 _ s x hx bo8.m _ j hd
  intro i hi c
  have hit:= (Finset.mem_filter.mp (hsub hi)).2
  have hag: (S + c • (L * V)).eval (x i) = embed (w i):=by
    have hl:L.eval (x i) = 0:=arK x s i hi
    rw [eval_add,eval_smul,eval_mul,hl,zero_mul,smul_zero,add_zero]
    change (f.map embed).eval (embed (node i)) = _
    rw [eval_map,eval₂_hom,hit]
  have hc:= (mem_rows.mp hr).2.2 i
  rw [anj.bdm,specialize]
  exact X_sub_C_pow_dvd_differentialSpecialization_of_contact _ _ _ _ hag
    (hc.map embed _ _ _ _)

theorem donor_root {w:Node → K} {T:ℕ} {R:Equation}
    (hr:R ∈ rows w T) (ht:T ≤ lastCut) (i:Fin 3) {r:ℕ}
    (hlt:r < orderAt T) {f:Polynomial K} (hf:f ∈ close A w) :
    differentialSpecialization (jetDerivative R i r) f = 0:=by
  have ho:=donor_order hr ht hf
  apply Polynomial.map_injective embed (RingHom.injective embed)
  rw [map_differentialSpecialization,Polynomial.map_zero,← specialize,atJet_eq_const,
    shift_jetDerivative]
  refine coeff_iterate_zero i (Z8 (coeffForm (MvPolynomial.map embed R)) (extend f))
    (D:=orderAt T) ?_ r 0 (by simpa using hlt)
  intro e he
  by_contra hne
  exact (not_le_of_gt he) (ho e (MvPolynomial.mem_support_iff.mpr hne))

end Contact

section Factors
open MvPolynomial

/-- An irreducible depending on the last jet has no nonunit factor in
the smaller polynomial ring (the content with respect to that jet). -/
theorem primitive_top {G D:Equation} (hg:Irreducible G)
    (ht:0 < (caps G).C) (hd:D ∣ G) (hz: (caps D).C = 0):IsUnit D:=by
  have hn:=ne_zero_of_dvd_ne_zero hg.ne_zero hd
  obtain ⟨U,he⟩:=hd
  rcases hg.isUnit_or_isUnit he with hu | hu
  · exact hu
  · have hgd:G ∣ D:=
      hu.dvd_mul_left.mp (show G ∣ U * D from ⟨1,by rw [mul_comm U D,← he,mul_one]⟩)
    exact False.elim ((not_le_of_gt ht) ((P5_8_3.caps_dvd hgd hn).2.2.trans_eq hz))

private theorem separant_proper {G:Equation} {i:Fin 3}
    (hg:G ≠ 0) (hi:0 < jetDegree G i) (hchar:jetDegree G i < ringChar K) :
    ¬ G ∣ separant G i:=by
  have hn:=separant_ne_zero G i
    (jetDegreeCastsNeZero_of_ringChar (Or.inr hchar) _ hi le_rfl)
  have h:=jetDegree_separant_le_sub_one G i
  rintro ⟨Q,he⟩
  have hq:Q ≠ 0:=fun hz => hn (by rw [he,hz,mul_zero])
  unfold jetDegree at h hi
  rw [he,degreeOf_mul_eq hg hq] at h
  omega

/-- At exact valuation v the v-th jet partial is nonzero mod G.
Peeling one power at a time only needs the unit v in the coefficient field. -/
theorem derivative_at_valuation (i:Fin 3) {G:Equation} (hg:Prime G)
    (hs: ¬ G ∣ separant G i) (v:ℕ) (hv:v < ringChar K)
    {Q:Equation} (hq: ¬ G ∣ Q) :
    ¬ G ∣ jetDerivative (G ^ v * Q) i v:=by
  induction v generalizing Q with
  | zero => simpa only [pow_zero,one_mul,jetDerivative_zero] using hq
  | succ v ih =>
    let B:= ((v + 1:ℕ):Equation) * (separant G i * Q) + G * separant Q i
    have he:separant (G ^ (v + 1) * Q) i = G ^ v * B:=by
      rw [separant,pderiv_mul,pderiv_pow,Nat.add_sub_cancel,pow_succ G v]
      dsimp only [B,separant]
      ring
    have hu:IsUnit ((v + 1:ℕ):Equation):=by
      rw [← map_natCast (C:K →+* Equation)]
      exact (isUnit_iff_ne_zero.mpr
        (natCast_ne_zero_of_ringChar_eq_zero_or_lt (Or.inr hv) (Nat.succ_pos _) le_rfl)).map C
    have hb: ¬ G ∣ B:=by
      intro hd
      have h:= (dvd_add_left (dvd_mul_right G (separant Q i))).mp hd
      exact (hg.dvd_or_dvd (hu.dvd_mul_left.mp h)).elim hs hq
    rw [jetDerivative_eq_iterate,Function.iterate_succ_apply]
    change ¬ G ∣ jetDerivative (separant (G ^ (v + 1) * Q) i) i v
    rw [he]
    exact ih (Nat.lt_of_succ_lt hv) hb

/-- One axis suffices. If G divides a nonzero donor row, its last-jet
degree is already below the characteristic, regardless of its source. -/
theorem power_of_partials {G R:Equation} (hg:Irreducible G)
    (hz:0 < (caps G).C) (hr:R ∈ nativeBand donorCaps)
    {l:ℕ} (hl:l < ringChar K)
    (h: ∀ r < l,G ∣ jetDerivative R (Fin.last 2) r):G ^ l ∣ R:=by
  by_cases hn:R = 0
  · rw [hn]
    exact dvd_zero _
  induction l with
  | zero => rw [pow_zero]; exact one_dvd _
  | succ l ih =>
    have hgr:G ∣ R:=by simpa only [jetDerivative_zero] using h 0 (Nat.succ_pos _)
    have hchar:jetDegree G (Fin.last 2) < ringChar K:=by
      rw [ringChar.eq K p]
      exact (P5_8_3.caps_dvd hgr hn).2.2.trans_lt
        ((mem_nativeBand.mp hr).2.2.trans_lt (by decide))
    have hs:=separant_proper (i:=Fin.last 2) hg.ne_zero hz hchar
    obtain ⟨Q,he⟩:=ih (Nat.lt_of_succ_lt hl) (fun r hrl => h r (Nat.lt_succ_of_lt hrl))
    have hd:G ∣ Q:=by
      by_contra hq
      apply derivative_at_valuation (Fin.last 2) hg.prime hs l (Nat.lt_of_succ_lt hl) hq
      rw [← he]
      exact h l (Nat.lt_succ_self l)
    obtain ⟨U,hu⟩:=hd
    exact ⟨U,by rw [he,hu,pow_succ,mul_assoc]⟩

theorem order_small (T:ℕ):orderAt T < ringChar K:=by
  rw [ringChar.eq K p,orderAt,lastCut_eq,step_eq]
  change (826311799 - T) / 48564 + 1 < 2130706433
  omega

/-- A noncommon irreducible gets a proper donor cut *on the whole list*.
The cut is one actual paid partial of one row. -/
theorem noncommon_partial {w:Node → K} {G:Equation} (hg:Irreducible G)
    (hz:0 < (caps G).C) (hc: ¬ Common w G) :
    ∃ (T:ℕ) (R:Equation) (r:ℕ),T ≤ lastCut ∧ R ∈ rows w T ∧ r < orderAt T ∧
      ¬ G ∣ jetDerivative R (Fin.last 2) r:=by
  by_contra h
  apply hc
  intro T ht R hr
  apply power_of_partials hg hz (mem_rows.mp hr).1 (order_small T)
  intro r hlt
  by_contra hd
  exact h ⟨T,R,r,ht,hr,hlt,hd⟩

theorem noncommon_cut {w:Node → K} {G:Equation} (hg:Irreducible G)
    (hz:0 < (caps G).C) (hc: ¬ Common w G) :
    ∃ P:Equation,P ≠ 0 ∧ P ∈ nativeBand donorCaps ∧ IsRelPrime G P ∧
      ∀ f ∈ close A w,differentialSpecialization P f = 0:=by
  obtain ⟨T,R,r,ht,hr,hlt,hnd⟩:=noncommon_partial hg hz hc
  refine ⟨jetDerivative R (Fin.last 2) r,?_,
    P5_8_3.derivative_band (mem_rows.mp hr).1 _ _,
    hg.isRelPrime_iff_not_dvd.mpr hnd,fun _ hf => donor_root hr ht _ hlt hf⟩
  intro he
  apply hnd
  rw [he]
  exact dvd_zero _

theorem noncommon_initial_cut {w:Node → K} {G:Equation} (hg:Irreducible G)
    (hz:0 < (caps G).C) (hc: ¬ Common w G) :
    ∃ P:i4.BL 2,P ≠ 0 ∧ dM (P5_8_3.jetCaps P) donorCaps ∧
      IsRelPrime (apQ.initial G) P ∧
      ∀ f ∈ close A w,MvPolynomial.eval (apQ.ahT f) P = 0:=by
  obtain ⟨P,hp,hb,hrel,hroot⟩:=noncommon_cut hg hz hc
  refine ⟨apQ.initial P,apQ.b6j hp,?_,q0KdFsb.proof _ _ hrel,?_⟩
  · rw [P5_8_3.initial_caps]
    exact mem_nativeBand.mp hb
  · intro f hf
    rw [apQ.bHS,hroot f hf,map_zero]

end Factors

section Aggregate
open Finset MvPolynomial UniqueFactorizationMonoid

def total (S:Finset Equation):= ∑ G ∈ S,(caps G).B
def index (S:Finset Equation):= ∑ G ∈ S,(caps G).J

/-- The power of the squarefree product divides each row, even though
individual noncommon factors may use different rows as witnesses. -/
theorem common_product {w:Node → K} {S:Finset Equation}
    (hirr: ∀ G ∈ S,Irreducible G)
    (hdist: ∀ G ∈ S,∀ H ∈ S,G ≠ H → ¬ G ∣ H)
    (hc: ∀ G ∈ S,Common w G):Common w (∏ G ∈ S,G):=by
  intro T ht R hr
  rw [← Finset.prod_pow]
  apply Finset.prod_dvd_of_isRelPrime
  · intro G hg H hh hne
    exact ((hirr G hg).isRelPrime_iff_not_dvd.mpr (hdist G hg H hh hne)).pow
  · exact fun G hg => hc G hg T ht R hr

theorem common_sum_bounds {w:Node → K} {S:Finset Equation} (hs:S.Nonempty)
    (hirr: ∀ G ∈ S,Irreducible G)
    (hdist: ∀ G ∈ S,∀ H ∈ S,G ≠ H → ¬ G ∣ H)
    (htop: ∀ G ∈ S,0 < (caps G).C)
    (hc: ∀ G ∈ S,Common w G) :
    2 ≤ index S ∧ index S ≤ 6 ∧ total S ≤ maxTotal (index S):=by
  let D:= ∏ G ∈ S,G
  have hn (G:Equation) (hg:G ∈ S):G ≠ 0:= (hirr G hg).ne_zero
  have hd:D ≠ 0:=prod_ne_zero_iff.mpr hn
  obtain ⟨G,hg⟩:=hs
  have hdv:G ∣ D:=dvd_prod_of_mem id hg
  have hz:= (htop G hg).trans_le (P5_8_3.caps_dvd hdv hd).2.2
  have hb: (caps D).B = total S:=weightedTotalDegree_prod jetDegreeWeight S id hn
  have hj: (caps D).J = index S:=weightedTotalDegree_prod i4.indexWeight S id hn
  have h:=common_bounds hd hz (common_product hirr hdist hc)
  rwa [hb,hj] at h

/-- S contains all distinct irreducibles of a nonzero point equation Q.
C contains exactly the common members that involve the last jet. -/
structure FactorCover (w:Node → K) (Q:Equation) (S C:Finset Equation):Prop where
  irreducible: ∀ G ∈ S,Irreducible G
  distinct: ∀ G ∈ S,∀ H ∈ S,G ≠ H → ¬ G ∣ H
  divides: (∏ G ∈ S,G) ∣ Q
  total_le:total S ≤ (caps Q).B
  index_le:index S ≤ (caps Q).J
  covers: ∀ f:Polynomial K,differentialSpecialization Q f = 0 →
    ∃ G ∈ S,differentialSpecialization G f = 0
  primitive: ∀ G ∈ S,0 < (caps G).C →
    ∀ D:Equation,D ∣ G → (caps D).C = 0 → IsUnit D
  membership: ∀ G,G ∈ C ↔ G ∈ S ∧ 0 < (caps G).C ∧ Common w G
  joint:Common w (∏ G ∈ C,G)
  budget:C.Nonempty → 2 ≤ index C ∧ index C ≤ 6 ∧ total C ≤ maxTotal (index C)
  cuts: ∀ G ∈ S,0 < (caps G).C → G ∉ C →
    ∃ P:Equation,P ≠ 0 ∧ P ∈ nativeBand donorCaps ∧ IsRelPrime G P ∧
      ∀ f ∈ close A w,differentialSpecialization P f = 0

theorem donor_transfer (w:Node → K) {Q:Equation} (hq:Q ≠ 0) :
    ∃ S C,FactorCover w Q S C:=by
  classical
  let _:StrongNormalizationMonoid Equation:=UniqueFactorizationMonoid.strongNormalizationMonoid
  let fs:=normalizedFactors Q
  let S:=fs.toFinset
  let C:=S.filter (fun G => 0 < (caps G).C ∧ Common w G)
  have hm (G) (hg:G ∈ S):G ∈ fs:=Multiset.mem_toFinset.mp hg
  have hi (G) (hg:G ∈ S):Irreducible G:=irreducible_of_normalized_factor G (hm G hg)
  have hd (G) (hg:G ∈ S) (H) (hh:H ∈ S) (hne:G ≠ H): ¬ G ∣ H:=
    fun h => hne (normalizedFactors_eq_of_dvd Q G (hm G hg) H (hm H hh) h)
  have hprod: (∏ G ∈ S,G) ∣ Q:=
    (Multiset.toFinset_prod_dvd_prod fs).trans (prod_normalizedFactors hq).dvd
  have hmem (G):G ∈ C ↔ G ∈ S ∧ 0 < (caps G).C ∧ Common w G:=mem_filter
  have hci (G) (hg:G ∈ C):=hi G ((hmem G).mp hg).1
  have hcd (G) (hg:G ∈ C) (H) (hh:H ∈ C):=
    hd G ((hmem G).mp hg).1 H ((hmem H).mp hh).1
  have hct (G) (hg:G ∈ C):= ((hmem G).mp hg).2.1
  have hcc (G) (hg:G ∈ C):= ((hmem G).mp hg).2.2
  refine ⟨S,C,hi,hd,hprod,
    sum_weightedTotalDegree_le_of_prod_dvd jetDegreeWeight S id hq hprod,
    sum_weightedTotalDegree_le_of_prod_dvd i4.indexWeight S id hq hprod,?_,
    fun G hg ht _ hgd hz => primitive_top (hi G hg) ht hgd hz,hmem,
    common_product hci hcd hcc,fun hs => common_sum_bounds hs hci hcd hct hcc,?_⟩
  · intro f hf
    let ψ:= (differentialSpecializationHom (d:=2) f).toRingHom
    change ψ Q = 0 at hf
    have h:=map_dvd ψ (prod_normalizedFactors hq).symm.dvd
    change ψ Q ∣ ψ fs.prod at h
    rw [hf,zero_dvd_iff,map_multiset_prod,Multiset.prod_eq_zero_iff,Multiset.mem_map] at h
    obtain ⟨G,hg,he⟩:=h
    exact ⟨G,Multiset.mem_toFinset.mpr hg,he⟩
  · intro G hg ht hnc
    exact noncommon_cut (hi G hg) ht (fun hc => hnc ((hmem G).mpr ⟨hg,ht,hc⟩))

/-- Interface to the donor-only order-127 construction. Only the point
equation and its actual caps/roots are needed from that construction. -/
theorem scalar_factor_cover {w:Node → K} {Q:Equation} (hq:Q ≠ 0)
    (hb: (caps Q).B ≤ 147) (hj: (caps Q).J ≤ 46)
    (hroot: ∀ f ∈ close A w,differentialSpecialization Q f = 0) :
    ∃ S C,FactorCover w Q S C ∧ total S ≤ 147 ∧ index S ≤ 46 ∧
      ∀ f ∈ close A w,∃ G ∈ S,differentialSpecialization G f = 0:=by
  obtain ⟨S,C,h⟩:=donor_transfer w hq
  exact ⟨S,C,h,h.total_le.trans hb,h.index_le.trans hj,
    fun f hf => h.covers f (hroot f hf)⟩

end Aggregate

section Symbols
open Module Finset MvPolynomial ReedSolomon.HiddenDerivative
open i4 (FX)

/-- Keep the coefficients of exactly one weight. Working on the full
exponent type keeps the physical degree explicit. -/
private abbrev PhysicalWeight:=differentialWeight (d:=2) N
private abbrev Boundary (T:ℕ):=
  {u:JetVariable 2 →₀ ℕ // u.weight PhysicalWeight = T}

private def symbol (w:Node → K) (T:ℕ) :
    rows w T →ₗ[K] (Boundary T → K) where
  toFun R u:=R.val.coeff u.val
  map_add' R S:=by
    funext u
    change (R.val + S.val).coeff u.val = R.val.coeff u.val + S.val.coeff u.val
    rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
  map_smul' c R:=by
    funext u
    change (c • R.val).coeff u.val = c • R.val.coeff u.val
    rw [MvPolynomial.coeff_smul]

private def symbolDim (w:Node → K) (T:ℕ):ℕ:=
  Module.finrank K (symbol w T).range

private theorem lower_weight {w:Node → K} {T:ℕ} (R:rows w T)
    (h:symbol w T R = 0) :
    ∀ u ∈ R.val.support,u.weight PhysicalWeight < T:=by
  intro u hu
  have hle:= (le_weightedTotalDegree PhysicalWeight hu).trans (mem_rows.mp R.property).2.1
  exact lt_of_le_of_ne hle (fun he =>
    (mem_support_iff.mp hu) (congrFun h ⟨u,he⟩))

private theorem rank_by_symbols (w:Node → K) (T:ℕ) :
    Module.finrank K (rows w T) ≤ ∑ t ∈ range (T + 1),symbolDim w t:=by
  induction T with
  | zero =>
    have hk: (symbol w 0).ker = ⊥ :=by
      apply LinearMap.ker_eq_bot'.mpr
      intro R he
      apply Subtype.ext
      change R.val = 0
      by_contra hn
      obtain ⟨u,hu⟩:=support_nonempty.mpr hn
      exact Nat.not_lt_zero _ (lower_weight R he u hu)
    have hr:= (symbol w 0).finrank_range_add_finrank_ker
    rw [hk,finrank_bot,Nat.add_zero] at hr
    simpa only [Nat.zero_add,sum_range_one,symbolDim] using hr.ge
  | succ t ih =>
    have hmem (R: (symbol w (t + 1)).ker):R.val.val ∈ rows w t:=by
      have h:=lower_weight R.val (LinearMap.mem_ker.mp R.property)
      obtain ⟨hb,_,hl⟩:=mem_rows.mp R.val.property
      exact mem_rows.mpr ⟨hb,Finset.sup_le (fun u hu => Nat.le_of_lt_succ (h u hu)),hl⟩
    let inc: (symbol w (t + 1)).ker →ₗ[K] rows w t:=
      ((rows w (t + 1)).subtype.comp (symbol w (t + 1)).ker.subtype).codRestrict _ hmem
    have hinj:Function.Injective inc:=by
      intro R S h
      have he:=congrArg (fun v:rows w t => v.val) h
      exact Subtype.ext (Subtype.ext he)
    have hk:=LinearMap.finrank_le_finrank_of_injective hinj
    rw [sum_range_succ,← (symbol w (t + 1)).finrank_range_add_finrank_ker,Nat.add_comm]
    exact Nat.add_le_add_right (hk.trans ih) _

/-- Over K(X) the physical variable is a coefficient. -/
abbrev rowView:=MvPolynomial.optionEquivRight K (Fin 3)
def genericRow (R:Equation):MvPolynomial (Fin 3) FX:=
  MvPolynomial.map (algebraMap (Polynomial K) FX) (rowView R)

private theorem physical_split (u:JetVariable 2 →₀ ℕ) :
    u.weight PhysicalWeight = u none + u.some.weight (fun i => N - i.val):=by
  have hw:PhysicalWeight = fun v => v.elim 1 (fun i => N - i.val):=by
    funext v
    cases v <;> rfl
  calc
    _ = (u.some.optionElim (u none)).weight PhysicalWeight:=by rw [Finsupp.optionElim_some]
    _ = _:=by rw [hw,Finsupp.weight_optionElim,one_mul]

private theorem coeff_height {w:Node → K} {T:ℕ} (R:rows w T) (u:Boundary T) :
    ((rowView R.val).coeff u.val.some).natDegree ≤ u.val none:=by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro x hx
  rw [rowView,optionEquivRight_coeff_coeff]
  by_contra hn
  have hm:u.val.some.optionElim x ∈ R.val.support:=mem_support_iff.mpr hn
  have h:= (le_weightedTotalDegree PhysicalWeight hm).trans (mem_rows.mp R.property).2.1
  have hu:=u.property
  rw [physical_split] at hu h
  rw [Finsupp.some_optionElim,Finsupp.optionElim_apply_none] at h
  change x + u.val.some.weight (fun i => N - i.val) ≤ T at h
  omega

private theorem top_coeff_mul {a b:Polynomial K} {m n:ℕ}
    (ha:a.natDegree ≤ m) (hb:b.natDegree ≤ n) :
    (a * b).coeff (m + n) = a.coeff m * b.coeff n:=by
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_single_of_mem (m,n)
    (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl) ?_
  · intro ij hij hne
    obtain ⟨i,j⟩:=ij
    have hh:i + j = m + n:=Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    change a.coeff i * b.coeff j = 0
    by_cases hi:m < i
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (ha.trans_lt hi),zero_mul]
    have hj:n < j:=by
      by_contra! hn
      exact hne (Prod.ext (by dsimp; omega) (by dsimp; omega))
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hb.trans_lt hj),mul_zero]

private theorem top_identity {w:Node → K} {T:ℕ} (R:rows w T) (u:Boundary T)
    {a:Polynomial K} {m:ℕ} (ha:a.natDegree ≤ m) :
    (a * (rowView R.val).coeff u.val.some).coeff (m + u.val none) =
      a.coeff m * symbol w T R u:=by
  change _ = a.coeff m * R.val.coeff u.val
  rw [top_coeff_mul ha (coeff_height R u),rowView,optionEquivRight_coeff_coeff,
    Finsupp.optionElim_some]

/-- A dependence over K(X) clears to a nontrivial polynomial relation.
Its coefficients at the largest physical degree give an actual relation
of symbols because all rows have the same weight cutoff. -/
private theorem independent_generic {w:Node → K} {T r:ℕ}
    (e:Fin r → rows w T) (hi:LinearIndependent K (fun i => symbol w T (e i))) :
    LinearIndependent FX (fun i => genericRow (e i).val):=by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  by_contra hn
  let ι:=algebraMap (Polynomial K) FX
  obtain ⟨b,hb⟩:=
    IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (Polynomial K)) c
  choose a ha using hb
  have hclear (j:Fin r):ι (a j) = ι (b:Polynomial K) * c j:=by
    simpa only [Algebra.smul_def] using ha j
  have hinj:Function.Injective ι:=IsFractionRing.injective (Polynomial K) FX
  have hai:a i ≠ 0:=by
    intro he
    have hz:=hclear i
    rw [he,map_zero] at hz
    exact hn ((mul_eq_zero.mp hz.symm).resolve_left
      ((map_ne_zero_iff ι hinj).mpr (nonZeroDivisors.coe_ne_zero b)))
  have hrel (u:Fin 3 →₀ ℕ) :
      ∑ j,a j * (rowView (e j).val).coeff u = 0:=by
    have hs:=congrArg (fun P:MvPolynomial (Fin 3) FX => P.coeff u) hc
    change (∑ j,c j • genericRow (e j).val).coeff u = (0:MvPolynomial (Fin 3) FX).coeff u at hs
    simp only [genericRow,MvPolynomial.coeff_sum,MvPolynomial.coeff_smul,smul_eq_mul,
      MvPolynomial.coeff_map,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply] at hs
    apply hinj
    rw [map_sum,map_zero]
    simp only [map_mul,hclear,mul_assoc,← Finset.mul_sum]
    exact (congrArg (fun z => ι (b:Polynomial K) * z) hs).trans (mul_zero _)
  let S:=univ.filter (fun j => a j ≠ 0)
  obtain ⟨j,hj,hmax⟩:=exists_max_image S (fun j => (a j).natDegree)
    ⟨i,mem_filter.mpr ⟨mem_univ _,hai⟩⟩
  let m:= (a j).natDegree
  have hdeg (k:Fin r): (a k).natDegree ≤ m:=by
    by_cases hk:a k = 0
    · simp [hk]
    · exact hmax k (mem_filter.mpr ⟨mem_univ _,hk⟩)
  have htop: (∑ k,(a k).coeff m • symbol w T (e k)) = 0:=by
    funext u
    have hs:=congrArg (fun f:Polynomial K => f.coeff (m + u.val none)) (hrel u.val.some)
    rw [Polynomial.finsetSum_coeff,Polynomial.coeff_zero] at hs
    simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul]
    exact (Finset.sum_congr rfl (fun k _ => (top_identity (e k) u (hdeg k)).symm)).trans hs
  have hz:=Fintype.linearIndependent_iff.mp hi (fun k => (a k).coeff m) htop j
  exact Polynomial.leadingCoeff_ne_zero.mpr (mem_filter.mp hj).2 hz

private theorem lift_symbols (w:Node → K) (T:ℕ) :
    ∃ R:Fin (symbolDim w T) → Equation,(∀ i,R i ∈ rows w T) ∧
      LinearIndependent FX (fun i => genericRow (R i)):=by
  let b:=Module.finBasis K (symbol w T).range
  choose e he using fun i:Fin (symbolDim w T) => LinearMap.mem_range.mp (b i).property
  refine ⟨fun i => (e i).val,fun i => (e i).property,independent_generic e ?_⟩
  have h:LinearIndependent K (fun i => (b i).val):=
    b.linearIndependent.map' (symbol w T).range.subtype
      (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have eq: (fun i => symbol w T (e i)) = fun i => (b i).val:=funext he
  rwa [eq]

end Symbols

section Layers
open i4 (FX)

/-- On the range of actual layers the subtraction in the cutoff loses
no information. The upper endpoint still has the required order. -/
theorem layer_cut_iff {i T:ℕ} (hi:i < orderAt 0) :
    T ≤ lastCut - i * step ↔ T ≤ lastCut ∧ i < orderAt T:=by
  constructor
  · intro hcut
    have ht:=hcut.trans (Nat.sub_le _ _)
    refine ⟨ht,?_⟩
    rw [orderAt,step_eq] at hi ⊢
    rw [step_eq] at hcut
    omega
  · rintro ⟨ht,ho⟩
    have h:=order_budget ht ho
    rw [Nat.mul_comm step i] at h
    omega

theorem order127_cut (T:ℕ) :
    T ≤ lastCut ∧ 127 ≤ orderAt T ↔ T ≤ 820192735:=
  (layer_cut_iff (i:=126) (T:=T) (by decide)).symm

theorem last_layer_cut (T:ℕ) :
    T ≤ lastCut ∧ 17015 ≤ orderAt T ↔ T ≤ 43903:=
  (layer_cut_iff (i:=17014) (T:=T) (by decide)).symm

/-- Layer i has order at least i+1. Keep the largest single symbol rank
among compatible cutoffs. This avoids any disjointness assumption about
the spans at different weights. -/
def layerDim (w:Node → K) (i:ℕ):ℕ:=
  if i < orderAt 0 then
    (Finset.range (lastCut - i * step + 1)).sup (symbolDim w)
  else 0

private theorem layer_dominates (w:Node → K) (T:ℕ) (ht:T ≤ lastCut) :
    symbolDim w T ≤ layerDim w ((lastCut - T) / step):=by
  have hi: (lastCut - T) / step < orderAt 0:=by
    rw [orderAt,step_eq]
    omega
  rw [layerDim,ite_eq_left hi]
  apply Finset.le_sup (f:=symbolDim w)
  apply Finset.mem_range.mpr
  have:=Nat.div_mul_le_self (lastCut - T) step
  omega

theorem donor_mass (w:Node → K) :
    mass ≤ ∑ i ∈ Finset.range (orderAt 0),layerDim w i:=by
  have bound:margin ≤ step * ∑ i ∈ Finset.range (orderAt 0),layerDim w i:=by
    refine ((donor_dimension w).trans (rank_by_symbols w lastCut)).trans ?_
    refine (Finset.sum_le_sum (fun T ht =>
      layer_dominates w T (Nat.le_of_lt_succ (Finset.mem_range.mp ht)))).trans ?_
    exact P5_8_3.group_cutoffs lastCut step (orderAt 0) (by decide) (layerDim w)
      (fun j hj => ite_eq_right (not_lt_of_ge hj))
  exact mass_of_margin bound

theorem donor_layer (w:Node → K) (i:ℕ) (hi:i < orderAt 0) :
    ∃ (T:ℕ) (R:Fin (layerDim w i) → Equation),
      T ≤ lastCut ∧ i < orderAt T ∧ (∀ j,R j ∈ rows w T) ∧
      LinearIndependent FX (fun j => genericRow (R j)) ∧
      ∀ j,dM (caps (R j)) donorCaps ∧ ∀ f ∈ close A w,
        aR.wU (qC8CERb.coeffForm (MvPolynomial.map aR.embed (R j))) (aR.extend f) (i + 1):=by
  let s:=Finset.range (lastCut - i * step + 1)
  have hs:s.Nonempty:= ⟨0,Finset.mem_range.mpr (Nat.succ_pos _)⟩
  obtain ⟨T,ht,hmax⟩:=Finset.exists_max_image s (symbolDim w) hs
  have he:layerDim w i = symbolDim w T:=by
    rw [layerDim,ite_eq_left hi]
    exact le_antisymm (Finset.sup_le hmax) (Finset.le_sup ht)
  have hcut:T ≤ lastCut - i * step:=Nat.le_of_lt_succ (Finset.mem_range.mp ht)
  obtain ⟨ht',horder⟩:= (layer_cut_iff hi).mp hcut
  rw [he]
  obtain ⟨R,hr,hli⟩:=lift_symbols w T
  refine ⟨T,R,ht',horder,hr,hli,?_⟩
  intro j
  refine ⟨mem_nativeBand.mp (mem_rows.mp (hr j)).1,?_⟩
  intro f hf m hm
  exact (Nat.succ_le_of_lt horder).trans (donor_order (hr j) ht' hf m hm)

end Layers

section RationalJets
open i4 (FX)
open MvPolynomial

abbrev Jets:=MvPolynomial (Fin 3) FX
abbrev incl:=algebraMap (Polynomial K) FX

def exponents (a:Jn):Set (Fin 3 →₀ ℕ):=
  {u | u.degree ≤ a.B ∧ u.weight Fin.val ≤ a.J ∧ u (Fin.last 2) ≤ a.C}

theorem finite_exponents (a:Jn): (exponents a).Finite:=
  (Finsupp.finite_of_degree_le a.B).subset (fun _ h => h.1)

def box (a:Jn):Submodule FX Jets:=restrictSupport FX (exponents a)

instance finiteBox (a:Jn):Module.Finite FX (box a):=
  restrictSupport_finite (finite_exponents a)

theorem box_dim (a:Jn):Module.finrank FX (box a) ≤ P5_8.aMt a:=by
  classical
  have he:= (finite_exponents a).coe_toFinset
  have hk:=qfaXGOd.proof a
  change Module.finrank K (restrictSupport K (exponents a)) ≤ P5_8.aMt a at hk
  unfold box
  rw [← he,finrank_restrictSupport_finset] at hk ⊢
  exact hk

theorem generic_support (R:Equation) :
    (genericRow R).support = (apQ.initial R).support:=by
  rw [genericRow,rowView,apQ.b6h,
    support_map_of_injective _ (IsFractionRing.injective (Polynomial K) FX),
    support_map_of_injective _ apQ.bch]

theorem generic_mem_box {R:Equation} {a:Jn} :
    genericRow R ∈ box a ↔ dM (caps R) a:=by
  rw [← P5_8_3.initial_caps R]
  change genericRow R ∈ box a ↔
    (apQ.initial R).totalDegree ≤ a.B ∧ (apQ.initial R).weightedTotalDegree Fin.val ≤ a.J ∧
      (apQ.initial R).degreeOf (Fin.last 2) ≤ a.C
  rw [← aFz.aIz,box,exponents,aFz.GS,mem_restrictSupport_iff,
    mem_restrictSupport_iff,generic_support]

def physicalJet (f:Polynomial K) (i:Fin 3):=Polynomial.hasseDeriv i.val f
def point (f:Polynomial K) (i:Fin 3):=incl (physicalJet f i)

def shift {F:Type} [CommRing F] (x:Fin 3 → F) :
    MvPolynomial (Fin 3) F →+* MvPolynomial (Fin 3) F:=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun i => MvPolynomial.X i + MvPolynomial.C (x i))

private theorem shift_map {F E:Type} [CommRing F] [CommRing E] (φ:F →+* E)
    (x:Fin 3 → F) (P:MvPolynomial (Fin 3) F) :
    shift (φ ∘ x) (MvPolynomial.map φ P) = MvPolynomial.map φ (shift x P):=by
  have h: (shift (φ ∘ x)).comp (MvPolynomial.map φ) =
      (MvPolynomial.map φ).comp (shift x):=by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [shift]
    · intro i
      simp [shift]
  exact DFunLike.congr_fun h P

private theorem shift_map_support {F E:Type} [CommRing F] [CommRing E]
    (φ:F →+* E) (hi:Function.Injective φ)
    (x:Fin 3 → F) (P:MvPolynomial (Fin 3) F) :
    (shift (φ ∘ x) (MvPolynomial.map φ P)).support = (shift x P).support:=by
  rw [shift_map φ x P,MvPolynomial.support_map_of_injective _ hi]

private theorem extend_view (R:Equation) :
    MvPolynomial.map (Polynomial.mapRingHom aR.embed) (rowView R) =
      qC8CERb.coeffForm (MvPolynomial.map aR.embed R):=by
  apply MvPolynomial.ext
  intro m
  rw [MvPolynomial.coeff_map,Polynomial.ext_iff]
  intro j
  change (((rowView R).coeff m).map aR.embed).coeff j = _
  rw [Polynomial.coeff_map,rowView,qC8CERb.coeffForm,optionEquivRight_coeff_coeff,
    optionEquivRight_coeff_coeff,MvPolynomial.coeff_map]

private theorem extend_jet (f:Polynomial K) :
    (fun i:Fin 3 => aR.jet (aR.extend f) i) =
      Polynomial.mapRingHom aR.embed ∘ physicalJet f:=by
  funext i
  exact Polynomial.hasseDeriv_map aR.embed i.val f

private theorem extended_shift (P:aR.af 3) (S:Polynomial aR.ao) :
    aR.Z8 P S = shift (fun i:Fin 3 => aR.jet S i) P:=rfl

-- Compare both extensions to a single translate over the polynomial ring.
theorem shift_support (R:Equation) (f:Polynomial K) :
    (shift (point f) (genericRow R)).support =
    (aR.Z8 (qC8CERb.coeffForm (MvPolynomial.map aR.embed R)) (aR.extend f)).support:=by
  have hi:Function.Injective (Polynomial.mapRingHom aR.embed):=
    Polynomial.map_injective aR.embed (RingHom.injective aR.embed)
  refine (shift_map_support incl (IsFractionRing.injective (Polynomial K) FX)
    (physicalJet f) (rowView R)).trans ?_
  symm
  rw [extended_shift,extend_jet f,← extend_view R,
    shift_map_support (Polynomial.mapRingHom aR.embed) hi (physicalJet f) (rowView R)]

def shiftLinear (x:Fin 3 → FX):Jets →ₗ[FX] Jets where
  toFun:=shift x
  map_add' :=map_add _
  map_smul' c P:=by
    change shift x (c • P) = c • shift x P
    simp [MvPolynomial.smul_eq_C_mul,shift]

/-- The full subspace of simultaneous translated order at least r, inside
the three-variable donor support, over the imperfect field K(X). -/
def U (w:Node → K) (r:ℕ):Submodule FX Jets:=
  box donorCaps ⊓ ⨅ f ∈ close A w,
    (restrictSupport FX {u:Fin 3 →₀ ℕ | r ≤ u.degree}).comap (shiftLinear (point f))

theorem mem_U {w:Node → K} {r:ℕ} {P:Jets} :
    P ∈ U w r ↔ P ∈ box donorCaps ∧
      ∀ f ∈ close A w,∀ u ∈ (shift (point f) P).support,r ≤ u.degree:=by
  simp only [U,Submodule.mem_inf,Submodule.mem_iInf,Submodule.mem_comap]
  constructor
  · rintro ⟨hb,ho⟩
    exact ⟨hb,fun f hf _ hu => (mem_restrictSupport_iff FX).mp (ho f hf) hu⟩
  · rintro ⟨hb,ho⟩
    refine ⟨hb,fun f hf => (mem_restrictSupport_iff FX).mpr ?_⟩
    intro u hu
    exact ho f hf u hu

theorem U_le_box (w:Node → K) (r:ℕ):U w r ≤ box donorCaps:=inf_le_left

instance finiteU (w:Node → K) (r:ℕ):Module.Finite FX (U w r):=
  Submodule.finiteDimensional_of_le (U_le_box w r)

theorem U_dim_le (w:Node → K) (r:ℕ):Module.finrank FX (U w r) ≤ 5068876050:=
  (Submodule.finrank_mono (U_le_box w r)).trans
    ((box_dim donorCaps).trans (by decide))

theorem layer_le_U (w:Node → K) (i:ℕ) (hi:i < orderAt 0) :
    layerDim w i ≤ Module.finrank FX (U w (i + 1)):=by
  obtain ⟨T,R,_,_,_,hli,h⟩:=donor_layer w i hi
  have hm (j:Fin (layerDim w i)):genericRow (R j) ∈ U w (i + 1):=by
    refine mem_U.mpr ⟨generic_mem_box.mpr (h j).1,?_⟩
    intro f hf u hu
    rw [shift_support] at hu
    exact (h j).2 f hf u hu
  have hind:LinearIndependent FX
      (fun j => (⟨genericRow (R j),hm j⟩:U w (i + 1))):=
    LinearIndependent.of_comp (U w (i + 1)).subtype hli
  simpa only [Fintype.card_fin] using hind.fintype_card_le_finrank

theorem simultaneous_mass (w:Node → K) :
    480943618700 ≤ ∑ i ∈ Finset.range 17015,Module.finrank FX (U w (i + 1)):=by
  change mass ≤ ∑ i ∈ Finset.range (orderAt 0),Module.finrank FX (U w (i + 1))
  exact (donor_mass w).trans
    (Finset.sum_le_sum (fun i hi => layer_le_U w i (Finset.mem_range.mp hi)))

end RationalJets

section Descent
open i4 (FX)
open MvPolynomial

theorem generic_eval (Q:Equation) (f:Polynomial K) :
    MvPolynomial.eval (point f) (genericRow Q) = incl (differentialSpecialization Q f):=by
  have he: (MvPolynomial.eval (point f)).comp (MvPolynomial.map incl) =
      incl.comp (MvPolynomial.eval (physicalJet f)):=by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp
    · intro i
      simp [point]
  have h₁:MvPolynomial.eval (point f) (genericRow Q) =
      incl (MvPolynomial.eval (physicalJet f) (rowView Q)):=
    DFunLike.congr_fun he (rowView Q)
  rw [h₁]
  apply congrArg incl
  let x:Option (Fin 3) → Polynomial K:=fun
    | none => Polynomial.X
    | some i => physicalJet f i
  have h:=MvPolynomial.aeval_map_optionEquivRight (R:=K) x Q
  rw [show x none = Polynomial.X from rfl,
    show (fun j => x (some j)) = physicalJet f from rfl,Polynomial.aeval_X_left] at h
  rw [show (AlgHom.id K (Polynomial K)).toRingHom = RingHom.id (Polynomial K) from rfl,
    MvPolynomial.map_id,MvPolynomial.aeval_eq_eval] at h
  refine h.trans (AlgHom.congr_fun ?_ Q)
  apply MvPolynomial.algHom_ext
  intro v
  rw [differentialSpecializationHom,aeval_X,aeval_X]
  cases v <;> rfl

/-- Clear the finite coefficient support by a single nonzero polynomial,
without adding jet factors or discarding any coefficient. -/
theorem clear_generic (P:Jets) :
    ∃ (d:Polynomial K) (Q:Equation),d ≠ 0 ∧
      genericRow Q = C (incl d) * P ∧ (genericRow Q).support = P.support:=by
  classical
  let M:=nonZeroDivisors (Polynomial K)
  let d:=IsLocalization.commonDenom M P.support P.coeff
  let b:=IsLocalization.integerMultiple M P.support P.coeff
  let F:MvPolynomial (Fin 3) (Polynomial K):=
    ∑ u: ↥P.support,monomial u.val (b u)
  let Q:=rowView.symm F
  have hd: (d:Polynomial K) ≠ 0:=nonZeroDivisors.coe_ne_zero d
  have hi:incl (d:Polynomial K) ≠ 0:=
    (map_ne_zero_iff incl (IsFractionRing.injective (Polynomial K) FX)).mpr hd
  have he:genericRow Q = C (incl (d:Polynomial K)) * P:=by
    change MvPolynomial.map incl (rowView (rowView.symm F)) = _
    rw [AlgEquiv.apply_symm_apply]
    apply MvPolynomial.ext
    intro m
    simp only [MvPolynomial.coeff_map,coeff_C_mul,F,coeff_sum]
    by_cases hm:m ∈ P.support
    · let u: ↥P.support:= ⟨m,hm⟩
      rw [Finset.sum_eq_single_of_mem u (Finset.mem_univ u)]
      · have h:=IsLocalization.map_integerMultiple M P.support P.coeff u
        change incl (b u) = (d:Polynomial K) • P.coeff u.val at h
        rw [Algebra.smul_def] at h
        simpa [u] using h
      · intro v _ hne
        have hvm:v.val ≠ m:=fun h => hne (Subtype.ext h)
        simp [coeff_monomial,hvm]
    · have hz:P.coeff m = 0:=by simpa [MvPolynomial.mem_support_iff] using hm
      have hzero (v: ↥P.support) :
          (monomial v.val (b v):MvPolynomial (Fin 3) (Polynomial K)).coeff m = 0:=by
        have hvm:v.val ≠ m:=fun h => hm (h ▸ v.property)
        simp [coeff_monomial,hvm]
      simp only [hzero,Finset.sum_const_zero,map_zero,hz,mul_zero]
  refine ⟨d,Q,hd,he,?_⟩
  rw [he]
  ext m
  simp [MvPolynomial.mem_support_iff,coeff_C_mul,hi]

def pointCaps:Jn:= ⟨147,46,23⟩

theorem native_point_equation {w:Node → K} {P:Jets}
    (hp:P ≠ 0) (hb:P ∈ box pointCaps)
    (hr: ∀ f ∈ close A w,MvPolynomial.eval (point f) P = 0) :
    ∃ Q:Equation,Q ≠ 0 ∧ dM (caps Q) pointCaps ∧
      ∀ f ∈ close A w,differentialSpecialization Q f = 0:=by
  obtain ⟨d,Q,_,he,hs⟩:=clear_generic P
  refine ⟨Q,?_,generic_mem_box.mp ?_,?_⟩
  · intro hq
    have hzero:genericRow Q = 0:=by rw [genericRow,hq,map_zero,map_zero]
    obtain ⟨u,hu⟩:=support_nonempty.mpr hp
    rw [← hs,hzero] at hu
    simp at hu
  · rw [box,mem_restrictSupport_iff,hs]
    exact (mem_restrictSupport_iff FX).mp hb
  · intro f hf
    apply IsFractionRing.injective (Polynomial K) FX
    change incl (differentialSpecialization Q f) = incl 0
    rw [← generic_eval,he,map_mul,hr f hf,mul_zero,map_zero]

theorem rational_factor_cover {w:Node → K} {P:Jets}
    (hp:P ≠ 0) (hb:P ∈ box pointCaps)
    (hr: ∀ f ∈ close A w,MvPolynomial.eval (point f) P = 0) :
    ∃ Q S C,Q ≠ 0 ∧ dM (caps Q) pointCaps ∧
      FactorCover w Q S C ∧ total S ≤ 147 ∧ index S ≤ 46 ∧
      ∀ f ∈ close A w,∃ G ∈ S,differentialSpecialization G f = 0:=by
  obtain ⟨Q,hn,hd,hroot⟩:=native_point_equation hp hb hr
  obtain ⟨S,C,h⟩:=scalar_factor_cover hn hd.1 hd.2.1 hroot
  exact ⟨Q,S,C,hn,hd,h⟩

end Descent

section Loss
open i4 (FX)
open Module Finset

-- Use one name for each of the three successive values. This keeps the
-- two occurrences of the last term identical after expanding products.
private theorem cumulative_step (m a b c d:ℕ) (hab:b ≤ a) (hbc:c ≤ b)
    (hprev: (m + 3) * a ≤ 3 * d + m * b)
    (hstep: (m + 1) * (b - c) ≤ (m + 3) * (a - b)) :
    (m + 1 + 3) * b ≤ 3 * d + (m + 1) * c:=by
  have ha:=Nat.mul_le_mul_left (m + 3) hab
  have hb:=Nat.mul_le_mul_left (m + 1) hbc
  rw [Nat.mul_sub_left_distrib,Nat.mul_sub_left_distrib] at hstep
  simp only [Nat.add_mul,Nat.one_mul] at hstep ha hb hprev ⊢
  omega

/-- Discrete summation of the three-coordinate loss inequality. The first
induction bounds the next loss by the cumulative loss. The second bounds
the mass without division or an asymptotic estimate. -/
theorem loss_sum (u:ℕ → ℕ) (r:ℕ) (hm:Antitone u)
    (h: ∀ i < r,(i + 1) * (u (i + 1) - u (i + 2)) ≤
      (i + 3) * (u i - u (i + 1))) :
    4 * (∑ i ∈ range (r + 1),u (i + 1)) ≤ 3 * r * u 0 + (r + 4) * u (r + 1):=by
  have cum (m:ℕ) (hr:m ≤ r): (m + 3) * u m ≤ 3 * u 0 + m * u (m + 1):=by
    induction m with
    | zero => simp
    | succ m ih =>
      exact cumulative_step m (u m) (u (m + 1)) (u (m + 2)) (u 0)
        (hm (Nat.le_succ m)) (hm (Nat.le_succ (m + 1)))
        (ih (Nat.le_of_succ_le hr)) (h m hr)
  have prefixBound (m:ℕ) (hr:m ≤ r) :
      4 * (∑ i ∈ range (m + 1),u (i + 1)) ≤ 3 * m * u 0 + (m + 4) * u (m + 1):=by
    induction m with
    | zero => simp
    | succ m ih =>
      have prev:=ih (Nat.le_of_succ_le hr)
      have hx:=cum (m + 1) hr
      rw [sum_range_succ,Nat.mul_add]
      simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul] at hx prev ⊢
      omega
  exact prefixBound r le_rfl

def dimU (w:Node → K) (r:ℕ):=Module.finrank FX (U w r)

theorem U_antitone (w:Node → K):Antitone (U w):=by
  intro i j hij P hp
  obtain ⟨hb,ho⟩:=mem_U.mp hp
  exact mem_U.mpr ⟨hb,fun f hf u hu => hij.trans (ho f hf u hu)⟩

/-- Retain the dimension at the last controlled order. Each of the
remaining t summands is bounded by this same dimension. -/
private theorem loss_sum_tail (u:ℕ → ℕ) (r t:ℕ) (hm:Antitone u)
    (h: ∀ i < r,(i + 1) * (u (i + 1) - u (i + 2)) ≤
      (i + 3) * (u i - u (i + 1))) :
    4 * (∑ i ∈ range (r + 1 + t),u (i + 1)) ≤
      3 * r * u 0 + (r + 4 + 4 * t) * u (r + 1):=by
  have tail: (∑ i ∈ range t,u (r + 1 + i + 1)) ≤ t * u (r + 1):=by
    calc
      _ ≤ ∑ _i ∈ range t,u (r + 1):=
        sum_le_sum fun i _ => hm ((Nat.le_add_right (r + 1) i).trans (Nat.le_succ _))
      _ = _:=by rw [sum_const,card_range,Nat.nsmul_eq_mul]
  rw [sum_range_add,Nat.mul_add 4]
  exact (Nat.add_le_add (loss_sum u r hm h) (Nat.mul_le_mul_left 4 tail)).trans_eq
    (by ring)

private theorem order127_numeric {d:ℕ}
    (h:4 * 480943618700 ≤ 3 * 126 * 5068876050 + 67682 * d) :
    114349 ≤ d:=by omega

/-- The fourfold mass exceeds the order-127 threshold by 7739327900.
Each dimension at order 127 can account for at most 130 + 4 * 16888
units of this excess. -/
theorem order127_dim_of_loss (w:Node → K)
    (hloss: ∀ i < 126,(i + 1) * (dimU w (i + 1) - dimU w (i + 2)) ≤
      (i + 3) * (dimU w i - dimU w (i + 1))) :
    114349 ≤ dimU w 127:=by
  have hd:Antitone (dimU w):=
    fun _ _ hij => Submodule.finrank_mono (U_antitone w hij)
  have hl:480943618700 ≤ ∑ i ∈ range 17015,dimU w (i + 1):=simultaneous_mass w
  have hu:4 * (∑ i ∈ range 17015,dimU w (i + 1)) ≤
      3 * 126 * dimU w 0 + 67682 * dimU w 127:=
    loss_sum_tail (dimU w) 126 16888 hd hloss
  have h0:dimU w 0 ≤ 5068876050:=U_dim_le w 0
  exact order127_numeric (((Nat.mul_le_mul_left 4 hl).trans hu).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left (3 * 126) h0) _))

theorem order127_of_loss (w:Node → K)
    (hloss: ∀ i < 126,(i + 1) * (dimU w (i + 1) - dimU w (i + 2)) ≤
      (i + 3) * (dimU w i - dimU w (i + 1))) :
    ∃ P ∈ U w 127,P ≠ 0:=by
  have hd:=order127_dim_of_loss w hloss
  by_contra hn
  have hb:U w 127 = ⊥ :=by
    apply bot_unique
    intro P hp
    rw [Submodule.mem_bot]
    by_contra hne
    exact hn ⟨P,hp,hne⟩
  rw [dimU,hb,finrank_bot] at hd
  exact (by decide: ¬ 114349 ≤ (0:ℕ)) hd

end Loss

section ThreeDirections
open Koala6977.Shadow
open Module Finset

/-- Weight one coordinate by j and the other coordinates together by
n+1-j. This counts the edges of the graded pieces with multiplicity. -/
private theorem merge_counts (c n:ℕ) (a b:ℕ → ℕ)
    (up: ∀ j ≤ n,b (j + 1) ≤ a j)
    (rest: ∀ j ≤ n,(n + 1 - j) * b j ≤ (n + c - j) * a j) :
    (n + 1) * (∑ j ∈ range (n + 2),b j) ≤
    (n + (c + 1)) * (∑ j ∈ range (n + 1),a j):=by
  have he: (n + 1) * (∑ j ∈ range (n + 2),b j) =
      ∑ j ∈ range (n + 1),((j + 1) * b (j + 1) + (n + 1 - j) * b j):=by
    calc
      _ = (∑ j ∈ range (n + 2),j * b j) + ∑ j ∈ range (n + 2),(n + 1 - j) * b j:=by
        rw [mul_sum,← sum_add_distrib]
        refine sum_congr rfl fun j hj => ?_
        rw [← Nat.add_mul,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hj))]
      _ = _:=by
        rw [sum_range_succ' (fun j => j * b j),
          sum_range_succ (fun j => (n + 1 - j) * b j),zero_mul,
          Nat.sub_self,zero_mul,add_zero,add_zero,sum_add_distrib]
  rw [he,mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hj' :=Nat.le_of_lt_succ (mem_range.mp hj)
  refine (Nat.add_le_add (Nat.mul_le_mul_left _ (up j hj')) (rest j hj')).trans ?_
  rw [← Nat.add_mul,show j + 1 + (n + c - j) = n + (c + 1) by omega]

variable {F E:Type*} [Field F] [AddCommGroup E] [Module F E]

/-- Filter the quotient of two consecutive flag spaces by a second direction. -/
private def second (tops bases:ℕ → Submodule F E) (B:E →ₗ[F] E) (t j:ℕ) :
    Submodule F E:=
  Nat.rec (motive:=fun _ => ℕ → Submodule F E) bases
    (fun _ prev => fun
      | 0 => tops 0
      | u + 1 => tops (u + 1) ⊓ (prev u).comap B) j t

private theorem binary_quotients (tops bases:ℕ → Submodule F E) (B C:E →ₗ[F] E)
    [∀ t,FiniteDimensional F (tops t)]
    (sub: ∀ t,bases t ≤ tops t)
    (bx: ∀ t,∀ x ∈ tops (t + 1),B x ∈ tops t)
    (bY: ∀ t,∀ x ∈ bases (t + 1),B x ∈ bases t)
    (cx: ∀ t,∀ x ∈ tops (t + 1),C x ∈ tops t)
    (cy: ∀ t,∀ x ∈ bases (t + 1),C x ∈ bases t)
    (bc: ∀ x,B (C x) = C (B x)) (n:ℕ)
    (det: ∀ t ≤ n,∀ x ∈ tops (t + 1),B x ∈ bases t → C x ∈ bases t → x ∈ bases (t + 1)) :
    (n + 1) * (finrank F (tops (n + 1)) - finrank F (bases (n + 1))) ≤
      (n + 2) * (finrank F (tops n) - finrank F (bases n)):=by
  let W:ℕ → ℕ → Submodule F E:=second tops bases B
  have wzero (t:ℕ):W t 0 = bases t:=rfl
  have wtop (j:ℕ):W 0 (j + 1) = tops 0:=rfl
  have wstep (t j:ℕ):W (t + 1) (j + 1) = tops (t + 1) ⊓ (W t j).comap B:=rfl
  have lo (t j:ℕ):W t j ≤ tops t:=by
    cases j with
    | zero => rw [wzero]; exact sub t
    | succ j => cases t with
      | zero => rw [wtop]
      | succ t => rw [wstep]; exact inf_le_left
  letI fW (t j:ℕ):=Submodule.finiteDimensional_of_le (lo t j)
  have mono (t j:ℕ):W t j ≤ W t (j + 1):=by
    induction t generalizing j with
    | zero => rw [wtop]; exact lo 0 j
    | succ t ih =>
      cases j with
      | zero =>
        rw [wzero,wstep,wzero]
        exact fun x hx => ⟨sub (t + 1) hx,bY t x hx⟩
      | succ j =>
        rw [wstep t j,wstep t (j + 1)]
        exact fun _ hx => ⟨hx.1,ih j hx.2⟩
  have last (t:ℕ):W t (t + 1) = tops t:=by
    induction t with
    | zero => exact wtop 0
    | succ t ih =>
      rw [wstep,ih]
      exact le_antisymm inf_le_left (fun x hx => ⟨hx,bx t x hx⟩)
  have cm (t j:ℕ): ∀ x ∈ W (t + 1) j,C x ∈ W t j:=by
    induction j generalizing t with
    | zero =>
      rw [wzero (t + 1),wzero t]
      exact cy t
    | succ j ih =>
      intro x hx
      rw [wstep] at hx
      cases t with
      | zero => rw [wtop]; exact cx 0 x hx.1
      | succ t =>
        rw [wstep]
        refine ⟨cx (t + 1) x hx.1,?_⟩
        change B (C x) ∈ W t j
        rw [bc]
        exact ih t _ hx.2
  have cd (t j:ℕ) (ht:t ≤ n) (hj:j ≤ t) :
      ∀ x ∈ W (t + 1) (j + 1),C x ∈ W t j → x ∈ W (t + 1) j:=by
    induction j generalizing t with
    | zero =>
      intro x hx hc
      rw [wstep,wzero] at hx
      rw [wzero] at hc ⊢
      exact det t ht x hx.1 hx.2 hc
    | succ j ih =>
      cases t with
      | zero => omega
      | succ t =>
        intro x hx hc
        rw [wstep] at hx hc ⊢
        refine ⟨hx.1,ih t (by omega) (by omega) (B x) hx.2 ?_⟩
        rw [← bc]
        exact hc.2
  let d (t j:ℕ):=finrank F ↥(W t (j + 1)) - finrank F ↥(W t j)
  have sumd (t:ℕ): (∑ j ∈ range (t + 1),d t j) =
      finrank F (tops t) - finrank F (bases t):=by
    have hs (m:ℕ): (∑ j ∈ range m,d t j) + finrank F (bases t) = finrank F ↥(W t m):=by
      induction m with
      | zero => rw [sum_range_zero,zero_add,wzero]
      | succ m ih =>
        rw [sum_range_succ,add_comm _ (d t m),add_assoc,ih]
        exact Nat.sub_add_cancel (Submodule.finrank_mono (mono t m))
    have h:=hs (t + 1)
    rw [last] at h
    omega
  rw [← sumd (n + 1),← sumd n]
  refine merge_counts 1 n (d n) (d (n + 1)) ?_ ?_
  · intro j _
    apply step_le B _ _ _ _ (mono (n + 1) (j + 1)) (mono n j)
    · intro x hx
      rw [wstep] at hx
      exact hx.2
    · intro x hx h
      rw [wstep] at hx ⊢
      exact ⟨hx.1,h⟩
  · intro j hj
    exact Nat.mul_le_mul_left _ (step_le C _ _ _ _ (mono (n + 1) j) (mono n j)
      (cm n (j + 1)) (cd n j le_rfl hj))

/-- Three commuting contractions on an antitone filtration. In degree
n+1 they must jointly detect the next subspace, also at smaller degrees. -/
theorem three_directions (V:ℕ → Submodule F E) (D B C:E →ₗ[F] E)
    [∀ i,FiniteDimensional F (V i)] (hv:Antitone V)
    (hd: ∀ i,∀ x ∈ V (i + 1),D x ∈ V i)
    (hb: ∀ i,∀ x ∈ V (i + 1),B x ∈ V i)
    (hc: ∀ i,∀ x ∈ V (i + 1),C x ∈ V i)
    (db: ∀ x,D (B x) = B (D x)) (dc: ∀ x,D (C x) = C (D x))
    (bc: ∀ x,B (C x) = C (B x)) (n:ℕ)
    (det: ∀ i ≤ n,∀ x ∈ V (i + 1),D x ∈ V (i + 1) →
      B x ∈ V (i + 1) → C x ∈ V (i + 1) → x ∈ V (i + 2)) :
    (n + 1) * (finrank F (V (n + 1)) - finrank F (V (n + 2))) ≤
      (n + 3) * (finrank F (V n) - finrank F (V (n + 1))):=by
  have ff (m j:ℕ):FiniteDimensional F (flag V D m j):=
    Submodule.finiteDimensional_of_le (flag_le V D hv m j)
  have detect (m j:ℕ) (hm:m ≤ n) (hj:j ≤ m) :
      ∀ x ∈ flag V D (m + 1) (j + 1),B x ∈ flag V D m j →
        C x ∈ flag V D m j → x ∈ flag V D (m + 1) j:=by
    induction j generalizing m with
    | zero =>
      intro x hx hy hz
      rw [flag,flag] at hx
      rw [flag] at hy hz ⊢
      exact det m hm x hx.1 hx.2 hy hz
    | succ j ih =>
      cases m with
      | zero => omega
      | succ m =>
        intro x hx hy hz
        rw [flag] at hx hy hz ⊢
        refine ⟨hx.1,ih m (by omega) (by omega) (D x) hx.2 ?_ ?_⟩
        · rw [← db]
          exact hy.2
        · rw [← dc]
          exact hz.2
  rw [← sum_inc V D hv hd (n + 1),← sum_inc V D hv hd n]
  refine merge_counts 2 n (inc V D n) (inc V D (n + 1)) ?_ ?_
  · intro j _
    apply step_le D _ _ _ _ (flag_mono V D hv hd (n + 1) (j + 1)) (flag_mono V D hv hd n j)
    · intro x hx
      rw [flag] at hx
      exact hx.2
    · intro x hx h
      rw [flag] at hx ⊢
      exact ⟨hx.1,h⟩
  · intro j hj
    let tops (t:ℕ):=flag V D (j + t) (j + 1)
    let bases (t:ℕ):=flag V D (j + t) j
    have htop (t:ℕ):FiniteDimensional F (tops t):=ff (j + t) (j + 1)
    have h: (n - j + 1) * inc V D (j + (n - j + 1)) j ≤
        (n - j + 2) * inc V D (j + (n - j)) j:=
      binary_quotients tops bases B C (fun t => flag_mono V D hv hd (j + t) j)
        (fun t => flag_B V D B hb db (j + t) (j + 1))
        (fun t => flag_B V D B hb db (j + t) j)
        (fun t => flag_B V D C hc dc (j + t) (j + 1))
        (fun t => flag_B V D C hc dc (j + t) j) bc (n - j)
        (fun t ht => detect (j + t) j (by omega) (by omega))
    rw [← Nat.add_assoc j (n - j) 1,Nat.add_sub_of_le hj] at h
    rw [show n + 1 - j = n - j + 1 by omega,show n + 2 - j = n - j + 2 by omega]
    exact h

end ThreeDirections

section Derivatives
open i4 (FX)
open MvPolynomial

private def deriv (i:Fin 3):Jets →ₗ[FX] Jets:= (MvPolynomial.pderiv i).toLinearMap

private theorem deriv_commute (i j:Fin 3) (P:Jets) :
    deriv i (deriv j P) = deriv j (deriv i P):=by
  by_cases h:i = j
  · rw [h]
  change pderiv i (pderiv j P) = pderiv j (pderiv i P)
  apply MvPolynomial.ext
  intro u
  simp only [coeff_pderiv,Finsupp.add_apply,Finsupp.single_apply,
    ite_eq_right h,ite_eq_right (Ne.symm h),add_zero]
  rw [add_right_comm u (Finsupp.single i 1) (Finsupp.single j 1)]
  ring

private theorem shift_deriv (x:Fin 3 → FX) (i:Fin 3) (P:Jets) :
    shift x (deriv i P) = pderiv i (shift x P):=by
  change shift x (pderiv i P) = _
  induction P using MvPolynomial.induction_on with
  | C c => simp [shift]
  | add P Q hp hq => simp [hp,hq]
  | mul_X P j hp =>
    rw [pderiv_mul,map_add,map_mul,map_mul,hp,map_mul,pderiv_mul]
    by_cases hj:j = i
    · subst j
      simp [shift]
    · simp [shift,pderiv_X_of_ne hj]

private theorem pred_support (i:Fin 3) {P:Jets} {u:Fin 3 →₀ ℕ}
    (hu:u ∈ (pderiv i P).support):u + Finsupp.single i 1 ∈ P.support:=by
  rw [mem_support_iff,coeff_pderiv] at hu
  exact mem_support_iff.mpr (left_ne_zero_of_mul hu)

private theorem exponents_left {a:Jn} {u v:Fin 3 →₀ ℕ}
    (h:u + v ∈ exponents a):u ∈ exponents a:=by
  change (u + v).degree ≤ a.B ∧ (u + v).weight Fin.val ≤ a.J ∧
    (u + v:Fin 3 →₀ ℕ) (Fin.last 2) ≤ a.C at h
  simp only [map_add,Finsupp.add_apply] at h
  exact ⟨(Nat.le_add_right _ _).trans h.1,(Nat.le_add_right _ _).trans h.2.1,
    (Nat.le_add_right _ _).trans h.2.2⟩

theorem partial_mem {w:Node → K} (i:Fin 3) (r:ℕ) (P:Jets)
    (hp:P ∈ U w (r + 1)):MvPolynomial.pderiv i P ∈ U w r:=by
  obtain ⟨hb,ho⟩:=mem_U.mp hp
  refine mem_U.mpr ⟨?_,?_⟩
  · apply (mem_restrictSupport_iff FX).mpr
    intro u hu
    exact exponents_left (a:=donorCaps) (u:=u) (v:=Finsupp.single i 1)
      ((mem_restrictSupport_iff FX).mp hb (pred_support i hu))
  · intro f hf u hu
    change u ∈ (shift (point f) (deriv i P)).support at hu
    rw [shift_deriv] at hu
    have h:=ho f hf _ (pred_support i hu)
    rw [map_add,Finsupp.degree_single] at h
    exact Nat.le_of_succ_le_succ h

private theorem detects (w:Node → K) (r:ℕ) (hr:r < 126)
    (P:Jets) (hp:P ∈ U w (r + 1))
    (ha: ∀ i,deriv i P ∈ U w (r + 1)):P ∈ U w (r + 2):=by
  obtain ⟨hb,ho⟩:=mem_U.mp hp
  refine mem_U.mpr ⟨hb,?_⟩
  intro f hf u hu
  have hle:=ho f hf u hu
  by_contra! hlt
  have hd:u.degree = r + 1:=by omega
  have hsum: ∑ i:Fin 3,u i = r + 1:=by
    simpa only [Finsupp.degree_eq_sum] using hd
  obtain ⟨i,hi⟩: ∃ i,u i ≠ 0:=by
    by_contra! hz
    rw [Finset.sum_eq_zero (fun i _ => hz i)] at hsum
    omega
  have hub:u i ≤ r + 1:=
    (Finset.single_le_sum (fun j _ => Nat.zero_le (u j)) (Finset.mem_univ i)).trans_eq hsum
  let v:=u - Finsupp.single i 1
  have hv:v + Finsupp.single i 1 = u:=by
    ext j
    simp only [v,Finsupp.add_apply,Finsupp.tsub_apply]
    by_cases hj:j = i
    · subst j
      rw [Finsupp.single_eq_same]
      omega
    · simp [Finsupp.single_eq_of_ne hj]
  have hvi:v i + 1 = u i:=by
    simpa only [Finsupp.add_apply,Finsupp.single_eq_same] using
      congrArg (fun a:Fin 3 →₀ ℕ => a i) hv
  have hcast: (u i:FX) ≠ 0:=by
    have hsmall:u i < ringChar K:=by
      rw [ringChar.eq K p]
      exact hub.trans_lt ((show r + 1 ≤ 126 from hr).trans_lt (by decide:126 < p))
    have hk: (u i:K) ≠ 0:=
      natCast_ne_zero_of_ringChar_eq_zero_or_lt (Or.inr hsmall) (Nat.pos_of_ne_zero hi) le_rfl
    have h₁:= (map_ne_zero_iff (Polynomial.C:K →+* Polynomial K)
      Polynomial.C_injective).mpr hk
    have h₂:= (map_ne_zero_iff incl (IsFractionRing.injective (Polynomial K) FX)).mpr h₁
    simpa only [map_natCast] using h₂
  have hv' :v ∈ (shift (point f) (deriv i P)).support:=by
    rw [shift_deriv,mem_support_iff,coeff_pderiv,hv,← Nat.cast_add_one,hvi]
    exact mul_ne_zero (mem_support_iff.mp hu) hcast
  have hlow:= (mem_U.mp (ha i)).2 f hf v hv'
  have hh:=congrArg (fun a:Fin 3 →₀ ℕ => a.degree) hv
  rw [map_add,Finsupp.degree_single,hd] at hh
  omega

theorem three_jet_loss (w:Node → K) (n:ℕ) (hn:n < 126) :
    (n + 1) * (dimU w (n + 1) - dimU w (n + 2)) ≤
    (n + 3) * (dimU w n - dimU w (n + 1)):=by
  refine three_directions (U w) (deriv 0) (deriv 1) (deriv 2) (U_antitone w)
    (partial_mem (w:=w) 0) (partial_mem (w:=w) 1) (partial_mem (w:=w) 2)
    (deriv_commute 0 1) (deriv_commute 0 2) (deriv_commute 1 2) n ?_
  intro r hr P hp h₀ h₁ h₂
  apply detects w r (hr.trans_lt hn) P hp
  intro i
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂

theorem order127_dim (w:Node → K):114349 ≤ dimU w 127:=
  order127_dim_of_loss w (three_jet_loss w)

theorem order127 (w:Node → K): ∃ P ∈ U w 127,P ≠ 0:=
  order127_of_loss w (three_jet_loss w)

end Derivatives

section Power
open MvPolynomial
open scoped Pointwise

abbrev boost:ℕ:=50331649

/-- One power less gives equality in the three-variable pigeonhole
bound. Taking one more guarantees a coordinate of size at least p. -/
theorem boost_spec :
    (boost - 1) * 127 = 3 * (p - 1) ∧ 3 * (p - 1) < boost * 127:=by decide

theorem pointCaps_eq :
    pointCaps = ⟨boost * donorCaps.B / p,boost * donorCaps.J / p,
      boost * donorCaps.C / p⟩:=rfl

private theorem support_power {P:Jets} {m:ℕ}
    (h: ∀ u ∈ P.support,m ≤ u.degree) (b:ℕ) :
    ∀ v ∈ (P ^ b).support,b * m ≤ v.degree:=by
  induction b with
  | zero => intro v _; rw [Nat.zero_mul]; exact Nat.zero_le _
  | succ b ih =>
    intro v hv
    rw [pow_succ] at hv
    obtain ⟨x,hx,y,hy,rfl⟩:=Finset.mem_add.mp (support_mul _ _ hv)
    rw [map_add,Nat.succ_mul]
    exact Nat.add_le_add (ih x hx) (h y hy)

private theorem box_power {P:Jets} {a:Jn} (h:P ∈ box a) (b:ℕ) :
    P ^ b ∈ box (P5_8_3.powerCaps a b):=by
  induction b with
  | zero =>
    rw [pow_zero]
    apply (mem_restrictSupport_iff i4.FX).mpr
    intro u hu
    have hz:u = 0:=by simpa [MvPolynomial.support_one] using hu
    subst u
    simp [exponents,P5_8_3.powerCaps]
  | succ b ih =>
    rw [pow_succ]
    apply (mem_restrictSupport_iff i4.FX).mpr
    intro u hu
    obtain ⟨x,hx,y,hy,rfl⟩:=Finset.mem_add.mp (support_mul _ _ hu)
    have h₁:= (mem_restrictSupport_iff i4.FX).mp ih hx
    have h₂:= (mem_restrictSupport_iff i4.FX).mp h hy
    change x.degree ≤ b * a.B ∧ x.weight Fin.val ≤ b * a.J ∧ x (Fin.last 2) ≤ b * a.C at h₁
    change y.degree ≤ a.B ∧ y.weight Fin.val ≤ a.J ∧ y (Fin.last 2) ≤ a.C at h₂
    change (x + y).degree ≤ (b + 1) * a.B ∧ (x + y).weight Fin.val ≤ (b + 1) * a.J ∧
      (x + y) (Fin.last 2) ≤ (b + 1) * a.C
    simp only [map_add,Finsupp.add_apply,Nat.add_mul,one_mul]
    exact ⟨Nat.add_le_add h₁.1 h₂.1,Nat.add_le_add h₁.2.1 h₂.2.1,
      Nat.add_le_add h₁.2.2 h₂.2.2⟩

/-- Membership after translation in the monomial ideal generated by the
p-th powers of the three variables, expressed directly on support. -/
def InFrobeniusIdeal (P:Jets) (x:Fin 3 → i4.FX):Prop:=
  ∀ u ∈ (shift x P).support,∃ i,p ≤ u i

-- Keep the exponent symbolic when moving the power through translation.
private theorem power_in_ideal (P:Jets) (x:Fin 3 → i4.FX) (b m:ℕ)
    (ho: ∀ u ∈ (shift x P).support,m ≤ u.degree)
    (high:3 * (p - 1) < b * m):InFrobeniusIdeal (P ^ b) x:=by
  intro u hu
  rw [map_pow] at hu
  have h:=support_power (P:=shift x P) (m:=m) ho b u hu
  rw [Finsupp.degree_eq_sum,Fin.sum_univ_three] at h
  by_contra! ha
  have h₀:=ha 0
  have h₁:=ha 1
  have h₂:=ha 2
  omega

theorem boosted_equation (w:Node → K) :
    ∃ Q:Jets,Q ≠ 0 ∧ Q ∈ box (P5_8_3.powerCaps donorCaps boost) ∧
      ∀ f ∈ close A w,InFrobeniusIdeal Q (point f):=by
  obtain ⟨P,hp,hn⟩:=order127 w
  obtain ⟨hb,ho⟩:=mem_U.mp hp
  refine ⟨P ^ boost,pow_ne_zero boost hn,box_power hb boost,?_⟩
  intro f hf
  exact power_in_ideal P (point f) boost 127 (ho f hf) boost_spec.2

/-- Generic coefficient-block descent, independent of the received word.
The support clause permits arbitrary residues for all three exponents. -/
def BlockExtraction:Prop:=
  ∀ Q:Jets,Q ≠ 0 → ∃ P:Jets,P ≠ 0 ∧
    (∀ u ∈ P.support,∃ v ∈ Q.support,∀ i,p * u i ≤ v i) ∧
    ∀ x,InFrobeniusIdeal Q x → MvPolynomial.eval x P = 0

private theorem root_box {Q P:Jets} (hb:Q ∈ box (P5_8_3.powerCaps donorCaps boost))
    (hs: ∀ u ∈ P.support,∃ v ∈ Q.support,∀ i,p * u i ≤ v i) :
    P ∈ box pointCaps:=by
  apply (mem_restrictSupport_iff i4.FX).mpr
  intro u hu
  obtain ⟨v,hv,h⟩:=hs u hu
  have hv' := (mem_restrictSupport_iff i4.FX).mp hb hv
  have h₀:=h 0
  have h₁:=h 1
  have h₂:=h 2
  change v.degree ≤ boost * 6251 ∧ v.weight Fin.val ≤ boost * 1959 ∧
    v (Fin.last 2) ≤ boost * 979 at hv'
  change u.degree ≤ 147 ∧ u.weight Fin.val ≤ 46 ∧ u (Fin.last 2) ≤ 23
  simp only [Finsupp.degree_eq_sum,Finsupp.weight_eq_sum,Fin.sum_univ_three] at hv' ⊢
  change v 0 + v 1 + v 2 ≤ boost * 6251 ∧
    v 0 * 0 + v 1 * 1 + v 2 * 2 ≤ boost * 1959 ∧ v 2 ≤ boost * 979 at hv'
  change u 0 + u 1 + u 2 ≤ 147 ∧
    u 0 * 0 + u 1 * 1 + u 2 * 2 ≤ 46 ∧ u 2 ≤ 23
  unfold p at h₀ h₁ h₂
  unfold boost at hv'
  omega

theorem cover_of_blocks (extract:BlockExtraction) (w:Node → K) :
    ∃ Q S C,Q ≠ 0 ∧ dM (caps Q) pointCaps ∧
      FactorCover w Q S C ∧ total S ≤ 147 ∧ index S ≤ 46 ∧
      ∀ f ∈ close A w,∃ G ∈ S,differentialSpecialization G f = 0:=by
  obtain ⟨Q,hn,hb,hi⟩:=boosted_equation w
  obtain ⟨P,hp,hs,hr⟩:=extract Q hn
  exact rational_factor_cover hp (root_box hb hs) (fun f hf => hr _ (hi f hf))

end Power


end
end Koala6980.Part07
