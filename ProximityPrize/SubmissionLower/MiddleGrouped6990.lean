import ProximityPrize.SubmissionLower.Far6978Banks
import ProximityPrize.SubmissionLower.Band78_O2SmallSubst
import ProximityPrize.SubmissionLower.PriceO2

/- Continuous source supply and the thirteen checked order-two headers from
   math_7_exception. Uses the campaign PriceO2 geometry and retains
   gunjoh001's Apache-2.0 attribution. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

namespace Koala6978.Band78A1.MiddleGrouped6990
noncomputable section

open Finset Polynomial
open Koala6974.Order2Peel
open ProximityPrize.SubmissionLower.PeelRankLB
open K1 (I K p)
open K1_14 (L FX Jet Equation liftPoly atX jetAt)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open Koala6971.Order2
open Koala6978.Band78.Order2Small
open Koala6978.Order2Upper (clearedSubstGen clearedSubstGen_ne_zero clearedSubstGen_seedDegree_le
  evaluate_clearedSubstGen evalJet2_centerEval2 evaluated2_le_jet2Filt6978Upper)
open Research6966.NonlinearMarkRows (evaluate)
open Research6966 Research6969
open Lower6960.Far6978RescueGeometry (Model Family word)
open Koala6980.Filtration (Source src41 src44 src49 src53 ok41 ok44 ok49 ok53)
open scoped Polynomial BigOperators Differential Classical

attribute [local instance] Research6966.GenericPhysicalCentre.physical Research6966.GenericPhysicalCentre.seeds

private theorem linear_supply_on_interval {lo hi t : ℕ} (hlo : lo ≤ t) (hhi : t ≤ hi)
    (c1 c2 c3 c4 c5 : ℕ)
    (hL : c1 * lo + c2 < c3 - c4 * (131071 - lo) - c5)
    (hR : c1 * hi + c2 < c3 - c4 * (131071 - hi) - c5)
    (hhiD : hi ≤ 131071) :
    c1 * t + c2 < c3 - c4 * (131071 - t) - c5 := by
  have hL' : c1 * lo + c2 + c4 * (131071 - lo) + c5 < c3 := by omega
  have hR' : c1 * hi + c2 + c4 * (131071 - hi) + c5 < c3 := by omega
  have h1 : t - lo + (hi - t) = hi - lo := by omega
  have hloD : lo ≤ 131071 := hlo.trans (hhi.trans hhiD)
  have htD : t ≤ 131071 := hhi.trans hhiD
  have hsub : (hi - lo : ℤ) * ((c1 : ℤ) * t + c2 + c4 * (131071 - t) + c5) =
      (hi - t : ℤ) * ((c1 : ℤ) * lo + c2 + c4 * (131071 - lo) + c5) +
      (t - lo : ℤ) * ((c1 : ℤ) * hi + c2 + c4 * (131071 - hi) + c5) := by ring
  by_cases heq : lo = hi
  · have : t = lo := by omega
    rw [this]; exact hL
  · have hpos : (0 : ℤ) < (hi - lo : ℤ) := by omega
    have hZ : (c1 : ℤ) * t + c2 + c4 * (131071 - t) + c5 < c3 := by
      have hLZ : (c1 : ℤ) * lo + c2 + c4 * (131071 - lo) + c5 < c3 := by
        have : ((c1 * lo + c2 + c4 * (131071 - lo) + c5 : ℕ) : ℤ) < (c3 : ℤ) := by exact_mod_cast hL'
        push_cast [Nat.cast_sub hloD] at this; linarith
      have hRZ : (c1 : ℤ) * hi + c2 + c4 * (131071 - hi) + c5 < c3 := by
        have : ((c1 * hi + c2 + c4 * (131071 - hi) + c5 : ℕ) : ℤ) < (c3 : ℤ) := by exact_mod_cast hR'
        push_cast [Nat.cast_sub hhiD] at this; linarith
      have hwt : (hi - t : ℤ) * ((c1 : ℤ) * lo + c2 + c4 * (131071 - lo) + c5) +
          (t - lo : ℤ) * ((c1 : ℤ) * hi + c2 + c4 * (131071 - hi) + c5) <
          (hi - lo : ℤ) * (c3 : ℤ) := by
        have ha : (0 : ℤ) ≤ (hi - t : ℤ) := by omega
        have hb : (0 : ℤ) ≤ (t - lo : ℤ) := by omega
        nlinarith
      nlinarith
    have hNat : c1 * t + c2 + c4 * (131071 - t) + c5 < c3 := by
      have hZ' : ((c1 * t + c2 + c4 * (131071 - t) + c5 : ℕ) : ℤ) < (c3 : ℤ) := by
        push_cast [Nat.cast_sub htD]; exact hZ
      exact_mod_cast hZ'
    omega

/-! ### Computable Supply & Table Checkers -/

def supplyAt (t U slots sord sdeg pm jbc peel m : ℕ) : Bool :=
  let tr := (Oct86.area3 U (U-59) (U-59))
  Nat.blt (3 * t * jbc)
    (tr * (slots * (m * 179526) + sord - sdeg * (131071 - t)) -
      (tr * (262144 * peel) + 2 * t * pm))

private theorem supply_forall_of_endpoints {lo hi U slots sord sdeg pm jbc peel m : ℕ}
    (hhiD : hi ≤ 131071)
    (hL : supplyAt lo U slots sord sdeg pm jbc peel m = true)
    (hR : supplyAt hi U slots sord sdeg pm jbc peel m = true) :
    ∀ t, lo ≤ t → t ≤ hi →
      3 * t * jbc <
        (Oct86.area3 U (U-59) (U-59)) * (slots * (m * 179526) + sord - sdeg * (131071 - t)) -
          ((Oct86.area3 U (U-59) (U-59)) * (262144 * peel) + 2 * t * pm) := by
  intro t hlo hhi
  have hLn := Nat.blt_eq.mp hL
  have hRn := Nat.blt_eq.mp hR
  have h1 : (3 * jbc + 2 * pm) * lo + 0 <
      (Oct86.area3 U (U-59) (U-59)) * (slots * (m * 179526) + sord) - ((Oct86.area3 U (U-59) (U-59)) * sdeg) * (131071 - lo) -
        (Oct86.area3 U (U-59) (U-59)) * (262144 * peel) := by
    have hmulL : (Oct86.area3 U (U-59) (U-59)) * (slots * (m * 179526) + sord - sdeg * (131071 - lo)) =
        (Oct86.area3 U (U-59) (U-59)) * (slots * (m * 179526) + sord) - ((Oct86.area3 U (U-59) (U-59)) * sdeg) * (131071 - lo) := by
      rw [Nat.mul_sub, Nat.mul_assoc]
    rw [hmulL] at hLn
    have hrew : (3 * jbc + 2 * pm) * lo + 0 =
        3 * lo * jbc + 2 * lo * pm := by ring
    rw [hrew]; omega
  have h2 : (3 * jbc + 2 * pm) * hi + 0 <
      (Oct86.area3 U (U-59) (U-59)) * (slots * (m * 179526) + sord) - ((Oct86.area3 U (U-59) (U-59)) * sdeg) * (131071 - hi) -
        (Oct86.area3 U (U-59) (U-59)) * (262144 * peel) := by
    have hmulR : (Oct86.area3 U (U-59) (U-59)) * (slots * (m * 179526) + sord - sdeg * (131071 - hi)) =
        (Oct86.area3 U (U-59) (U-59)) * (slots * (m * 179526) + sord) - ((Oct86.area3 U (U-59) (U-59)) * sdeg) * (131071 - hi) := by
      rw [Nat.mul_sub, Nat.mul_assoc]
    rw [hmulR] at hRn
    have hrew : (3 * jbc + 2 * pm) * hi + 0 =
        3 * hi * jbc + 2 * hi * pm := by ring
    rw [hrew]; omega
  have ht := linear_supply_on_interval hlo hhi _ 0 _ _ _ h1 h2 hhiD
  have hmulT : (Oct86.area3 U (U-59) (U-59)) * (slots * (m * 179526) + sord - sdeg * (131071 - t)) =
      (Oct86.area3 U (U-59) (U-59)) * (slots * (m * 179526) + sord) - ((Oct86.area3 U (U-59) (U-59)) * sdeg) * (131071 - t) := by
    rw [Nat.mul_sub, Nat.mul_assoc]
  rw [hmulT]
  have hrew : (3 * jbc + 2 * pm) * t + 0 =
      3 * t * jbc + 2 * t * pm := by ring
  rw [hrew] at ht
  omega

structure Entry where
  source : Source
  a : ℕ
  low : ℕ
  high : ℕ
  width : ℕ
  price : ℕ

def rows : Fin 16 → Entry := ![
  ⟨src53,2,1,11,1363,620797257047521⟩,
  ⟨src53,2,12,15,780,612509014992133⟩,
  ⟨src53,2,16,31,605,1104375847206009⟩,
  ⟨src49,2,32,73,384,2477361085309499⟩,
  ⟨src53,3,1,14,867,963146115668798⟩,
  ⟨src49,3,15,47,722,2367905109461623⟩,
  ⟨src44,3,48,56,370,2369344966649740⟩,
  ⟨src44,3,57,69,327,2963686995205754⟩,
  ⟨src49,4,1,34,818,2382936275217945⟩,
  ⟨src44,4,35,67,480,3869582553845391⟩,
  ⟨src44,5,1,53,957,4235305456842100⟩,
  ⟨src41,5,54,64,585,4224839692152114⟩,
  ⟨src44,6,1,48,700,4307609228149457⟩,
  ⟨src41,6,49,56,565,4367674930751074⟩,
  ⟨src41,6,57,58,486,4419869570025610⟩,
  ⟨src44,7,1,24,573,2623942209607614⟩]

private def atHeight (t : ℕ) (r : Entry) : Bool :=
  supplyAt t r.width r.source.slots r.source.ord r.source.deg (Koala6980.Filtration.charge91 r.source r.width)
    (Koala6980.Filtration.debit r.source.b r.source.j r.width r.a r.low) r.source.peel r.source.m

private theorem guards (i : Fin 16) :
    atHeight 2390 (rows i) = true ∧ atHeight 2619 (rows i) = true ∧
    (rows i).source.b*(131071-2390) < (rows i).source.m*179526 := by
  fin_cases i <;> decide +kernel

private theorem sound_source (i : Fin 16) : Koala6980.Filtration.Sound (rows i).source := by
  fin_cases i <;> first | exact ok41 | exact ok44 | exact ok49 | exact ok53

def Entry.outDegree (r : Entry) := r.source.b + (r.source.j + r.source.j/2)*(r.a-1)
def Entry.outSeed (r : Entry) := r.width + (r.source.j + r.source.j/2)*r.high

private theorem escape_row (i : Fin 16) {h : ℕ} (lo : 2390 ≤ h) (hi : h ≤ 2619)
    {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    {G : Jet} (prime : Prime G) (slope : G.natDegree = 1) (jac : jacDet G ≠ 0)
    (degree : jetDegree G = (rows i).a) (seed : (rows i).low ≤ seedDegree G) :
    let z := rows i
    ∃ W < z.source.m*179526, ∃ Q ∈ complete2 Crt word z.source.m z.source.b z.source.j z.width W,
      substEval2 G (centerEval2 Q) ≠ 0 := by
  let z := rows i
  let x := z.source
  have good := sound_source i
  obtain ⟨left,right,width⟩ := guards i
  have hw : rawWidthCond2 h x.b x.j (x.m*179526-1) := by
    intro q hq r _
    have hmul := (Nat.mul_le_mul hq (Nat.sub_le_sub_left lo 131071)).trans_lt width
    change q*(131071-h) < x.m*179526 at hmul
    omega
  have hge := evaluated2_sum_ge_clip87 (hpos := by omega)
    (hchar := by change h < 2130706433; omega) (hhi := by omega) Crt word (m := x.m)
    (U := z.width) (Nat.sub_le z.width 59) hw
  have hvol := rawSlotVolume2_eq hw
  have plus := Nat.sub_add_cancel (show 1 ≤ x.m*179526 by
    have t : x.b * (131071-2390) < x.m*179526 := width
    omega)
  rw [good.c,good.o,good.d,plus] at hvol
  rw [Nat.mul_comm (131071-h),Nat.mul_comm (x.m*179526)] at hvol
  have vol := Nat.eq_sub_of_add_eq hvol
  rw [good.peel,good.pm,good.extra,vol,show Fintype.card I = 262144 from Fintype.card_fin (2^18),plus] at hge
  have hlt : 3*h*Koala6980.Filtration.debit x.b x.j z.width z.a z.low <
      ∑ k ∈ range (x.m*179526), Module.finrank FX (evaluated2 Crt word x.m x.b x.j z.width k) := by
    have hs := supply_forall_of_endpoints (by decide : 2619 ≤ 131071) left right h lo hi
    unfold Koala6980.Filtration.charge91 at hs
    rw [Nat.mul_left_comm (Oct86.area3 z.width (z.width-59) (z.width-59)) 262144 x.peel] at hs
    dsimp only [x,z] at hge hs ⊢
    omega
  exact Koala6980.Filtration.escape good.small Crt word hlt prime slope jac degree.ge seed

private theorem project {m B J U : ℕ} {u del} {M : Model u del} {Γ T : Finset K}
    (F : Family M Γ) (sub : T ⊆ Γ) {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (hnoPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (hres : ∀ z ∈ T, MarkResidues D (M.label z) (F.scalar z))
    {G : Jet} {a s : ℕ} (ha2 : 2 ≤ a) (hprime : Prime G) (hslope : G.natDegree = 1)
    (hjet : jetDegree G = a) (hseed : seedDegree G ≤ s)
    (hesc : ∃ W < m*179526, ∃ Q ∈ complete2 Crt (word M) m B J U W,
      substEval2 G (centerEval2 Q) ≠ 0)
    (hzeros : ∀ z ∈ T, jetAt G (M.label z) (F.scalar z) = 0) :
    ∃ H : Equation, H ≠ 0 ∧ H.natDegree ≤ B+(J+J/2)*(a-1) ∧
      (∀ i, (H.coeff i).totalDegree ≤ U+(J+J/2)*s) ∧
      ∀ z ∈ T, evaluate (NativeSurfaceCount.label (M.label z)) (atX (F.scalar z)) H = 0 := by
  let word : I → L := Lower6960.Far6978RescueGeometry.word M
  obtain ⟨W, hW_lt, Q, hQ_mem, hQ_esc⟩ := hesc
  have hG1 : G.coeff 1 ≠ 0 := by
    rw [← hslope]; exact Polynomial.leadingCoeff_ne_zero.mpr hprime.ne_zero
  let P : Jet2 := centerEval2 Q
  have hP_eval : P ∈ evaluated2 Crt word m B J U W :=
    Submodule.subset_span ⟨Q, hQ_mem, rfl⟩
  have hP_filt := evaluated2_le_jet2Filt6978Upper Crt word hP_eval
  let Kdeg := J + J / 2
  have hP_supp : ∀ e ∈ P.support, grade2 e ≤ B ∧ e 1 + 3 * e 2 ≤ Kdeg ∧
      (P.coeff e).totalDegree ≤ U := by
    intro e he
    have hcoeff_ne : P.coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
    have ⟨u0, hu0⟩ : ∃ u0, (P.coeff e).coeff u0 ≠ 0 := by
      by_contra! h0; apply hcoeff_ne; apply MvPolynomial.ext; intro u; simpa using h0 u
    have hf0 := hP_filt e u0 hu0
    have hord : e 1 + 3 * e 2 ≤ Kdeg := by
      have := hf0.2.1; unfold jetOrder2 at this; dsimp only [Kdeg]; omega
    have htd : (P.coeff e).totalDegree ≤ U := by
      apply Finset.sup_le; intro u hu
      have hfu := hP_filt e u (MvPolynomial.mem_support_iff.mp hu)
      exact hfu.2.2.1
    exact ⟨hf0.1, hord, htd⟩
  let H : Equation := clearedSubstGen G Kdeg P
  have hH_ne : H ≠ 0 :=
    clearedSubstGen_ne_zero G Kdeg P hG1 (fun e he => (hP_supp e he).2.1) hQ_esc
  have hH_deg : H.natDegree ≤ B + Kdeg * (a - 1) := by
    have := clearedSubstGen_natDegree_le_gen ha2 (le_of_eq hjet)
      (fun e he => (hP_supp e he).1) (fun e he => (hP_supp e he).2.1)
    dsimp only [H]
    linarith
  have hH_seed : ∀ i, (H.coeff i).totalDegree ≤ U + Kdeg * s :=
    clearedSubstGen_seedDegree_le hseed (fun e he => (hP_supp e he).2.2)
      (fun e he => (hP_supp e he).2.1)
  have hH_on : ∀ γ ∈ T, evaluate (NativeSurfaceCount.label (M.label γ)) (atX (F.scalar γ)) H = 0 := by
    intro γ hγ
    rw [evaluate_clearedSubstGen hslope (M.label γ) (F.scalar γ) (hzeros γ hγ) Kdeg P
      (fun e he => (hP_supp e he).2.1), evalJet2_centerEval2]
    have hmark := F.mark γ (sub hγ)
    have hdeg_L : (liftPoly (F.scalar γ)).natDegree ≤ 131071 + M.overhead.toNat := by
      have h1 : (F.scalar γ).natDegree ≤ 131071 + M.overhead.toNat := by
        rcases hmark.scalar_degree with h0 | hle
        · simp [h0]
        · change ((F.scalar γ).natDegree : ℤ) ≤ (131072 : ℤ) - 1 + M.overhead at hle
          omega
      exact Polynomial.natDegree_map_le.trans h1
    have hhits_L : ∀ k ∈ hmark.bad.support,
        (liftPoly (F.scalar γ)).eval (nodeL k) = word k := by
      intro k hk
      dsimp only [liftPoly, nodeL, word, Lower6960.Far6978RescueGeometry.word]
      rw [Polynomial.eval_map_apply, hmark.scalar_hits k hk]
    have hev0 : evalAt2 Q (M.label γ) (F.scalar γ) = 0 :=
      contact_vanish2 Crt word hnoPole
        (M.label γ) (F.scalar γ) (hres γ hγ) hdeg_L hmark.bad.support hmark.bad.agreement
        hhits_L (by omega) hQ_mem
    rw [hev0, map_zero, mul_zero]
  exact ⟨H,hH_ne,hH_deg,hH_seed,hH_on⟩

theorem equation (i : Fin 16) {u del} {M : Model u del} {Γ T : Finset K}
    (F : Family M Γ) (sub : T ⊆ Γ) {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2390 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2619)
    (safe : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z))
    {G : Jet} (prime : Prime G) (slope : G.natDegree = 1) (jac : jacDet G ≠ 0)
    (degree : jetDegree G = (rows i).a) (lb : (rows i).low ≤ seedDegree G) (ub : seedDegree G ≤ (rows i).high)
    (roots : ∀ z ∈ T, jetAt G (M.label z) (F.scalar z) = 0) :
    ∃ H : Equation, H ≠ 0 ∧ H.natDegree ≤ (rows i).outDegree ∧
      (∀ j, (H.coeff j).totalDegree ≤ (rows i).outSeed) ∧
      ∀ z ∈ T, evaluate (NativeSurfaceCount.label (M.label z)) (atX (F.scalar z)) H = 0 :=
  project F sub Crt safe (fun z mem => res z (sub mem))
    (show 2 ≤ (rows i).a by fin_cases i <;> decide) prime slope degree ub
    (escape_row i lo hi Crt (word M) prime slope jac degree lb) roots

#print axioms equation

end
end Koala6978.Band78A1.MiddleGrouped6990
