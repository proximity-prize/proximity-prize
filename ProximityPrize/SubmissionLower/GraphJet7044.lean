import ProximityPrize.SubmissionLower.GraphCap7044

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7044.Graph

open Polynomial MvPolynomial Finset
open K1 (I K node)
open K1_14 (L liftPoly)
open K1_14_1 (PoleData MarkResidues nodeL)
open K1_13_6 (GeoField)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (OfDim sectionIdeal)
open K1_13_6_2_4_1 (positiveDiagonal positiveDiagonal_apply)
open Low48BentCycle (diagonalExponents mixedDegree)
open Koala6971.Order2 (Source2 hasse2)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4 jetPoint)
open Koala7000.Bezout3Cap (toGeo5 ext5 ext5_colon ext5_sup_span LengthAt4 DimLE4 OfDim4
  dimLE4_bot dimLE4_of_le dimLE4_after_section one_le_lengthAt4 pointKer4)
open Koala7014.Bezout4Cap
open Koala7000.StaticDiff
open Koala7000.StaticSurface
open scoped Polynomial BigOperators Pointwise

noncomputable section

def jump (p : Polynomial L) : Fin 4 → BaseField :=
  let ι := algebraMap (Polynomial L) BaseField
  ![ι p, ι p.derivative, ι (hasse2 p), ι (derivative^[3] p)]

def alongS {α : Type*} {k : ℕ} {w : I → K} {Γ : Finset α}
    (F : ScalarFam k w Γ) (γ : α) := jump (liftPoly (F.scalar γ))

lemma alongS_inj {α : Type*} {k : ℕ} {w : I → K} {Γ : Finset α}
    (F : ScalarFam k w Γ) : Set.InjOn (alongS F) (Γ : Set α) := by
  intro a ha b hb heq
  have hL : liftPoly (F.scalar a) = liftPoly (F.scalar b) :=
    IsFractionRing.injective (Polynomial L) BaseField (congrFun heq 0)
  exact F.distinct ha hb (Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective hL)

def along {h A : ℕ} {u del} (M : P1.ModelAt h u del) {Γ : Finset K}
    (F : P1.FamilyAt A M Γ) (γ : K) := jump (liftPoly (F.scalar γ))

lemma along_inj {h A : ℕ} {u del} (M : P1.ModelAt h u del) {Γ : Finset K}
    (F : P1.FamilyAt A M Γ) : Set.InjOn (along M F) (Γ : Set K) := by
  intro a ha b hb heq
  have hL : liftPoly (F.scalar a) = liftPoly (F.scalar b) :=
    IsFractionRing.injective (Polynomial L) BaseField (congrFun heq 0)
  exact F.distinct ha hb (Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective hL)

lemma old_eval {f : Poly4} (hf : IsZFree f) (p : Polynomial L) :
    MvPolynomial.eval (jump p) f = MvPolynomial.eval (polyJetPoint p) f := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq']
  refine Finset.sum_congr rfl fun m hm => ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  fin_cases i
  · rfl
  · rfl
  · rfl
  · change _ ^ (m 3) = _ ^ (m 3)
    rw [hf m hm,pow_zero,pow_zero]

lemma on_rel {R : Poly4} (hR : IsZFree R) {p : Polynomial L}
    (hr : MvPolynomial.eval (polyJetPoint p) R = 0) :
    MvPolynomial.eval (jump p) (rel R) = 0 := by
  have hv := eval_numH_eq 2 (Or.inr rfl) hR (fun h => by omega) p hr 1 le_rfl
  have hb : IsZFree (B R) := isZFree_numH 2 hR 1
  rw [rel, map_sub, map_mul, old_eval (isZFree_sepH 2 hR), old_eval hb]
  rw [sub_eq_zero]
  rw [show 2*1-1=1 by decide,pow_one] at hv
  rw [G,MvPolynomial.eval_X]
  exact hv.symm

lemma eval_raised {R : Poly4} (hR : IsZFree R) {p : Polynomial L}
    (hr : MvPolynomial.eval (polyJetPoint p) R = 0)
    (hs : MvPolynomial.eval (polyJetPoint p) (S R) ≠ 0) (j : ℕ) :
    MvPolynomial.eval (jump p) (raised R j) =
      MvPolynomial.eval (polyJetPoint p) (S R) ^ j *
        algebraMap (Polynomial L) BaseField (derivative^[j+3] p) := by
  have hr0 := on_rel hR hr
  have he := lift_mod hR (C := pointKer4 (jump p)) (RingHom.mem_ker.mpr hr0) j
  have heq := (RingHom.mem_ker.mp he)
  change MvPolynomial.eval (jump p) _ = 0 at heq
  rw [map_sub,sub_eq_zero,old_eval (isZFree_numH 2 hR _),map_mul,map_pow,
      old_eval (isZFree_sepH 2 hR),eval_numH_eq 2 (Or.inr rfl) hR (fun h => by omega) p hr _ (by omega),
      show 2+(j+1)=j+3 by omega, show 2*(j+1)-1=j+1+j by omega,
      pow_add, mul_assoc] at heq
  exact mul_left_cancel₀ (pow_ne_zero (j+1) hs) heq.symm

def jet (R : Poly4) (k r : ℕ) : Poly4 :=
  if r = 0 then S R ^ (k-3) * MvPolynomial.X 0
  else if r = 1 then S R ^ (k-3) * MvPolynomial.X 1
  else if r = 2 then S R ^ (k-3) * (2 * MvPolynomial.X 2)
  else S R ^ (k-r) * raised R (r-3)

lemma eval_jet {R : Poly4} (hR : IsZFree R) {p : Polynomial L}
    (hr : MvPolynomial.eval (polyJetPoint p) R = 0)
    (hs : MvPolynomial.eval (polyJetPoint p) (S R) ≠ 0) (k r : ℕ) (h : r ≤ k) :
    MvPolynomial.eval (jump p) (jet R k r) =
      MvPolynomial.eval (polyJetPoint p) (S R) ^ (k-3) *
        algebraMap (Polynomial L) BaseField (derivative^[r] p) := by
  have he := old_eval (isZFree_sepH 2 hR) p
  unfold jet
  split_ifs with h0 h1 h2
  · subst r; rw [map_mul,map_pow,he,MvPolynomial.eval_X]; rfl
  · subst r; rw [map_mul,map_pow,he,MvPolynomial.eval_X]; rfl
  · subst r
    have h2g := congrArg (algebraMap (Polynomial L) BaseField) (two_mul_hasse2 p)
    simp only [map_mul, map_ofNat] at h2g
    rw [map_mul,map_pow,he,map_mul,map_ofNat,MvPolynomial.eval_X]
    exact congrArg (_ * ·) h2g
  · rw [map_mul,map_pow,he,eval_raised hR hr hs, ← mul_assoc, ← pow_add,
         show k-r+(r-3)=k-3 by omega, show r-3+3=r by omega]

def cut (R : Poly4) (k : ℕ) (x w : L) : Poly4 :=
  let ι := algebraMap (Polynomial L) BaseField
  let dx : BaseField := ι (Polynomial.C x - Polynomial.X)
  (∑ r ∈ Finset.range (k + 1),
      MvPolynomial.C (dx ^ r * ((r.factorial : ℕ) : BaseField)⁻¹) * jet R k r) -
    MvPolynomial.C (ι (Polynomial.C w)) * S R ^ (k-3)

lemma eval_cut {R : Poly4} (hR : IsZFree R) {p : Polynomial L}
    (hr : MvPolynomial.eval (polyJetPoint p) R = 0)
    (hs : MvPolynomial.eval (polyJetPoint p) (S R) ≠ 0)
    {k : ℕ} (hk : k < p7000) (x w : L) (hd : p.natDegree ≤ k) :
    MvPolynomial.eval (jump p) (cut R k x w) =
      MvPolynomial.eval (polyJetPoint p) (S R) ^ (k-3) *
        algebraMap (Polynomial L) BaseField (Polynomial.C (p.eval x - w)) := by
  unfold cut
  rw [map_sub,map_sum,map_mul,MvPolynomial.eval_C,map_pow,old_eval (isZFree_sepH 2 hR),
      Polynomial.C_sub,map_sub _ (Polynomial.C (p.eval x)) _,mul_sub,← poly_taylor_eval p hd hk x,Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun r h => ?_
    rw [map_mul,MvPolynomial.eval_C,eval_jet hR hr hs _ _ (Nat.lt_succ_iff.mp (Finset.mem_range.mp h))]
    ring
  · ring

lemma scale_sum {P : Cap4} {i j k : ℕ} (h : i+j ≤ k) :
    leClass4 (addClass4 (scaleClass4 i (high P)) (scaleClass4 j (high P)))
      (scaleClass4 k (high P)) := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  all_goals simp only [addClass4, addCap4, scaleClass4, scaleCap4, ← Nat.add_mul]
  all_goals exact Nat.mul_le_mul_right _ h

lemma cap_S {P : Cap4} {R : Poly4} (hR : HasCap4 R (P,0)) :
    HasCap4 (S R) (high P) := by
  obtain ⟨d,t,u,w⟩ := P
  exact hasCap4_mono (leClass4_mk (by omega) (by omega) (by omega) (by omega) (by decide)) (hasCap4_sepH_2 hR)

lemma high_unit {P : Cap4} (hc : Chamber4 P) (hu : 1 ≤ P.2.2.1) :
    leClass4 unitClass4 (high P) := by
  rcases P with ⟨d,t,u,w⟩
  change 1 ≤ u at hu
  simp only [Chamber4] at hc
  exact ⟨⟨show 1 ≤ d by omega,show 1 ≤ t by omega,hu,show 2 ≤ w by omega⟩,le_rfl⟩

lemma cap_jet {P : Cap4} {R : Poly4} (hc : Chamber4 P) (hu : 1 ≤ P.2.2.1)
    (hR : HasCap4 R (P,0)) {k r : ℕ} (hk : 3 ≤ k) (hr : r ≤ k) :
    HasCap4 (jet R k r) (scaleClass4 k (high P)) := by
  have base : ∀ q, HasCap4 q unitClass4 →
      HasCap4 (S R^(k-3) * q) (scaleClass4 k (high P)) := by
    intro q hq
    have hq' : HasCap4 q (scaleClass4 1 (high P)) := by
      simpa [scaleClass4,scaleCap4] using hasCap4_mono (high_unit hc hu) hq
    exact hasCap4_mono (scale_sum (by omega)) (hasCap4_mul (hasCap4_pow (cap_S hR) _) hq')
  unfold jet
  split_ifs
  · exact base _ (hasCap4_mono (by unfold leClass4 leCap4; decide) hasCap4_X_0)
  · exact base _ (hasCap4_mono (by unfold leClass4 leCap4; decide) hasCap4_X_1)
  · have h := hasCap4_C_mul 2 (hasCap4_mono (c2 := unitClass4) (by unfold leClass4 leCap4; decide) hasCap4_X_2)
    rw [map_ofNat] at h
    exact base _ h
  · exact hasCap4_mono (scale_sum (by omega))
      (hasCap4_mul (hasCap4_pow (cap_S hR) _) (cap_raised hc hu hR _))

lemma cap_cut {P : Cap4} {R : Poly4} (hc : Chamber4 P) (hu : 1 ≤ P.2.2.1)
    (hR : HasCap4 R (P,0)) {k : ℕ} (hk : 3 ≤ k) (x w : L) :
    HasCap4 (cut R k x w) (scaleClass4 k (high P)) := by
  refine hasCap4_sub (hasCap4_sum _ _ fun r hr =>
    hasCap4_C_mul _ (cap_jet hc hu hR hk (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)))) ?_
  have hle : leClass4 (scaleClass4 (k-3) (high P)) (scaleClass4 k (high P)) := by
    refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
    all_goals exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  exact hasCap4_C_mul _ (hasCap4_mono hle (hasCap4_pow (cap_S hR) _))

end
end Koala7044.Graph
