import ProximityPrize.SubmissionBinaryLower.OrderCap
import ProximityPrize.SubmissionBinaryLower.OrderProfile
import ProximityPrize.SubmissionBinaryLower.ResidualGap
import ProximityPrize.SubmissionBinaryLower.WitnessRootLoad
set_option Elab.async false

-- merged module WeightedMultiplicity
section Merged_WeightedMultiplicity
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BinaryWeightedMultiplicity
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402ResidualGap
open B6402PrimarySystem B6402SeedCoordinates B6402MixedDegree B6402QuotientSpace
open B6402DimensionBudget B6402WitnessRootLoad BCHKSSubstitutionVanish P64LineOrder P64Caps.Weighted
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000

def mult (m d k : ℕ) := (m-d)+(3-min k 3)*d

theorem point (m d k : ℕ) (hd : d≤m) :
    2*(mult m d k:ℤ)+(d:ℤ)*charge k=2*(m:ℤ)+3*d := by
  have h : min k 3≤3 := Nat.min_le_right _ _
  unfold mult charge
  push_cast [Nat.cast_sub hd,Nat.cast_sub h]
  ring

/-- The lower endpoint on the gap pays for the roots of every witness in
the slot, including witnesses with more agreements than the threshold. -/
theorem root_load {I : Type*} (S : Finset I) (k : I → ℕ) (m d A W : ℕ) (a lo : ℤ)
    (hd : d≤m) (fits : A≤S.card) (gap : lo≤a-∑ i∈S,charge (k i))
    (budget : (W:ℤ)<(2*(m:ℤ)+3*d)*A-d*(a-lo)) :
    (W:ℤ)+2*(m-d:ℕ)*((S.card:ℤ)-A)<∑ i∈S,(2*(mult m d (k i):ℤ)) := by
  have all := Finset.sum_congr (s₁:=S) rfl (fun i _ => point m d (k i) hd)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at all
  have hd0 : (0:ℤ)≤d := by positivity
  have extra : (0:ℤ)≤(S.card:ℤ)-A := sub_nonneg.mpr (by exact_mod_cast fits)
  rw [Nat.cast_sub hd]
  rw [←Finset.mul_sum]
  nlinarith only [all,budget,mul_le_mul_of_nonneg_left gap hd0,mul_nonneg hd0 extra]

/-- The same root load leaves the original upper gap available for pricing. -/
theorem residual {I : Type*} (S : Finset I) (k : I → ℕ) (m d s A W : ℕ) (a lo hi : ℤ)
    (hd : d≤m) (fits : A≤S.card) (lg : lo≤a-∑ i∈S,charge (k i))
    (ug : a-∑ i∈S,charge (k i)≤hi)
    (budget : (W:ℤ)<(2*(m:ℤ)+3*d)*A-d*(a-lo)) (L : I → ℤ)
    (ord : ∀ i∈S,2*(mult m d (k i):ℤ)+(s:ℤ)*charge (k i)≤L i) :
    (W:ℤ)+s*a-(∑ i∈S,L i)+2*(m-d:ℕ)*((S.card:ℤ)-A)≤s*hi := by
  have paid := root_load S k m d A W a lo hd fits lg budget
  have total := Finset.sum_le_sum ord
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at total paid
  nlinarith only [total,paid,mul_le_mul_of_nonneg_left ug (Int.natCast_nonneg s)]

theorem roots_vanish {K I : Type*} [Field K] (x : I ↪ K)
    (S : Finset I) (k : I → ℕ) (m d A W : ℕ) (a lo : ℤ)
    (hd : d≤m) (fits : A≤S.card) (lg : lo≤a-∑ i∈S,charge (k i))
    (budget : (W:ℤ)<(2*(m:ℤ)+3*d)*A-d*(a-lo)) (p : K[X])
    (deg : p.natDegree≤W) (fit : ∀ i∈S,((Polynomial.X : K[X])-C (x i))^(2*mult m d (k i)) ∣ p) : p=0 := by
  classical
  have div : (∏ i∈S,((Polynomial.X : K[X])-C (x i))^(2*mult m d (k i))) ∣ p := by
    apply Finset.prod_dvd_of_coprime
    · intro i _ j _ hij
      apply IsCoprime.pow
      exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr
        (sub_ne_zero.mpr (fun he => hij (x.injective he))))
    · exact fit
  by_contra ne
  have h := (natDegree_le_of_dvd div ne).trans deg
  rw [natDegree_prod _ _ (fun i _ => pow_ne_zero _ (X_sub_C_ne_zero _))] at h
  simp only [natDegree_pow,natDegree_X_sub_C,mul_one] at h
  have paid := root_load S k m d A W a lo hd fits lg budget
  have e : (0:ℤ)≤(S.card:ℤ)-A := sub_nonneg.mpr (by exact_mod_cast fits)
  have hn : (∑ i∈S,2*(mult m d (k i):ℤ))≤W := by exact_mod_cast h
  nlinarith only [hn,paid,mul_nonneg (Int.natCast_nonneg (m-d)) e]

end ProximityPrize.SubmissionBinaryLower.BinaryWeightedMultiplicity

end Merged_WeightedMultiplicity

-- merged module WeightedResultant
section Merged_WeightedResultant
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BinaryWeightedMultiplicity
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402ResidualGap
open B6402PrimarySystem B6402SeedCoordinates B6402MixedDegree B6402QuotientSpace
open B6402DimensionBudget B6402WitnessRootLoad BCHKSSubstitutionVanish P64LineOrder P64Caps.Weighted
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2200000

theorem resultant_for_slot {K : Type} [Field K] [CharP K 2] {I : Type*} [Fintype I]
    {w W WF s q H T m d A : ℕ} (hw : 1<w) (hs : 1≤s) (height : H≤T) (hd : d≤m)
    (x : I ↪ K) (y : I → K[X]) (hy : ∀ i,(y i).natDegree≤q) (k : I → ℕ)
    (fc : KerDIdx w WF 1 → K[X]) (F : ContactPoly (Polynomial K))
    (repr : F=∑ e,cC (fc e)*kerDBasisPoly e.1) (weight : wdeg w F=WF)
    (hF : mixed q F=H) (sl : F.natDegree=1) (inv : contactDeriv F=0)
    (irr : Irreducible F) (lift : Irreducible (liftCRat F))
    (ord : ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
    (exactOrd : ∀ i,∃ a b,a+b=k i ∧ twCoeff (localized (x i) (y i) fc) a b≠0)
    (gcap : q*(W/(w-1))≤T-H+1)
    (lcap : ∀ i,q*(s+2*mult m d (k i))≤T-H+1)
    (budget : (∑ i,(localSize (mult m d (k i)) s q T-localSize (mult m d (k i)-k i) (s-1) q (T-H))) <
      sourceSize w W s q T-sourceSize w (W-WF) (s-1) q (T-H))
    (a lo hi : ℤ) (load : (W:ℤ)<(2*(m:ℤ)+3*d)*A-d*(a-lo)) :
    ∃ G : ContactPoly (Polynomial K), let R := resultant F G 1 s
      R≠0 ∧ wdeg w G≤W ∧ mixed q G≤T ∧
      (∀ i,2*(mult m d (k i):ℤ)+(s:ℤ)*charge (k i)≤lineOrd R (x i) (y i)) ∧
      ∀ (z : K) (P : K[X]) (S : Finset I), P.natDegree≤w → A≤S.card →
        (∀ i∈S,P.eval (x i)=(y i).eval z) → evalContact (evalZContact F z) P=0 →
        lo≤a-∑ i∈S,charge (k i) → a-∑ i∈S,charge (k i)≤hi →
        triEval R z P=0 ∧
        (W:ℤ)+s*a-(∑ i∈S,(lineOrd R (x i) (y i):ℤ))+2*(m-d:ℕ)*((S.card:ℤ)-A)≤s*hi := by
  classical
  let mi i := mult m d (k i)
  have loc i := localSize_eq (mi i) s q T ((lcap i).trans (by omega : T-H+1≤T+1))
  have loc' i := localSize_eq (mi i-k i) (s-1) q (T-H)
    ((Nat.mul_le_mul_left q (by dsimp [mi]; omega : s-1+2*(mi i-k i)≤s+2*mult m d (k i))).trans (lcap i))
  have glob := sourceSize_eq w W s q T hw (by omega)
  have glob' := sourceSize_eq w (W-WF) (s-1) q (T-H) hw
    ((Nat.mul_le_mul_left q (Nat.div_le_div_right (Nat.sub_le W WF))).trans gcap)
  have dim : (∑ i,Fintype.card (Seeds (mi i) s q T))+
      Fintype.card (Slots w (W-WF) (s-1) q (T-H)) <
      Fintype.card (Slots w W s q T)+(∑ i,Fintype.card (Seeds (mi i-k i) (s-1) q (T-H))) := by
    change (∑ i,(localSize (mi i) s q T-localSize (mi i-k i) (s-1) q (T-H))) < _ at budget
    simp_rw [←loc,←loc'] at budget
    rw [←glob,←glob',Finset.sum_sub_distrib] at budget
    apply Int.ofNat_lt.mp
    push_cast
    omega
  obtain ⟨u,v,_,_,proper,primary,_,gS,gW,gT⟩ := B6402CombinedInterpolation.interpolate
    (β:=Fin 0) (ε:=Fin 0) (by omega : 0<w) hs height mi k x y hy fc F repr hF.le irr
    (by omega : 0<F.natDegree) inv lift ord exactOrd 0 (fun z _ => funext fun j => Fin.elim0 j)
    (by simpa only [weight,hF,sl,Fintype.card_fin,add_zero] using dim)
  rw [sl] at proper
  let G := source q T u
  let R := resultant F G 1 s
  have hf1 : F.coeff 1≠0 := by rw [←sl,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr irr.ne_zero
  have hline i : 2*(mi i:ℤ)+(s:ℤ)*charge (k i)≤(lineOrd R (x i) (y i):ℤ) := by
    have h := lineOrd_resultant_deg1_ge (by omega : 0<w) hs (x i) (y i) fc (decode (width q T) u)
      (decode (localWidth q (T-H)) (v i)) (repr ▸ hf1) (ord i) (primary i) (repr ▸ proper)
    have hc : charge (k i)≤2*(k i:ℤ)-1 := by unfold charge; omega
    change _ ≤ (lineOrd (resultant F G 1 s) (x i) (y i):ℤ)
    rw [repr]
    dsimp only at h
    change _ ≤ (lineOrd (resultant (∑ e,cC (fc e)*kerDBasisPoly e.1) (source q T u) 1 s) (x i) (y i):ℤ) at h ⊢
    linarith only [h,mul_le_mul_of_nonneg_left hc (Int.natCast_nonneg s)]
  refine ⟨G,proper,gW,gT,hline,?_⟩
  intro z P S deg count agree onF lower upper
  have bound := natDegree_evalContact_le w W (by omega) (evalZContact G z) P deg (specialize_degree w W G gW z)
  have zero := roots_vanish x S k m d A W a lo hd count lower load _ bound (fun i mem =>
    fitted (x i) (y i) z P fc (decode (width q T) u) _ _ (primary i) (repr ▸ onF) (agree i mem))
  exact ⟨triEval_resultant_eq_zero F G 1 s sl.le gS (by omega) z P onF zero,
    residual S k m d s A W a lo hi hd count lower upper load _ (fun i _ => hline i)⟩

end ProximityPrize.SubmissionBinaryLower.BinaryWeightedMultiplicity

end Merged_WeightedResultant
