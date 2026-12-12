import ProximityPrize.SubmissionBinaryLower.MixedTotalInterpolation6407
import ProximityPrize.SubmissionBinaryLower.MixedGradedCapture6407
import ProximityPrize.SubmissionBinaryLower.MixedGradedCleared6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407MixedTotal

open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402SeedCoordinates B6402PrimarySystem B6402MixedDegree B6402ExceptionalSystem
open P64LineOrder BCHKSSubstitutionVanish
open B6407TotalDegree B6407MixedGradedShear
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 5500
set_option Elab.async false
variable {K : Type} [Field K] [CharP K 2] {I R : Type*} [Fintype I] [DecidableEq I] [Fintype R]

private theorem counted_load {J : Type*} [Fintype J] [DecidableEq J]
    (base extra boost A W : ℕ) (pos : 0<base) (ap : 0<A)
    (R T Az : Finset J) (m b : J→ℕ)
    (hm : ∀ i,m i=base+(if i∈R then extra else 0)+(if i∈T then boost else 0))
    (hb : ∀ i,b i=if i∈R then extra else 0)
    (Wcap : W≤2*(base*A+extra*R.card+boost*T.card)-1)
    (many : A≤Az.card) (forced : T⊆Az) :
    W<∑ i,if i∈Az then 2*m i else 2*b i := by
  have h (i : J) : (if i∈Az then 2*m i else 2*b i) =
      ((if i∈Az then 2*base else 0)+(if i∈R then 2*extra else 0)+
        (if i∈T then 2*boost else 0)) := by
    by_cases fit : i∈Az
    · simp only [ite_eq_left fit,hm]
      split_ifs <;> ring
    · have absent : i∉T := fun h => fit (forced h)
      simp only [ite_eq_right fit,ite_eq_right absent,hb,add_zero,zero_add]
      split_ifs <;> rfl
  simp only [h,Finset.sum_add_distrib,←Finset.sum_filter,Finset.filter_mem_eq_inter,
    Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,Nat.cast_id]
  calc
    W ≤ 2*(base*A+extra*R.card+boost*T.card)-1 := Wcap
    _ < 2*(base*A+extra*R.card+boost*T.card) := by
      apply Nat.sub_lt _ (by decide)
      positivity
    _ ≤ 2*(base*Az.card+extra*R.card+boost*T.card) :=
      Nat.mul_le_mul_left 2
        (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left base many) _) _)
    _ = _ := by ring

/-- Mixed total-degree capture using regular order-two missed-coordinate rows. -/
theorem regular_capture {w W WF s q T H J : ℕ} (hw : 1<w) (hs : 1≤s) (hH : H≤T)
    (x : I↪K) (y : I→K[X]) (hy : ∀ i,(y i).natDegree≤q)
    (k m b : I→ℕ) (reg : R→I) (br : R→ℕ)
    (marks : ∀ i,b i≠0 → ∃ r,reg r=i ∧ br r=b i)
    (R₀ T₀ : Finset I) (base extra boost A : ℕ) (pos : 0<base) (ap : 0<A)
    (hm : ∀ i,m i=base+(if i∈R₀ then extra else 0)+(if i∈T₀ then boost else 0))
    (hb : ∀ i,b i=if i∈R₀ then extra else 0)
    (Wcap : W≤2*(base*A+extra*R₀.card+boost*T₀.card)-1)
    (fc : KerDIdx w WF 1→K[X]) (F : ContactPoly (Polynomial K))
    (heq : F=∑ e,cC (fc e)*kerDBasisPoly e.1) (height : mixed q F≤H)
    (hirr : Irreducible F) (slope : F.natDegree=1) (inv : contactDeriv F=0)
    (hirrK : Irreducible (liftCRat F)) (total : totalDegree F=5)
    (quartic : (F.coeff 1).natDegree=4) (fdeg : ∀ j,(F.coeff j).natDegree≤5)
    (ord : ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
    (exactOrd : ∀ i,∃ a b,a+b=k i ∧ twCoeff (localized (x i) (y i) fc) a b≠0)
    (kreg : ∀ r,k (reg r)=2) (regF : ∀ r,evalXAt (F.coeff 1) (x (reg r))≠0)
    (surplus : (∑ i,Fintype.card (Seeds (m i) s q T))+
        (∑ r,Fintype.card (B6402RegularSystem.Tests (m (reg r)) s (br r) J (T+s*H)))+
        Fintype.card (TotalSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
      Fintype.card (TotalSlots w W s q T J)+
        (∑ i,Fintype.card (Seeds (m i-k i) (s-1) q (T-H)))) :
    ∃ (Q : BiPoly (Polynomial K)) (E : Finset K),Q≠0 ∧ Q.natDegree≤J+4*s ∧
      (∀ j a,((Q.coeff j).coeff a).natDegree≤T+s*H) ∧ E.card≤Fintype.card R*H ∧
      ∀ z∉E,∀ (P : K[X]) (Az : Finset I),P.natDegree≤w → evalContact (evalZContact F z) P=0 →
        (∀ i,i∈Az ↔ P.eval (x i)=(y i).eval z) →
        A≤Az.card → T₀⊆Az →
        triEval Q z P=0 := by
  let JB := W/(w-1)
  have exRows : Fintype.card (ExceptionalRows Empty s JB T H Empty.elim)=0 := by
    simp only [ExceptionalRows,Fintype.card_sigma,Fintype.sum_empty]
  have exCols : Fintype.card (ExceptionalColumns Empty s JB T H Empty.elim Empty.elim)=0 := by
    simp only [ExceptionalColumns,Fintype.card_sigma,Fintype.sum_empty]
  have hae :
      (∑ i,Fintype.card (Seeds (m i) s q T))+
        (∑ r,Fintype.card (B6402RegularSystem.Tests (m (reg r)) s (br r) J (T+s*H)))+
        Fintype.card (ExceptionalRows Empty s JB T H Empty.elim)+
        Fintype.card (TotalSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
      Fintype.card (TotalSlots w W s q T J)+
        (∑ i,Fintype.card (Seeds (m i-k i) (s-1) q (T-H)))+
        Fintype.card (ExceptionalColumns Empty s JB T H Empty.elim Empty.elim) := by
    rw [exRows,exCols,add_zero,add_zero]
    exact surplus
  obtain ⟨u,v,n,td,pr,re,_⟩ := interpolate hw hs hH (le_refl JB) x y hy k m reg
    (Empty.elim : Empty→I) br Empty.elim fc F heq height hirr slope inv hirrK total fdeg ord exactOrd
    Empty.elim Empty.elim Empty.elim (fun x => x.elim) (fun x => x.elim)
    (fun x => x.elim) (fun x => x.elim) hae
  have deg := resultant_ordinate_cap F (source q T u) s J (fdeg 0) quartic.le td
  obtain ⟨E,ec,zd,_,cap⟩ := capture_from_solution hw hs x y reg (Empty.elim : Empty→I)
    k m b br Empty.elim Empty.elim (fun i hi => Or.inl (marks i hi))
    fc F heq height hirr slope inv quartic ord kreg regF
    u v n deg pr re Empty.elim (fun x => x.elim) (fun x => x.elim)
  refine ⟨_,E,n,deg,zd,ec,?_⟩
  intro z hz P Az pd root fit many forced
  have load := counted_load base extra boost A W pos ap R₀ T₀ Az m b hm hb Wcap many forced
  apply cap z hz P pd root
  refine load.trans_le (Finset.sum_le_sum ?_)
  intro i _
  by_cases h : i∈Az
  · simp only [ite_eq_left h,ite_eq_left ((fit i).mp h),le_refl]
  · simp only [ite_eq_right h,ite_eq_right (fun e => h ((fit i).mpr e)),le_refl]


/-- Capture after clearing the regular locator, using the realized fit sum. -/
theorem regular_capture_with_load {w W WF s q T H J : ℕ} (hw : 1<w) (hs : 1≤s) (hH : H≤T)
    (x : I↪K) (y : I→K[X]) (hy : ∀ i,(y i).natDegree≤q)
    (k m b : I→ℕ) (reg : R→I) (br : R→ℕ)
    (marks : ∀ i,b i≠0 → ∃ r,reg r=i ∧ br r=b i)
    (R₀ : Finset I) (extra : ℕ)
    (cover : ∀ i∈R₀,∃ r,reg r=i ∧ br r=extra)
    (fc : KerDIdx w WF 1→K[X]) (F : ContactPoly (Polynomial K))
    (heq : F=∑ e,cC (fc e)*kerDBasisPoly e.1) (height : mixed q F≤H)
    (hirr : Irreducible F) (slope : F.natDegree=1) (inv : contactDeriv F=0)
    (fweight : wdeg w F≤WF) (hwf : w-1≤WF)
    (hirrK : Irreducible (liftCRat F)) (total : totalDegree F=5)
    (quartic : (F.coeff 1).natDegree=4) (fdeg : ∀ j,(F.coeff j).natDegree≤5)
    (ord : ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
    (exactOrd : ∀ i,∃ a b,a+b=k i ∧ twCoeff (localized (x i) (y i) fc) a b≠0)
    (kreg : ∀ r,k (reg r)=2) (regF : ∀ r,evalXAt (F.coeff 1) (x (reg r))≠0)
    (surplus : (∑ i,Fintype.card (Seeds (m i) s q T))+
        (∑ r,Fintype.card (B6402RegularSystem.Tests (m (reg r)) s (br r) J (T+s*H)))+
        Fintype.card (TotalSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
      Fintype.card (TotalSlots w W s q T J)+
        (∑ i,Fintype.card (Seeds (m i-k i) (s-1) q (T-H)))) :
    ∃ (Q : BiPoly (Polynomial K)) (E : Finset K),Q≠0 ∧ Q.natDegree≤J+4*s ∧
      E.card≤Fintype.card R*H ∧ (∀ j a,((Q.coeff j).coeff a).natDegree≤T+s*H) ∧
      P64Caps.Weighted.weightedSupportDegree Q w+2*extra*R₀.card≤W+s*(WF-(w-1)) ∧
      (∀ i,resultantOrder (m i) (k i) s≤lineOrd Q (x i) (y i)+(if i∈R₀ then 2*extra else 0)) ∧
      ∀ z∉E,∀ (P : K[X]) (Az : Finset I),P.natDegree≤w → evalContact (evalZContact F z) P=0 →
        (∀ i,i∈Az ↔ P.eval (x i)=(y i).eval z) →
        (W < ∑ i, (if i∈Az then 2*m i else 2*b i)) →
        triEval Q z P=0 := by
  let JB := W/(w-1)
  have exRows : Fintype.card (ExceptionalRows Empty s JB T H Empty.elim)=0 := by
    simp only [ExceptionalRows,Fintype.card_sigma,Fintype.sum_empty]
  have exCols : Fintype.card (ExceptionalColumns Empty s JB T H Empty.elim Empty.elim)=0 := by
    simp only [ExceptionalColumns,Fintype.card_sigma,Fintype.sum_empty]
  have hae :
      (∑ i,Fintype.card (Seeds (m i) s q T))+
        (∑ r,Fintype.card (B6402RegularSystem.Tests (m (reg r)) s (br r) J (T+s*H)))+
        Fintype.card (ExceptionalRows Empty s JB T H Empty.elim)+
        Fintype.card (TotalSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
      Fintype.card (TotalSlots w W s q T J)+
        (∑ i,Fintype.card (Seeds (m i-k i) (s-1) q (T-H)))+
        Fintype.card (ExceptionalColumns Empty s JB T H Empty.elim Empty.elim) := by
    rw [exRows,exCols,add_zero,add_zero]
    exact surplus
  obtain ⟨u,v,n,td,pr,re,_⟩ := interpolate hw hs hH (le_refl JB) x y hy k m reg
    (Empty.elim : Empty→I) br Empty.elim fc F heq height hirr slope inv hirrK total fdeg ord exactOrd
    Empty.elim Empty.elim Empty.elim (fun x => x.elim) (fun x => x.elim)
    (fun x => x.elim) (fun x => x.elim) hae
  have deg := resultant_ordinate_cap F (source q T u) s J (fdeg 0) quartic.le td
  obtain ⟨Q',E,qn,qd,ec,zd,wt,ordQ,cap⟩ := cleared_from_solution hw hs x y reg (Empty.elim : Empty→I)
    R₀ extra k m b br Empty.elim Empty.elim cover (fun i hi => Or.inl (marks i hi))
    fc F heq height hirr slope inv fweight hwf quartic ord kreg regF
    u v n deg pr re Empty.elim (fun x => x.elim) (fun x => x.elim)
  exact ⟨Q',E,qn,qd,ec,zd,wt,ordQ,cap⟩

/-- Mixed total-degree capture with regular-locator clearing for P64 line-order pricing. -/
theorem regular_capture_cleared {w W WF s q T H J : ℕ} (hw : 1<w) (hs : 1≤s) (hH : H≤T)
    (x : I↪K) (y : I→K[X]) (hy : ∀ i,(y i).natDegree≤q)
    (k m b : I→ℕ) (reg : R→I) (br : R→ℕ)
    (marks : ∀ i,b i≠0 → ∃ r,reg r=i ∧ br r=b i)
    (R₀ T₀ : Finset I) (base extra boost A : ℕ) (pos : 0<base) (ap : 0<A)
    (cover : ∀ i∈R₀,∃ r,reg r=i ∧ br r=extra)
    (hm : ∀ i,m i=base+(if i∈R₀ then extra else 0)+(if i∈T₀ then boost else 0))
    (hb : ∀ i,b i=if i∈R₀ then extra else 0)
    (Wcap : W≤2*(base*A+extra*R₀.card+boost*T₀.card)-1)
    (fc : KerDIdx w WF 1→K[X]) (F : ContactPoly (Polynomial K))
    (heq : F=∑ e,cC (fc e)*kerDBasisPoly e.1) (height : mixed q F≤H)
    (hirr : Irreducible F) (slope : F.natDegree=1) (inv : contactDeriv F=0)
    (fweight : wdeg w F≤WF) (hwf : w-1≤WF)
    (hirrK : Irreducible (liftCRat F)) (total : totalDegree F=5)
    (quartic : (F.coeff 1).natDegree=4) (fdeg : ∀ j,(F.coeff j).natDegree≤5)
    (ord : ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
    (exactOrd : ∀ i,∃ a b,a+b=k i ∧ twCoeff (localized (x i) (y i) fc) a b≠0)
    (kreg : ∀ r,k (reg r)=2) (regF : ∀ r,evalXAt (F.coeff 1) (x (reg r))≠0)
    (surplus : (∑ i,Fintype.card (Seeds (m i) s q T))+
        (∑ r,Fintype.card (B6402RegularSystem.Tests (m (reg r)) s (br r) J (T+s*H)))+
        Fintype.card (TotalSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
      Fintype.card (TotalSlots w W s q T J)+
        (∑ i,Fintype.card (Seeds (m i-k i) (s-1) q (T-H)))) :
    ∃ (Q : BiPoly (Polynomial K)) (E : Finset K),Q≠0 ∧ Q.natDegree≤J+4*s ∧
      E.card≤Fintype.card R*H ∧ (∀ j a,((Q.coeff j).coeff a).natDegree≤T+s*H) ∧
      P64Caps.Weighted.weightedSupportDegree Q w+2*extra*R₀.card≤W+s*(WF-(w-1)) ∧
      (∀ i,resultantOrder (m i) (k i) s≤lineOrd Q (x i) (y i)+(if i∈R₀ then 2*extra else 0)) ∧
      ∀ z∉E,∀ (P : K[X]) (Az : Finset I),P.natDegree≤w → evalContact (evalZContact F z) P=0 →
        (∀ i,i∈Az ↔ P.eval (x i)=(y i).eval z) →
        A≤Az.card → T₀⊆Az →
        triEval Q z P=0 := by
  obtain ⟨Q,E,qn,qd,ec,zd,wt,ordQ,cap⟩ := regular_capture_with_load hw hs hH x y hy k m b reg br marks R₀ extra cover
    fc F heq height hirr slope inv fweight hwf hirrK total quartic fdeg ord exactOrd kreg regF surplus
  refine ⟨Q,E,qn,qd,ec,zd,wt,ordQ,?_⟩
  intro z hz P Az pd root fit many forced
  exact cap z hz P Az pd root fit (counted_load base extra boost A W pos ap R₀ T₀ Az m b hm hb Wcap many forced)

end ProximityPrize.SubmissionBinaryLower.B6407MixedTotal
