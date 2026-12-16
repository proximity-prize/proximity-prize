import ProximityPrize.SubmissionBinaryLower.H16TotalNativeFailure6407
import ProximityPrize.SubmissionBinaryLower.ZeroMiddleHybridProfile6407
import ProximityPrize.SubmissionBinaryLower.MixedGradedPricedCapture6407
import ProximityPrize.SubmissionBinaryLower.TotalDegreeBudgetBridge6407
set_option Elab.async false

-- merged module ZeroMiddleHybridClasses6407
section Merged_ZeroMiddleHybridClasses6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid

open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6402HardFactor
open B6407LabelFibre (exceptional)
open B6407GateOrdinary (count)
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

/-- Order zero, regular one, exceptional one, regular two, exceptional two,
and forced order three, in that order. -/
noncomputable def pointClass {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) : Fin 6 :=
  if f.k i=0 then 0 else if f.k i=1 then (if exceptional f i then 2 else 1) else
    if f.k i=2 then (if exceptional f i then 4 else 3) else 5

noncomputable def classSites {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (c : Fin 6) :=
  Finset.univ.filter fun i => pointClass f i=c

noncomputable def classCount {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (c : Fin 6) :=
  (classSites f c).card

def classOrder : Fin 6→ℕ := ![0,1,1,2,2,3]
def classMiss (p : Plan) : Fin 6→ℕ := ![0,p.r,p.u,p.b,p.v,0]
def classPrimary (p : Plan) : Fin 6→ℕ :=
  ![p.base,p.base+p.r,p.base+p.u,p.base+p.b,p.base+p.v,p.base+p.b+p.boost]

theorem classify_site {u₀ u₁ : I→K} {q : ℕ} (p : Plan) (f : Model u₀ u₁ q) (i : I)
    (cap : f.k i≤3) :
    classOrder (pointClass f i)=f.k i ∧ classMiss p (pointClass f i)=missed p f i ∧
      classPrimary p (pointClass f i)=primary p f i := by
  interval_cases v : f.k i <;> by_cases e : exceptional f i <;>
    simp [pointClass,classOrder,classMiss,classPrimary,primary,missed,v,e,add_assoc]

private theorem sum_fibers {J M : Type} [Fintype J] [Semiring M] (classes : J→Fin 6) (g : Fin 6→M) :
    (∑ i,g (classes i))=∑ c,((Finset.univ.filter fun i => classes i=c).card:M)*g c := by
  classical
  have h := (Finset.sum_fiberwise_eq_sum_filter' Finset.univ Finset.univ classes g).symm
  simpa only [Finset.mem_univ,Finset.filter_true,Finset.sum_const,nsmul_eq_mul] using h

theorem sum_class {M : Type} [Semiring M] {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q)
    (g : Fin 6→M) : (∑ i,g (pointClass f i))=∑ c,(classCount f c:M)*g c :=
  sum_fibers (pointClass f) g

theorem class_counts {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (cap : ∀ i,f.k i≤3) :
    classCount f 0=count f.k 0 ∧
    classCount f 1=(B6407LowTangent.regularOnes f).card ∧
    classCount f 2=(B6407BetaMarked.finiteOnes f).card ∧
    classCount f 3=(B6407MixedTotal.regular f).card ∧
    classCount f 4=B6407H16Total.exceptionalCount f ∧
    classCount f 5=count f.k 3 := by
  classical
  let E₂ : Finset I := Finset.univ.filter (fun i => f.k i=2 ∧ exceptional f i)
  have ex₂ : E₂.card=B6407H16Total.exceptionalCount f := by
    let two := Finset.univ.filter (fun i : I => f.k i=2)
    have eq := Finset.card_filter_add_card_filter_not (s:=two) (exceptional f)
    have a : two.filter (exceptional f)=E₂ := by simp only [two,E₂,Finset.filter_filter]
    have b : two.filter (fun i => ¬exceptional f i)=B6407MixedTotal.regular f := by
      simp only [two,B6407MixedTotal.regular,Finset.filter_filter]
    rw [a,b] at eq
    unfold B6407H16Total.exceptionalCount count
    change E₂.card=two.card-(B6407MixedTotal.regular f).card
    omega
  have p (i : I) (c : Fin 6) :
      pointClass f i=c ↔
        ![f.k i=0,f.k i=1 ∧ ¬exceptional f i,f.k i=1 ∧ exceptional f i,
          f.k i=2 ∧ ¬exceptional f i,f.k i=2 ∧ exceptional f i,f.k i=3] c := by
    have h := cap i
    fin_cases c <;> interval_cases k : f.k i <;> by_cases ex : exceptional f i <;>
      simp [pointClass,k,ex]
  have eq (c : Fin 6) :
      classSites f c=![Finset.univ.filter (fun i => f.k i=0),
        B6407LowTangent.regularOnes f,B6407BetaMarked.finiteOnes f,B6407MixedTotal.regular f,E₂,
        Finset.univ.filter (fun i => f.k i=3)] c := by
    fin_cases c <;>
      (simp only [classSites,B6407LowTangent.regularOnes,B6407BetaMarked.finiteOnes,
        B6407MixedTotal.regular,E₂,ite_true,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.head_cons]
       apply Finset.filter_congr
       intro i _
       exact p i _)
  unfold classCount count
  simp only [eq]
  exact ⟨rfl,rfl,rfl,rfl,ex₂,rfl⟩

end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid

end Merged_ZeroMiddleHybridClasses6407

-- merged module ZeroMiddleHybridDebt6407
section Merged_ZeroMiddleHybridDebt6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid

open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401ContactKerD B6402HardFactor B6402MixedDegree B6402PrimarySystem
open B6402LocalMoments B6402ExceptionalSystem B6407MixedGradedShear
open B6407TotalDegree (seeds_exact)
open B6407LabelFibre (exceptional)
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

def primaryDebt (p : Plan) (q H : ℕ) (c : Fin 6) : ℤ :=
  let m := classPrimary p c
  let a := m-classOrder c
  let T : ℤ := q*p.seed
  (rankKerD m p.s:ℤ)*(T+1)-q*localMoment m p.s-
    ((rankKerD a (p.s-1):ℤ)*(T-H+1)-q*localMoment a (p.s-1))

def regularDebt (p : Plan) (q H : ℕ) (c : Fin 6) : ℤ :=
  if c=1 ∨ c=3 then
    Fintype.card (B6402RegularSystem.Tests
      (classPrimary p c-(if c=1 then p.s else 0)) p.s (classMiss p c) p.J (q*p.seed+p.s*H))
  else 0

def tailBill (s J T H depth d : ℕ) : ℤ :=
  ∑ i∈Finset.range depth,(((s:ℤ)+3*i+1)*(d*((T:ℤ)+i*H+1)+((J:ℤ)+5*i+1)*H))

def tailDebt (p : Plan) (q H : ℕ) (c : Fin 6) : ℤ :=
  if c=2 then tailBill p.s (p.J+p.s) (q*p.seed) H p.u 4 else
  if c=4 then tailBill p.s (p.J+p.s) (q*p.seed) H p.v 1 else 0

def classDebt (p : Plan) (q H : ℕ) (n : Fin 6→ℕ) : ℤ :=
  ∑ c,(n c:ℤ)*(primaryDebt p q H c+regularDebt p q H c+tailDebt p q H c)

theorem tail_bill_bound (s J T H depth d : ℕ) (hT : H≤T) (hJ : d≤J) :
    (∑ i : Fin depth,(((testBox s J T H i.val).card:ℤ)-(auxBox s J T H d i.val).card))≤
      tailBill s J T H depth d := by
  unfold tailBill
  rw [←Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum
  intro i _
  unfold testBox auxBox
  rw [card_box,card_box]
  have h : H≤T+i.val*H := hT.trans (Nat.le_add_right ..)
  have j : d≤J+5*i.val := hJ.trans (Nat.le_add_right ..)
  push_cast [Nat.cast_sub h,Nat.cast_sub j]
  have nn : 0≤((s:ℤ)+3*(i:ℕ)+1)*((d:ℤ)*H) := by positivity
  nlinarith only [nn]

private theorem class_regular {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) (cap : f.k i≤3) :
    i∈regularSites f ↔ pointClass f i=1 ∨ pointClass f i=3 := by
  interval_cases k : f.k i <;> by_cases ex : exceptional f i <;> simp [regularSites,pointClass,k,ex]

private theorem class_exceptional {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) (cap : f.k i≤3) :
    i∈exceptionalSites f ↔ pointClass f i=2 ∨ pointClass f i=4 := by
  interval_cases k : f.k i <;> by_cases ex : exceptional f i <;> simp [exceptionalSites,pointClass,k,ex]

private theorem class_tail_values {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (i : I)
    (cap : f.k i≤3) (ex : i∈exceptionalSites f) :
    (pointClass f i=2 ∧ tailDegree f i=4) ∨ (pointClass f i=4 ∧ tailDegree f i=1) := by
  have h := (Finset.mem_filter.mp ex).2
  rcases h.1 with one|two
  · exact Or.inl ⟨by simp [pointClass,one,h.2],by simp [tailDegree,one]⟩
  · exact Or.inr ⟨by simp [pointClass,two,h.2],by simp [tailDegree,two]⟩

private theorem cast_sum_sub {J : Type*} [Fintype J] (a b : J→ℕ) :
    ((∑ i,a i:ℕ):ℤ)-(∑ i,b i:ℕ)=∑ i,((a i:ℤ)-b i) := by
  simp only [Nat.cast_sum,Finset.sum_sub_distrib]

theorem native_debt_le {u₀ u₁ : I→K} {q : ℕ} (p : Plan) (f : Model u₀ u₁ q)
    (cap : ∀ i,f.k i≤3) (H : ℕ) (hT : H≤q*p.seed) (Jroom : 4≤p.J+p.s)
    (roomA : ∀ i,q*(p.s+2*primary p f i)≤q*p.seed+1)
    (roomB : ∀ i,q*(p.s-1+2*(primary p f i-f.k i))≤q*p.seed-H+1) :
    let T := q*p.seed
    let R := ↥(regularSites f)
    let E := ↥(exceptionalSites f)
    ((∑ i,Fintype.card (Seeds (primary p f i) p.s q T):ℕ):ℤ)-
      (∑ i,Fintype.card (Seeds (primary p f i-f.k i) (p.s-1) q (T-H)):ℕ)+
      (∑ r : R,Fintype.card (B6402RegularSystem.Tests (primaryTest p f r.val) p.s (missed p f r.val) p.J
        (T+p.s*H)):ℕ)+
      Fintype.card (ExceptionalRows E p.s (p.J+p.s) T H (fun e => missed p f e.val))-
      Fintype.card (ExceptionalColumns E p.s (p.J+p.s) T H (fun e => missed p f e.val) (fun e => tailDegree f e.val)) ≤
      classDebt p q H (classCount f) := by
  classical
  let T := q*p.seed
  let R₀ := regularSites f
  let E₀ := exceptionalSites f
  let R := ↥R₀
  let E := ↥E₀
  have pFee (i : I) :
      (Fintype.card (Seeds (primary p f i) p.s q T):ℤ)-
        Fintype.card (Seeds (primary p f i-f.k i) (p.s-1) q (T-H))=primaryDebt p q H (pointClass f i) := by
    have A := seeds_exact (primary p f i) p.s q T (roomA i)
    have B := seeds_exact (primary p f i-f.k i) (p.s-1) q (T-H) (roomB i)
    obtain ⟨k,_,pri⟩ := classify_site p f i (cap i)
    unfold primaryDebt
    rw [k,pri]
    dsimp only [T] at A B ⊢
    zify [hT] at A B
    omega
  have rFee (i : I) (hi : i∈R₀) :
      (Fintype.card (B6402RegularSystem.Tests (primaryTest p f i) p.s (missed p f i) p.J (T+p.s*H)):ℤ)=
        regularDebt p q H (pointClass f i) := by
    have selection := (class_regular f i (cap i)).mp hi
    obtain ⟨o,m,pri⟩ := classify_site p f i (cap i)
    unfold regularDebt primaryTest
    rw [ite_eq_left selection,m,pri,←o]
    rcases selection with eq|eq <;> simp [eq,classOrder,T]
  have rZero (i : I) (hi : i∉R₀) : regularDebt p q H (pointClass f i)=0 := by
    exact ite_eq_right (fun h => hi ((class_regular f i (cap i)).mpr h))
  have eFee (i : I) (hi : i∈E₀) :
      tailBill p.s (p.J+p.s) T H (missed p f i) (tailDegree f i)=tailDebt p q H (pointClass f i) := by
    obtain ⟨_,m,_⟩ := classify_site p f i (cap i)
    rcases class_tail_values f i (cap i) hi with ⟨a,b⟩|⟨a,b⟩ <;>
      rw [←m,a,b] <;> simp [tailDebt,classMiss,T]
  have eZero (i : I) (hi : i∉E₀) : tailDebt p q H (pointClass f i)=0 := by
    have off : ¬(pointClass f i=2 ∨ pointClass f i=4) :=
      fun h => hi ((class_exceptional f i (cap i)).mpr h)
    simp [tailDebt,(not_or.mp off).1,(not_or.mp off).2]
  have regEq : ((∑ r : R,Fintype.card (B6402RegularSystem.Tests (primaryTest p f r.val) p.s (missed p f r.val) p.J
        (T+p.s*H)):ℕ):ℤ)=∑ i,regularDebt p q H (pointClass f i) := by
    simp only [Nat.cast_sum]
    rw [Finset.sum_coe_sort R₀
      (fun r : I => (Fintype.card (B6402RegularSystem.Tests (primaryTest p f r) p.s (missed p f r) p.J
        (T+p.s*H)):ℤ))]
    calc
      _=∑ i∈R₀,regularDebt p q H (pointClass f i) := Finset.sum_congr rfl rFee
      _=_ := Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => rZero i hi)
  have exLe : (Fintype.card (ExceptionalRows E p.s (p.J+p.s) T H (fun e => missed p f e.val)):ℤ)-
      Fintype.card (ExceptionalColumns E p.s (p.J+p.s) T H (fun e => missed p f e.val) (fun e => tailDegree f e.val)) ≤
        ∑ i,tailDebt p q H (pointClass f i) := by
    simp only [ExceptionalRows,ExceptionalColumns,Fintype.card_sigma,Fintype.card_coe,Nat.cast_sum,
      ←Finset.sum_sub_distrib]
    calc
      _≤∑ i : E,tailDebt p q H (pointClass f i.val) := by
        apply Finset.sum_le_sum
        intro i _
        apply (tail_bill_bound p.s (p.J+p.s) T H _ _ hT
          ((show tailDegree f i.val≤4 by unfold tailDegree; split_ifs <;> decide).trans Jroom)).trans
        rw [eFee i.val i.property]
      _ = ∑ i∈E₀,tailDebt p q H (pointClass f i) :=
        Finset.sum_coe_sort E₀ (fun i : I => tailDebt p q H (pointClass f i))
      _=_ := Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => eZero i hi)
  have pEq : ((∑ i,Fintype.card (Seeds (primary p f i) p.s q T):ℕ):ℤ)-
      (∑ i,Fintype.card (Seeds (primary p f i-f.k i) (p.s-1) q (T-H)):ℕ)=
      ∑ i,primaryDebt p q H (pointClass f i) := by
    rw [cast_sum_sub]
    exact Finset.sum_congr rfl (fun i _ => pFee i)
  dsimp only
  dsimp only [T] at pEq regEq exLe
  rw [pEq,regEq]
  unfold classDebt
  rw [←sum_class f (fun c => primaryDebt p q H c+regularDebt p q H c+tailDebt p q H c)]
  simp only [Finset.sum_add_distrib]
  linarith only [exLe]

end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid

end Merged_ZeroMiddleHybridDebt6407
