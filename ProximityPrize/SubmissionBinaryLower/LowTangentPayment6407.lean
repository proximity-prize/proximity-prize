import ProximityPrize.SubmissionBinaryLower.LowTangentNative6407
import ProximityPrize.SubmissionBinaryLower.LowTangent6410
import ProximityPrize.SubmissionBinaryLower.TangentGenericSupply6407
import ProximityPrize.SubmissionBinaryLower.BetaMarkedProfile6407
import ProximityPrize.SubmissionBinaryLower.NativeDenominatorProtocol6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceLowRepresentative6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407LowTangent

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY Ndom)
open B6401ContactKerD B6401QuotInterp B6402HardFactor B6402MixedDegree B6407Table4Common
open B6407NativeLabelAssembly B6407TangentInterpolation B6410TangentPrice B6407TerminalResultant
open B6407GradedTailBox (InBox Box box_pow exists_interpolant_with_tail_boxes)
open B6407GradedTailSource (Columns poly polyLinear poly_injective poly_degree poly_solve_degrees shifted_seed_cap)
open B6407GradedTailInterpolation (OrdRows ord_row_count order_from_rows)
open B6407OffPlaneTangent (initial initial_coeff initial_degree)
open B6407LabelFibre (exceptional)
open B6407HybridP64 (A linePow eval_linePow)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 7000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => FractionRing K[X]

noncomputable def zeroSites {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) : Finset I :=
  Finset.univ.filter (fun i => f.k i=0)

noncomputable def regularOnes {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) : Finset I :=
  Finset.univ.filter (fun i => f.k i=1 ∧ ¬exceptional f i)

def TangentCeiling {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) : Prop :=
  6*(zeroSites f).card+3*(regularOnes f).card≤49385

private theorem complement_card {ι : Type*} [Fintype ι] [DecidableEq ι] (s : Finset ι) :
    Fintype.card {i : ι // i∉s}+s.card=Fintype.card ι := by
  have h := Fintype.card_congr (Equiv.sumCompl (fun i => i∈s))
  rw [Fintype.card_sum,Fintype.card_coe,add_comm] at h
  exact h

private def witnessLT (q : ℕ) : B6407IntFarkas.CapWitness :=
  if q=1 then ⟨true,552,8849254428,300,238,432653,6730012124,8849412665,0,0⟩ else ⟨true,552,8849254428,300,238,432653,6730012124,17698825330,0,0⟩

private theorem p64_priced (q : ℕ) (hq : q=1 ∨ q=2) :
    Binary6407NativeCaps.allowance 14000 ordinate spatial 115233999 q (seed q)
      (4990000000000000000*q) (witnessLT q)=true := by
  rcases hq with rfl|rfl <;> decide +kernel

private theorem reserved_room {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) :
    4990000000000000000*q≤5000000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q := by
  unfold escapeReserve denominatorReserve
  omega

private theorem filtered_sum_lt {ι : Type*} [Fintype ι] (p : ι→Prop) [DecidablePred p]
    (f : ι→ℕ) : (∑ i : {i // p i},f i.val)=∑ i : ι,if p i then f i else 0 := by
  let e := Equiv.sumCompl p
  have h := Fintype.sum_equiv e (fun s => Sum.elim (fun i : {i // p i} => f i.val)
    (fun _ : {i // ¬p i} => 0) s) (fun i => if p i then f i else 0) (by
      intro s
      cases s with
      | inl i => simp [e,Equiv.sumCompl_apply_inl,i.property]
      | inr i => simp [e,Equiv.sumCompl_apply_inr,i.property])
  simpa only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Finset.sum_const_zero,add_zero] using h

private theorem count_split_lt {ι : Type*} [Fintype ι] (p : ι→Prop) [DecidablePred p]
    (f : ι→ℕ) :
    (∑ i : {i // ¬p i},f i.val)+(∑ i : {i // p i},f i.val)=∑ i,f i := by
  rw [filtered_sum_lt,filtered_sum_lt,←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by by_cases h : p i <;> simp [h]

private noncomputable def initialLM_lt (m : ℕ) : BiPoly (Polynomial K)→ₗ[K]Polynomial K[X] where
  toFun := fun p => initial p m
  map_add' a b := by
    simp only [initial,coeff_add,map_add,Finset.sum_add_distrib]
  map_smul' a b := by
    simp only [initial,Polynomial.coeff_smul,smul_monomial,Finset.smul_sum,RingHom.id_apply]

private theorem jet_box_lt {w q W T d : ℕ} (v : Columns w q W T d→K)
    (x : K) (y : K[X]) (hy : y.natDegree≤q) (seed : q*d≤T) (k : ℕ) :
    InBox (initial (P64LineOrder.lineShift (poly v) x y) k) k T := by
  refine ⟨initial_degree _ _,?_⟩
  intro j
  rw [initial_coeff]
  split_ifs
  · exact (shifted_seed_cap v x y hy seed j (k-j)).trans (Nat.sub_le _ _)
  · simp

private theorem boxed_ext_lt {D H : ℕ} {P Q : Polynomial K[X]}
    (p : InBox P D H) (q : InBox Q D H)
    (same : ∀ j : Fin (D+1),∀ a : Fin (H+1),(P.coeff j.val).coeff a.val=(Q.coeff j.val).coeff a.val) :
    P=Q := by
  apply Polynomial.ext
  intro j
  by_cases high : D<j
  · rw [coeff_eq_zero_of_natDegree_lt (p.1.trans_lt high),coeff_eq_zero_of_natDegree_lt (q.1.trans_lt high)]
  apply Polynomial.ext
  intro a
  by_cases h : H<a
  · rw [coeff_eq_zero_of_natDegree_lt ((p.2 j).trans_lt h),coeff_eq_zero_of_natDegree_lt ((q.2 j).trans_lt h)]
  exact same ⟨j,by omega⟩ ⟨a,by omega⟩

private theorem interpolate_with_variable_orders_weighted {J : Type*} [Fintype J] [DecidableEq J]
    {w q W T d m H : ℕ}
    (x : J→K) (y : J→K[X]) (hy : ∀ i,(y i).natDegree≤q)
    (E : Finset J) (r : J→ℕ) (tangent : J→Polynomial K[X])
    (nonzero : ∀ i∈E,tangent i≠0) (bounded : ∀ i∈E,InBox (tangent i) (r i) H)
    (span : w*d≤W) (seed : q*d≤T) (height : H*m≤T)
    (fee : Fintype.card {i : J // i∉E}*B6407TangentInterpolation.ordinaryCost m q T+
        E.card*B6407TangentInterpolation.markedCost m T <
      Fintype.card (Columns w q W T d)+(∑ i : E,B6407TangentInterpolation.multiplierGain m (r i.val) T H)) :
    ∃ G : BiPoly (Polynomial K),G≠0 ∧ G.natDegree≤d ∧
      (∀ j i,((G.coeff j).coeff i).natDegree≤T) ∧
      (∀ z (P : K[X]),P.natDegree≤w → (BCHKSSubstitutionVanish.triEval G z P).natDegree≤W) ∧
      P64Caps.Weighted.weightedSupportDegree G w≤W ∧
      (∀ i∉E,P64LineOrder.OrdGE G (x i) (y i) m) ∧
      (∀ i∈E,P64LineOrder.OrdGE G (x i) (y i) (m-m/(r i+1))) ∧
      ∀ i∈E,∀ k<m,(tangent i)^(m-k)∣initial (P64LineOrder.lineShift G (x i) (y i)) k := by
  classical
  let C₀ := Columns w q W T d
  let good := {i : J // i∉E}
  let active (i : E) (k : Fin m) := r i.val*(m-k.val)≤k.val
  let low (i : E) := {k : Fin m // ¬active i k}
  let high (i : E) := {k : Fin m // active i k}
  let Lidx := Σ i : E,high i
  let R₀ := OrdRows (fun _ : good => m) q T
  let R₁ := Σ ik : (Σ i : E,low i), Box ik.2.val.val T
  let shifted (i : J) : (C₀→K)→ₗ[K]BiPoly (Polynomial K) :=
    (P64C6Flat.lineShiftLM (x i) (y i)).comp (polyLinear w q W T d)
  let O : (C₀→K)→ₗ[K]((R₀ ⊕ R₁)→K) :=
    { toFun := fun v row => match row with
        | .inl ⟨i,j,k,a⟩ => (((shifted i.val v).coeff j.val).coeff k.val).coeff a.val
        | .inr ⟨ik,j,a⟩ => ((initial (shifted ik.1.val v) ik.2.val.val).coeff j.val).coeff a.val
      map_add' := fun u v => by
        funext row
        rcases row with ⟨i,j,k,a⟩|⟨ik,j,a⟩
        · simp only [map_add,coeff_add,Pi.add_apply]
        · simp only [map_add,initial,coeff_add,Finset.sum_add_distrib,Pi.add_apply]
      map_smul' := fun b v => by
        funext row
        rcases row with ⟨i,j,k,a⟩|⟨ik,j,a⟩
        · simp only [map_smul,Polynomial.coeff_smul,Pi.smul_apply,RingHom.id_apply]
        · change (((initialLM_lt ik.2.val.val) (shifted ik.1.val (b • v))).coeff j.val).coeff a.val =
            b • (((initialLM_lt ik.2.val.val) (shifted ik.1.val v)).coeff j.val).coeff a.val
          simp only [map_smul,Polynomial.coeff_smul,RingHom.id_apply] }
  let k (j : Lidx) := j.2.val.val
  let d₁ (j : Lidx) := r j.1.val*(m-k j)
  let h₁ (j : Lidx) := H*(m-k j)
  let D (j : Lidx) := k j-d₁ j
  let ZH (j : Lidx) := T-h₁ j
  let jet (j : Lidx) := (initialLM_lt (k j)).comp (shifted j.1.val)
  let tail (j : Lidx) := (tangent j.1.val)^(m-k j)
  have dx (j : Lidx) : D j+d₁ j=k j := Nat.sub_add_cancel j.2.property
  have hx (j : Lidx) : ZH j+h₁ j=T :=
    Nat.sub_add_cancel ((Nat.mul_le_mul_left H (Nat.sub_le _ _)).trans height)
  have hcap (j : Lidx) : InBox (tail j) (d₁ j) (h₁ j) := by
    simpa only [tail,d₁,h₁,mul_comm] using box_pow (bounded j.1.val j.1.property) (m-k j)
  have jcap (j : Lidx) (v : C₀→K) : InBox (jet j v) (D j+d₁ j) (ZH j+h₁ j) := by
    rw [dx,hx]
    exact jet_box_lt v (x j.1.val) (y j.1.val) (hy j.1.val) seed (k j)
  have card₀ : Fintype.card R₀=Fintype.card good*B6407TangentInterpolation.ordinaryCost m q T := by
    rw [ord_row_count]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,B6407TangentInterpolation.ordinaryCost]
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => (m-j)*(T-q*j+1)) m]
  have card₁ : Fintype.card R₁=∑ i : E,∑ j : low i,(j.val.val+1)*(T+1) := by
    simp only [R₁,Fintype.card_sigma,Fintype.sum_sigma,Fintype.card_prod,Fintype.card_fin]
  have cost : (∑ j : Lidx,(D j+d₁ j+1)*(ZH j+h₁ j+1))=
      ∑ i : E,∑ j : high i,(j.val.val+1)*(T+1) := by
    simp only [dx,hx,k,Lidx,Fintype.sum_sigma]
  have gain : (∑ j : Lidx,(D j+1)*(ZH j+1))=∑ i : E,B6407TangentInterpolation.multiplierGain m (r i.val) T H := by
    simp only [D,ZH,d₁,h₁,k,Lidx,Fintype.sum_sigma,B6407TangentInterpolation.multiplierGain]
    apply Finset.sum_congr rfl
    intro i _
    exact filtered_sum_lt (active i)
      (fun j : Fin m => (j.val-r i.val*(m-j.val)+1)*(T-H*(m-j.val)+1))
  have total : (∑ i : E,∑ j : low i,(j.val.val+1)*(T+1))+
      (∑ i : E,∑ j : high i,(j.val.val+1)*(T+1))=E.card*B6407TangentInterpolation.markedCost m T := by
    rw [←Finset.sum_add_distrib]
    have eq : (∑ i : E,((∑ j : low i,(j.val.val+1)*(T+1))+(∑ j : high i,(j.val.val+1)*(T+1)))) =
        ∑ _i : E,∑ j : Fin m,(j.val+1)*(T+1) := by
      exact Finset.sum_congr rfl (fun i _ => count_split_lt (active i) (fun j => (j.val+1)*(T+1)))
    rw [eq]
    simp only [B6407TangentInterpolation.markedCost,Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,Nat.cast_id]
  have sc : Fintype.card (R₀⊕R₁)+(∑ j : Lidx,(D j+d₁ j+1)*(ZH j+h₁ j+1)) <
      Fintype.card C₀+(∑ j : Lidx,(D j+1)*(ZH j+1)) := by
    rw [Fintype.card_sum,card₀,card₁,cost,gain,add_assoc,total]
    exact fee
  obtain ⟨u,un,oo,jj⟩ := exists_interpolant_with_tail_boxes O jet tail D ZH d₁ h₁
    (fun j => pow_ne_zero _ (nonzero _ j.1.property)) hcap jcap sc
  have low_zero (i : J) (hi : i∈E) (l : ℕ) (lm : l<m) (ac : ¬r i*(m-l)≤l) :
      initial (P64LineOrder.lineShift (poly u) (x i) (y i)) l=0 := by
    let t : Fin m := ⟨l,lm⟩
    apply boxed_ext_lt (jet_box_lt u (x i) (y i) (hy i) seed l) (by constructor <;> simp)
    intro j b
    have row := congrFun oo (.inr ⟨⟨⟨i,hi⟩,⟨t,ac⟩⟩,j,b⟩)
    change ((initial (P64LineOrder.lineShift (poly u) (x i) (y i)) l).coeff j.val).coeff b.val=0 at row
    simpa only [coeff_zero] using row
  have zero : poly (0 : C₀→K)=0 := (polyLinear w q W T d).map_zero
  refine ⟨poly u,fun h => un (poly_injective w q W T d (h.trans zero.symm)),poly_degree u,
    (poly_solve_degrees u span).1,?_,?_,?_,?_,?_⟩
  · intro z P pd
    exact BCHKSSubstitutionVanish.triEval_natDegree_le_of_weighted_X_cap _ z P w W pd
      (poly_solve_degrees u span).2
  · unfold P64Caps.Weighted.weightedSupportDegree
    apply Finset.sup_le
    intro j hj
    have hne : (poly u).coeff j ≠ 0 := Polynomial.mem_support_iff.mp hj
    have hd := (poly_solve_degrees u span).2 j ((poly u).coeff j).natDegree
      (by rw [Polynomial.coeff_natDegree]; exact Polynomial.leadingCoeff_ne_zero.mpr hne)
    exact hd
  · intro i ni a j aj
    apply Polynomial.ext
    intro b
    rw [coeff_zero]
    by_cases big : T-q*j<b
    · exact coeff_eq_zero_of_natDegree_lt ((shifted_seed_cap u (x i) (y i) (hy i) seed j a).trans_lt big)
    · have jl : j<m := by omega
      have al : a<m-j := by omega
      have bl : b<T-q*j+1 := by omega
      let jdx : R₀ := ⟨⟨i,ni⟩,⟨j,jl⟩,⟨a,al⟩,⟨b,bl⟩⟩
      exact congrFun oo (.inl jdx)
  · intro i hi a j small
    have z := low_zero i hi (a+j) (small.trans_le (Nat.sub_le _ _)) (inactive_below_marked_order m (r i) (a+j) small)
    have e := congrArg (fun p : Polynomial K[X] => p.coeff j) z
    rw [initial_coeff,if_pos (by omega : j≤a+j),show a+j-j=a by omega,coeff_zero] at e
    exact e
  · intro i hi l lm
    let t : Fin m := ⟨l,lm⟩
    by_cases ac : active ⟨i,hi⟩ t
    · exact jj (⟨⟨i,hi⟩,⟨t,ac⟩⟩ : Lidx)
    · rw [low_zero i hi l lm ac]
      exact dvd_zero _

theorem regular_one_count {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) :
    (regularOnes f).card=B6407GateOrdinary.count f.k 1-(B6407BetaMarked.finiteOnes f).card := by
  classical
  let allOnes := Finset.univ.filter (fun i : I => f.k i=1)
  have h := Finset.card_filter_add_card_filter_not (s:=allOnes) (exceptional f)
  have e₀ : allOnes.filter (exceptional f)=B6407BetaMarked.finiteOnes f := by
    simp only [allOnes,B6407BetaMarked.finiteOnes,Bool.true_eq,ite_true,Finset.filter_filter]
  have e₁ : allOnes.filter (fun i => ¬exceptional f i)=regularOnes f := by
    simp only [allOnes,regularOnes,Finset.filter_filter]
  rw [e₀,e₁] at h
  change (B6407BetaMarked.finiteOnes f).card+(regularOnes f).card=B6407GateOrdinary.count f.k 1 at h
  omega

private theorem fee_of_two_classes {J : Type} [Fintype J] [DecidableEq J]
    (zeros ones : Finset J) (dis : Disjoint zeros ones)
    (g : J→ℕ) (g₀ g₁ ord mark cols N : ℕ)
    (index : Fintype.card J=N)
    (h₀ : ∀ i∈zeros,g i=g₀) (h₁ : ∀ i∈ones,g i=g₁)
    (price : (N-(zeros.card+ones.card))*ord+(zeros.card+ones.card)*mark <
      cols+zeros.card*g₀+ones.card*g₁) :
    let E := zeros∪ones
    Fintype.card {i : J // i∉E}*ord+E.card*mark<cols+∑ i : E,g i.val := by
  let E := zeros∪ones
  have es : E.card=zeros.card+ones.card := Finset.card_union_of_disjoint dis
  have cc := complement_card E
  rw [index,es] at cc
  have cb : Fintype.card {i : J // i∉E}=N-(zeros.card+ones.card) := by omega
  have s : (∑ i : E,g i.val)=zeros.card*g₀+ones.card*g₁ := by
    rw [Finset.sum_coe_sort E g,Finset.sum_union dis]
    have z : (∑ i∈zeros,g i)=zeros.card*g₀ := by
      calc
        _=∑ _i∈zeros,g₀ := Finset.sum_congr rfl (fun i hi => h₀ i hi)
        _=_ := by simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id]
    have o : (∑ i∈ones,g i)=ones.card*g₁ := by
      calc
        _=∑ _i∈ones,g₁ := Finset.sum_congr rfl (fun i hi => h₁ i hi)
        _=_ := by simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id]
    rw [z,o]
  change Fintype.card {i : J // i∉E}*ord+E.card*mark<cols+∑ i : E,g i.val
  rw [cb,es,s,←Nat.add_assoc]
  exact price

private theorem cols_eq_card_aux (w q W T d : ℕ) :
    (∑ j∈Finset.range (d+1),(W-w*j+1)*(T-q*j+1)) =
      Fintype.card (B6407GradedTailSource.Columns w q W T d) := by
  unfold B6407GradedTailSource.Columns
  simp only [Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
  exact (Fin.sum_univ_eq_sum_range (fun j => (W - w * j + 1) * (T - q * j + 1)) (d + 1)).symm

private theorem cols_eq_card (q : ℕ) :
    B6410TangentPrice.cols q =
      Fintype.card (B6407GradedTailSource.Columns wY q spatial (seed q) ordinate) :=
  cols_eq_card_aux wY q spatial (seed q) ordinate

theorem payment_of_large_tangent_charge {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q)
    (hq : q=1 ∨ q=2) (window : ResidualWindow f)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (native : ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
    {z : K} (d : NativeAt f z (P z) (Az z)) (clean : LowerJetsStable f z)
    (s : KerD45Syzygy d.D) (p0 : s.P0=0)
    (R T : L) (normal : (d.D.f1.map planeMap).eval (planeValue s) / planeMap (d.D.gj 2) =
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (many : ¬TangentCeiling f) :
    FamilyPayment u₀ u₁ q S P Az (5000000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q) := by
  classical
  have hbig : 49386≤6*(zeroSites f).card+3*(regularOnes f).card := by
    unfold TangentCeiling at many
    omega
  obtain ⟨c₀,hc₀,c₁,hc₁,hch,hsumc⟩ := B6410TangentPrice.select_counts (zeroSites f).card (regularOnes f).card hbig
  obtain ⟨zeros,hzsub,hzcard⟩ := Finset.exists_subset_card_eq hc₀
  obtain ⟨ones,hosub,hocard⟩ := Finset.exists_subset_card_eq hc₁
  have zj (i : I) (h : i∈zeros) : f.k i=0 := (Finset.mem_filter.mp (hzsub h)).2
  have oj (i : I) (h : i∈ones) : f.k i=1 := (Finset.mem_filter.mp (hosub h)).2.1
  have dj : Disjoint zeros ones := Finset.disjoint_left.mpr (fun i hz ho =>
    (by decide : (0:ℕ)≠1) ((zj i hz).symm.trans (oj i ho)))
  let E := zeros∪ones
  have hEtotal : zeros.card+ones.card≤2097152 := by
    rw [←Finset.card_union_of_disjoint dj]
    exact (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
  have hfee :
      Fintype.card {i : I // i∉E}*B6407TangentInterpolation.ordinaryCost B6410TangentPrice.multiplicity q (seed q)+
        E.card*B6407TangentInterpolation.markedCost B6410TangentPrice.multiplicity (seed q) <
      Fintype.card (B6407GradedTailSource.Columns wY q spatial (seed q) ordinate)+
        ∑ i : E,B6407TangentInterpolation.multiplierGain B6410TangentPrice.multiplicity (cutoff f i.val+1) (seed q) (coeffCap q) := by
    have hsur := mixed_price_surplus q zeros.card ones.card hq hEtotal (by rw [hzcard,hocard]; exact hch)
    rw [cols_eq_card q] at hsur
    exact fee_of_two_classes zeros ones dj
      (fun i => B6407TangentInterpolation.multiplierGain B6410TangentPrice.multiplicity (cutoff f i+1) (seed q) (coeffCap q))
      (B6407TangentInterpolation.multiplierGain B6410TangentPrice.multiplicity 1 (seed q) (coeffCap q))
      (B6407TangentInterpolation.multiplierGain B6410TangentPrice.multiplicity 3 (seed q) (coeffCap q))
      _ _ _ 2097152 BinaryLargeGap.index_card
      (fun i hi => by simp only [cutoff,zj i hi,ite_true,zero_add])
      (fun i hi => by simp only [cutoff,oj i hi,one_ne_zero,ite_false])
      hsur
  let y := linePow u₀ u₁ q
  have prop (i : I) (hi : i∈E) : siteTangent f i≠0 ∧ SiteOrder f i := by
    apply native_site d clean s p0 R T normal
    rcases Finset.mem_union.mp hi with hz|ho
    · exact Or.inl (Finset.mem_filter.mp (hzsub hz)).2
    · exact Or.inr (Finset.mem_filter.mp (hosub ho)).2
  have box (i : I) : InBox (siteTangent f i) (cutoff f i+1) (coeffCap q) :=
    tangentAt_box f.F _ _ q _ _ (window.height.le.trans (Nat.mul_le_mul_right q (by decide)))
      (B6407HybridP64.linePow_natDegree_le u₀ u₁ q i)
  obtain ⟨G,gn,gd,sz,sp,gwt,ord,mord,jets⟩ := interpolate_with_variable_orders_weighted
    (w:=wY) (q:=q) (W:=spatial) (T:=seed q) (d:=ordinate) (m:=B6410TangentPrice.multiplicity) (H:=coeffCap q)
    BinaryIRSProfile.domain y (B6407HybridP64.linePow_natDegree_le u₀ u₁ q)
    E (fun i => cutoff f i+1) (siteTangent f)
    (fun i hi => (prop i hi).1) (fun i _ => box i)
    (by decide) (by unfold seed ordinate; omega) (by unfold coeffCap seed B6410TangentPrice.multiplicity; omega) hfee
  have root (z : K) (hz : z∈S) : BCHKSSubstitutionVanish.triEval G z (P z)=0 := by
    obtain ⟨b⟩ := native z hz
    have pd : (P z).natDegree≤wY := b.message ▸ b.D.hPdeg
    have pa : A≤(Az z).card := b.fitSet ▸ b.D.hAz_card
    have fits (i : I) (hi : i∈Az z) : (P z).eval (BinaryIRSProfile.domain i)=(y i).eval z := by
      rw [show (y i).eval z=u₀ i+z^q*u₁ i from eval_linePow ..,←b.message,←b.received]
      apply (b.fullFits i).mp
      rwa [b.fitSet]
    exact B6407TangentInterpolation.capture BinaryIRSProfile.domain y G z (P z) B6410TangentPrice.multiplicity spatial (Az z) E
      (siteTangent f) fits ord jets
      (fun i hi hit => tangent_roots b i (prop i hi).2 hit)
      (sp z (P z) pd) ((by decide : spatial<B6410TangentPrice.multiplicity*A).trans_le (Nat.mul_le_mul_left _ pa))
  have deficit (z : K) (hz : z∈S) :
      (P64Caps.Weighted.weightedSupportDegree G wY:ℤ)-
        (∑ i∈Az z,(P64LineOrder.lineOrd G (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ))+
        2*(14000:ℤ)*((Az z).card-1481466)≤115233999 := by
    have lo_each (i : I) (_ : i∈Az z) :
        (28000:ℤ)-(if i∈zeros then (14000:ℤ) else 0)-(if i∈ones then (7000:ℤ) else 0) ≤
          (P64LineOrder.lineOrd G (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ) := by
      by_cases hiE : i∈E
      · have hord := (P64LineOrder.ordGE_iff gn (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)
          (B6410TangentPrice.multiplicity - B6410TangentPrice.multiplicity / (cutoff f i + 1 + 1))).mp (mord i hiE)
        rcases Finset.mem_union.mp hiE with hiz|hio
        · have hni : i∉ones := fun ho => Finset.disjoint_left.mp dj hiz ho
          have hcut : cutoff f i = 0 := by simp [cutoff, zj i hiz]
          rw [hcut] at hord
          simp only [hiz, hni, ite_true, ite_false, sub_zero]
          have hval : B6410TangentPrice.multiplicity - B6410TangentPrice.multiplicity / (0 + 1 + 1) = 14000 := by decide
          rw [hval] at hord
          omega
        · have hnz : i∉zeros := fun hz' => Finset.disjoint_left.mp dj hz' hio
          have hcut : cutoff f i = 2 := by simp [cutoff, oj i hio]
          rw [hcut] at hord
          simp only [hnz, hio, ite_true, ite_false, sub_zero]
          have hval : B6410TangentPrice.multiplicity - B6410TangentPrice.multiplicity / (2 + 1 + 1) = 21000 := by decide
          rw [hval] at hord
          omega
      · have hnz : i∉zeros := fun h => hiE (Finset.mem_union_left _ h)
        have hno : i∉ones := fun h => hiE (Finset.mem_union_right _ h)
        have hord := (P64LineOrder.ordGE_iff gn (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)
          B6410TangentPrice.multiplicity).mp (ord i hiE)
        simp only [hnz, hno, ite_false, sub_zero]
        exact_mod_cast hord
    have hsum := Finset.sum_le_sum lo_each
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_ite,
      Finset.sum_const_zero, add_zero] at hsum
    have hzle : ((Az z).filter (fun i => i∈zeros)).card ≤ c₀ := by
      rw [←hzcard]
      exact Finset.card_le_card fun i hi => (Finset.mem_filter.mp hi).2
    have hole : ((Az z).filter (fun i => i∈ones)).card ≤ c₁ := by
      rw [←hocard]
      exact Finset.card_le_card fun i hi => (Finset.mem_filter.mp hi).2
    have hwt : (P64Caps.Weighted.weightedSupportDegree G wY:ℤ)≤(41481047999:ℤ) := by exact_mod_cast gwt
    have hzZ : (((Az z).filter (fun i => i∈zeros)).card:ℤ) ≤ (c₀:ℤ) := by exact_mod_cast hzle
    have hoZ : (((Az z).filter (fun i => i∈ones)).card:ℤ) ≤ (c₁:ℤ) := by exact_mod_cast hole
    have hscZ : 2*(c₀:ℤ)+(c₁:ℤ)≤(16462:ℤ) := by exact_mod_cast hsumc
    linarith only [hsum, hwt, hzZ, hoZ, hscZ]
  let c := 4990000000000000000*q
  have ticket : SliceTicket u₀ u₁ q S P Az c :=
    SliceTicket.lineOrder G 14000 ordinate (seed q) spatial 115233999 (witnessLT q)
      (p64_priced q hq) gn gd sz gwt root deficit
  refine ⟨∅,1,fun _ => S,fun _ => c,fun _ => le_rfl,?_,fun _ => ticket,?_⟩
  · exact fun z hz => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,hz⟩)
  · simpa only [Finset.card_empty,zero_add,Fin.sum_univ_one] using reserved_room f

theorem payment_or_ceiling {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q)
    (hq : q=1 ∨ q=2) (window : ResidualWindow f)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (native : ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
    {z : K} (d : NativeAt f z (P z) (Az z)) (clean : LowerJetsStable f z)
    (s : KerD45Syzygy d.D) (p0 : s.P0=0)
    (R T : L) (normal : (d.D.f1.map planeMap).eval (planeValue s) / planeMap (d.D.gj 2) =
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4) :
    FamilyPayment u₀ u₁ q S P Az (5000000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q) ∨
    TangentCeiling f :=
  (Classical.em (TangentCeiling f)).elim Or.inr
    (fun many => Or.inl (payment_of_large_tangent_charge f hq window S P Az native d clean s p0 R T normal many))

theorem native_ceiling {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az) (low : LowRepresentative d)
    (small : TangentCeiling f) :
    6*d.D.n0+3*(d.D.n1-(B6407NativePlace.nativeFiniteOneSites d.D).card)≤49385 := by
  have cap (i : I) : f.k i≤3 := d.orders ▸ low.orderCap i
  obtain ⟨n0,n1,_,_⟩ := B6407GateOrdinary.same_counts d cap
  rw [n0,n1,(B6407NativePlace.native_representative_marker_sites d).1]
  unfold TangentCeiling at small
  rw [regular_one_count] at small
  exact small

end ProximityPrize.SubmissionBinaryLower.B6407LowTangent
