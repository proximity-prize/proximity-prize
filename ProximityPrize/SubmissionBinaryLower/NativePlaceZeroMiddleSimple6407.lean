import ProximityPrize.SubmissionBinaryLower.NativePlaceLowRepresentative6407
import ProximityPrize.SubmissionBinaryLower.ZeroMiddleBootstrapNative6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6401Params B6401FactorBound B6402HardFactor
open B6407Table4Common B6407Table4Common.KerD45Data B6407NativeLabelAssembly
open B6407ExteriorNative B6407ExteriorHasse B6407ZeroMiddle B6407P0Profile
open B6407ScaledShearPullback ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option maxHeartbeats 3200000
set_option maxRecDepth 7000
set_option Elab.async false

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation "j" => (algebraMap K L)
local notation (priority := high) "X" => Polynomial.X

private theorem zero_middle_free_at_leading_root (D : KerD45Data) (i : I) (mid : D.gj 1=0)
    (pos : 1≤D.k i) (a : (D.gj 2).eval (BinaryIRSProfile.domain i)=0) :
    (D.gj 0).eval (BinaryIRSProfile.domain i)=0 := by
  have e : (X-C (BinaryIRSProfile.domain i))^1∣
      D.gj 2*(C (D.y i))^4+D.gj 0 :=
    (pow_dvd_pow _ (by omega : 1≤2*D.k i-1)).trans (native_receiver_power D mid i)
  rw [pow_one] at e
  have d := dvd_iff_isRoot.mp e
  change (D.gj 2*(C (D.y i))^4+D.gj 0).eval (BinaryIRSProfile.domain i)=0 at d
  simpa only [eval_add,eval_mul,a,zero_mul,zero_add] using d

private theorem zero_middle_order_slot (D : KerD45Data) (i : I) (mid : D.gj 1=0)
    (pos : 1≤D.k i) (a : (D.gj 2).eval (BinaryIRSProfile.domain i)=0) :
    D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0 := by
  have d := zero_middle_free_at_leading_root D i mid pos a
  rw [native_zero_middle_slope D mid]
  simp [a,d]

private theorem zero_middle_eval_graph (D : KerD45Data) (mid : D.gj 1=0) :
    D.f1.eval D.P=D.gj 2*D.P^4+D.gj 0 := by
  rw [native_zero_middle_slope D mid]
  simp

private theorem external_simple_graph_root (D : KerD45Data) (mid : D.gj 1=0)
    (κ : K[X]) (kill : op (D.gj 2) κ (Ndom*D.gj 0)=0)
    (x : L) (simple : ((D.gj 2).map j).rootMultiplicity x=1)
    (away : ∀ i : I, j (BinaryIRSProfile.domain i)≠x) :
    ((D.f1.eval D.P).map j).eval x=0 := by
  let a := (D.gj 2).map j
  have an : a≠0 := (Polynomial.map_ne_zero_iff (j).injective).mpr D.g2_ne_zero
  change a.rootMultiplicity x=1 at simple
  have az : a.eval x=0 := (rootMultiplicity_pos an).mp (by omega)
  obtain ⟨odd,_⟩ := derivative_local_orders x a an
  obtain ⟨dn,dm⟩ := odd (by change a.rootMultiplicity x=1 at simple; omega)
  have ad : a.derivative.eval x≠0 := by
    intro e
    have p := (rootMultiplicity_pos dn).mpr e
    change a.rootMultiplicity x=1 at simple
    omega
  have loc : (Ndom.map j).eval x≠0 := by
    unfold Ndom
    simp only [Polynomial.map_prod,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,
      eval_prod,eval_sub,eval_X,eval_C]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => sub_ne_zero.mpr (Ne.symm (away i)))
  have v := congrArg (fun p : K[X] => (p.map j).eval x) kill
  unfold op at v
  simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_zero,
    eval_add,eval_mul,eval_pow,eval_zero,←derivative_map] at v
  change ((a.eval x)^2)*_ + (a.eval x*a.derivative.eval x+_* (a.eval x)^2)*_+
    (a.eval x* _+(a.derivative.eval x)^2+_*a.eval x*a.derivative.eval x)*
      ((Ndom.map j).eval x*((D.gj 0).map j).eval x)=0 at v
  rw [az] at v
  simp only [zero_pow (by decide : (2:ℕ)≠0),zero_mul,mul_zero,add_zero,zero_add] at v
  have cz : ((D.gj 0).map j).eval x=0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp v).resolve_left (pow_ne_zero _ ad))).resolve_left loc
  rw [zero_middle_eval_graph D mid,Polynomial.map_add,Polynomial.map_mul,eval_add,eval_mul]
  change a.eval x*_+_=0
  rw [az,cz,zero_mul,add_zero]

private theorem filter_count {A : Type*} (s : Finset A) (p : A→Prop) [DecidablePred p] (n : ℕ) :
    (∑ i∈s,if p i then n else 0)=n*(s.filter p).card := by
  rw [←Finset.sum_filter]
  simp [nsmul_eq_mul,Nat.mul_comm]

private theorem sum_original_external_order {A B : Type*} [Fintype A] (E : Finset B)
    (cost : A→ℕ) :
    (∑ z : A ⊕ ↥E, Sum.elim cost (fun _ => (1:ℕ)) z)=(∑ i : A,cost i)+E.card := by
  rw [Fintype.sum_sum_type]
  simp

private theorem card_le_union_five {A : Type*} [DecidableEq A] {S T₁ T₂ T₃ T₄ T₅ : Finset A}
    (included : S⊆T₁∪T₂∪T₃∪T₄∪T₅) :
    S.card≤T₁.card+T₂.card+T₃.card+T₄.card+T₅.card := by
  refine (Finset.card_le_card included).trans ?_
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
  exact Finset.card_union_le _ _

private theorem finish_simple_budget (a τ limit fit B E bad s n0 n3 E1 a1 : ℕ) (gap : ℤ)
    (load : fit+B+E≤limit) (slack : limit-fit≤gap.toNat) (nonneg : 0≤gap)
    (simple : s≤B+E+bad+n0+n3) (badCount : bad≤min E1 a1)
    (odds : 3*τ≤a+2*s) :
    3*(τ:ℤ)≤(a:ℤ)+2*(gap+n0+n3+(min E1 a1:ℕ)) := by
  have h : 3*τ≤a+2*(gap.toNat+n0+n3+min E1 a1) := by omega
  have e := Int.ofNat_le.mpr h
  push_cast at e
  rw [Int.toNat_of_nonneg nonneg] at e
  simpa only [Nat.cast_min] using e

private theorem three_odd_le_degree_add_simple (a : K[X]) (an : a≠0) (T : Finset L)
    (cover : (a.map j).roots.toFinset⊆T) :
    3*(denominator a).natDegree≤a.natDegree+
      2*(T.filter fun x => (a.map j).rootMultiplicity x=1).card := by
  rw [reduced_leading_degree_eq_odd_sum j a an T cover,Finset.mul_sum]
  have pointwise (x : L) (_ : x∈T) :
      3*((a.map j).rootMultiplicity x%2)≤(a.map j).rootMultiplicity x+
        (if (a.map j).rootMultiplicity x=1 then 2 else 0) := by
    split_ifs <;> omega
  have h := Finset.sum_le_sum pointwise
  rw [Finset.sum_add_distrib,filter_count] at h
  have d := sum_multiplicities_le_degree (a.map j) T
  rw [natDegree_map_eq_of_injective (j).injective] at d
  omega

/-- A zero-middle specialization charges the simple original order-two roots
and all simple exterior roots to the actual fitting polynomial. -/
theorem zero_middle_mixed_simple_root_budget (D : KerD45Data) (mid : D.gj 1=0)
    (cap : ∀ i,D.k i≤3) (κ : K[X]) (rel : hasseDeriv 2 Ndom=κ*Ndom.derivative)
    (kill : op (D.gj 2) κ (Ndom*D.gj 0)=0) :
    3*((denominator (D.gj 2)).natDegree:ℤ)≤((D.gj 2).natDegree:ℤ)+
      2*(G_val D.W_F D.k D.Az-D.a0+D.n0+D.n3+(min (nativeFiniteOneSites D).card D.a1:ℕ)) := by
  classical
  let a := D.gj 2
  let F := (D.f1.eval D.P).map j
  have fn : F≠0 := (Polynomial.map_ne_zero_iff (j).injective).mpr D.f1_eval_P_ne_zero
  let node : I ↪ L := ⟨fun i => j (BinaryIRSProfile.domain i),
    fun _ _ e => BinaryIRSProfile.domain.injective ((j).injective e)⟩
  let original := (Finset.univ : Finset I).map node
  let ext := (a.map j).roots.toFinset \ original
  let U := original ∪ ext
  let simple (i : I) := a.rootMultiplicity (BinaryIRSProfile.domain i)=1
  let extra (i : I) := simple i ∧ (D.k i=2 ∨ (D.k i=1 ∧ i∉D.Az))
  let B := (Finset.univ : Finset I).filter extra
  let E := ext.filter fun x => (a.map j).rootMultiplicity x=1
  let used (i : I) := if i∈D.Az then 2*D.k i-1 else 0
  let cost (i : I) := used i+(if extra i then 1 else 0)
  let Nodes := I ⊕ (↥E)
  let point : Nodes→L := Sum.elim node (fun x => x.val)
  let order : Nodes→ℕ := Sum.elim cost (fun _ => 1)
  have away (x : L) (h : x∈ext) (i : I) : node i≠x := by
    intro e
    exact (Finset.mem_sdiff.mp h).2 (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,e⟩)
  have inj : Function.Injective point := by
    intro x y h
    rcases x with i|x <;> rcases y with k|y
    · exact congrArg Sum.inl (node.injective h)
    · exact (away y.val (Finset.mem_filter.mp y.property).1 i h).elim
    · exact (away x.val (Finset.mem_filter.mp x.property).1 k h.symm).elim
    · exact congrArg Sum.inr (Subtype.ext h)
  have nodeDvd (i : I) : (X-C (BinaryIRSProfile.domain i))^(cost i)∣D.f1.eval D.P := by
    by_cases hx : extra i
    · have sim := hx.1
      have slot := hx.2
      change a.rootMultiplicity (BinaryIRSProfile.domain i)=1 at sim
      have az : a.eval (BinaryIRSProfile.domain i)=0 :=
        (rootMultiplicity_pos (p:=a) D.g2_ne_zero).mp (by omega)
      have pos : 1≤D.k i := by rcases slot with h|⟨h,_⟩ <;> omega
      have cz := zero_middle_free_at_leading_root D i mid pos az
      by_cases fit : i∈D.Az
      · have two : D.k i=2 := slot.resolve_right (fun h => h.2 fit)
        obtain ⟨odd,_⟩ := derivative_local_orders (BinaryIRSProfile.domain i) a D.g2_ne_zero
        obtain ⟨dn,dm⟩ := odd (by change a.rootMultiplicity _=1 at sim; omega)
        have ad : a.derivative.eval (BinaryIRSProfile.domain i)≠0 := by
          intro e
          have p := (rootMultiplicity_pos dn).mpr e
          change a.rootMultiplicity _=1 at sim
          omega
        simpa only [cost,used,if_pos hx,if_pos fit,two,show 2*2-1+1=4 by decide] using
          simple_exceptional_two_fit_four D mid i two az ad κ rel kill D.P (D.hagree i fit)
      · simp only [cost,used,if_neg fit,if_pos hx,zero_add,pow_one]
        apply dvd_iff_isRoot.mpr
        change (D.f1.eval D.P).eval (BinaryIRSProfile.domain i)=0
        rw [zero_middle_eval_graph D mid,eval_add,eval_mul,az,cz,zero_mul,add_zero]
    · by_cases fit : i∈D.Az
      · simpa only [cost,used,if_neg hx,if_pos fit,add_zero] using D.pow_dvd_f1_eval_P i fit
      · simp [cost,used,hx,fit]
  have dvd (i : Nodes) (_ : i∈(Finset.univ : Finset Nodes)) :
      (X-C (point i))^(order i)∣F := by
    rcases i with i|x
    · have d := _root_.map_dvd (Polynomial.mapRingHom j) (nodeDvd i)
      change (X-C (j (BinaryIRSProfile.domain i)))^(cost i)∣F
      simpa only [F,Polynomial.coe_mapRingHom,Polynomial.map_pow,Polynomial.map_sub,
        Polynomial.map_X,Polynomial.map_C] using d
    · have ep := Finset.mem_filter.mp x.property
      change (X-C x.val)^1∣F
      rw [pow_one]
      exact dvd_iff_isRoot.mpr (external_simple_graph_root D mid κ kill x.val ep.2 (away _ ep.1))
  have mult := sum_ord_le_natDegree_of_dvd Finset.univ point inj F fn order dvd
  have sm : (∑ i : Nodes,order i)=fitLoad D+B.card+E.card := by
    rw [show (∑ i : Nodes,order i)=(∑ i : I,cost i)+E.card from
      sum_original_external_order E cost]
    have u : (∑ i : I,used i)=fitLoad D := by
      unfold used fitLoad
      rw [←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
    rw [show cost=(fun i => used i+(if extra i then 1 else 0)) from rfl,
      Finset.sum_add_distrib,u,filter_count,one_mul]
  rw [sm,show F.natDegree=(D.f1.eval D.P).natDegree from natDegree_map_eq_of_injective (j).injective _] at mult
  have load := mult.trans D.natDegree_f1_eval_P_le
  have slack := fit_slack_le_signed_gap D
  rw [←show D.a0=(D.Az.filter fun i => D.k i=0).card by unfold a0; rfl] at slack
  have gn : 0≤G_val D.W_F D.k D.Az-(D.a0:ℤ) := by
    rw [gap_native]
    have h := D.a1_3a2_5a3_le
    change D.a1+3*D.a2+5*D.a3≤D.W_F-1048575+1 at h
    change fitLoad D+B.card+E.card≤D.W_F-1048575+1 at load
    have l := D.hWF_lo
    change 5242875≤D.W_F+1 at l
    push_cast
    omega
  let Bad := D.Az.filter fun i => D.k i=1 ∧ simple i
  have badFit : Bad.card≤D.a1 := by
    unfold a1
    exact Finset.card_le_card (fun i h => Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp h).1,(Finset.mem_filter.mp h).2.1⟩)
  have badExc : Bad.card≤(nativeFiniteOneSites D).card := by
    apply Finset.card_le_card
    intro i hi
    obtain ⟨_,one,sim⟩ := Finset.mem_filter.mp hi
    change a.rootMultiplicity (BinaryIRSProfile.domain i)=1 at sim
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,one,zero_middle_order_slot D i mid (by omega)
      ((rootMultiplicity_pos (p:=a) D.g2_ne_zero).mp (by omega))⟩
  let Simple := U.filter fun x => (a.map j).rootMultiplicity x=1
  have cover : (a.map j).roots.toFinset⊆U := by
    intro x hx
    by_cases p : x∈original
    · exact Finset.mem_union_left _ p
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx,p⟩)
  let O₀ := (Finset.univ : Finset I).filter fun i => D.k i=0
  let O₃ := (Finset.univ : Finset I).filter fun i => 3≤D.k i
  have all : Simple⊆B.map node ∪ E ∪ Bad.map node ∪ O₀.map node ∪ O₃.map node := by
    intro x hx
    obtain ⟨inside,sim⟩ := Finset.mem_filter.mp hx
    rcases Finset.mem_union.mp inside with orig|ex
    · obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp orig
      have si : simple i := by
        change (a.map j).rootMultiplicity (j (BinaryIRSProfile.domain i))=1 at sim
        rwa [←eq_rootMultiplicity_map (j).injective] at sim
      have cp := cap i
      by_cases zero : D.k i=0
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,zero⟩,rfl⟩))
      by_cases three : 3≤D.k i
      · exact Finset.mem_union_right _
          (Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,three⟩,rfl⟩)
      by_cases late : extra i
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_map.mpr
            ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,late⟩,rfl⟩))))
      · have one : D.k i=1 := by
          by_contra h
          exact late ⟨si,Or.inl (by omega)⟩
        have fit : i∈D.Az := by
          by_contra h
          exact late ⟨si,Or.inr ⟨one,h⟩⟩
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨fit,one,si⟩,rfl⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ex,sim⟩))))
  have card : Simple.card≤B.card+E.card+Bad.card+D.n0+D.n3 := by
    have zero : O₀.card=D.n0 := by
      unfold n0
      apply congrArg Finset.card
      ext i
      simp only [O₀,Finset.mem_filter]
    have three : O₃.card=D.n3 := by
      unfold n3
      apply congrArg Finset.card
      ext i
      simp only [O₃,Finset.mem_filter]
    have b := card_le_union_five (S:=Simple) (T₁:=B.map node) (T₂:=E) (T₃:=Bad.map node)
      (T₄:=O₀.map node) (T₅:=O₃.map node) all
    rw [Finset.card_map,Finset.card_map,Finset.card_map,Finset.card_map,zero,three] at b
    exact b
  have odds := three_odd_le_degree_add_simple a D.g2_ne_zero U cover
  change 3*(denominator a).natDegree≤a.natDegree+2*Simple.card at odds
  exact finish_simple_budget _ _ _ _ _ _ _ _ _ _ _ _ _ load slack gn card
    (le_min badExc badFit) odds

private theorem high_card {A : Type*} [DecidableEq A] (T : Finset A) (k : A→ℕ) :
    (T.filter fun i => 2≤k i).card=(T.filter fun i => k i=2).card+(T.filter fun i => 3≤k i).card := by
  rw [←Finset.card_union_of_disjoint (s:=T.filter fun i => k i=2)
    (t:=T.filter fun i => 3≤k i)]
  · apply congrArg Finset.card
    ext i
    simp only [Finset.mem_union,Finset.mem_filter]
    by_cases hi : i∈T <;> simp only [hi,false_and,true_and,or_self] <;> omega
  · apply Finset.disjoint_left.mpr
    intro i x y
    have a := (Finset.mem_filter.mp x).2
    have b := (Finset.mem_filter.mp y).2
    omega

private theorem zero_middle_high_gate (wf high w N : ℕ) (ratio : N≤4*w) (lower : 5*w≤wf+1)
    (room : N+w≤wf+2) (gate : 7*wf+N+8<8*high+23*w+(wf+1-5*w)) :
    2*(wf+1-5*w)+N+(wf+1-w)<4*high := by
  omega

/-- The mixed-profile high-site gate supplies the zero-middle Hasse identity
at the actual low representative. -/
theorem low_representative_zero_middle_simple_root_budget
    {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q} {z : K} {P : K[X]} {Az : Finset I}
    (n : NativeAt f z P Az) (low : LowRepresentative n)
    (geometry : B6407SmallGateOrdinary.Geometry f) (mid : n.D.gj 1=0) :
    let D := n.D
    3*((denominator (D.gj 2)).natDegree:ℤ)≤((D.gj 2).natDegree:ℤ)+
      2*(G_val D.W_F D.k D.Az-D.a0+D.n0+D.n3+(min (nativeFiniteOneSites D).card D.a1:ℕ)) := by
  have card : ((Finset.univ : Finset I).filter fun i => 2≤n.D.k i).card=n.D.n2+n.D.n3 := by
    unfold n2 n3
    exact high_card Finset.univ n.D.k
  have wf : 5*wY≤n.D.W_F+1 := n.D.hWF_lo
  have room : 2097152+wY≤n.D.W_F+2 :=
    (by decide : 2097152+wY≤5*wY).trans (wf.trans (Nat.le_succ _))
  have high := (native_representative_beta_gates n low geometry).1
  have high' := lt_of_lt_of_le high (Nat.add_le_add_left (min_le_right _ _) _)
  have clean : 7*n.D.W_F+2097152+8<8*(n.D.n2+n.D.n3)+23*wY+(n.D.W_F+1-5*wY) := by
    have h : wY=1048575 := rfl
    omega
  have budget := zero_middle_high_gate n.D.W_F (n.D.n2+n.D.n3) wY 2097152 (by decide) wf room clean
  rw [← card] at budget
  obtain ⟨κ,rel,kill⟩ := native_operator_zero n.D mid budget
  exact zero_middle_mixed_simple_root_budget n.D mid low.orderCap κ rel kill


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
