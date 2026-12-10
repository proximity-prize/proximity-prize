import ProximityPrize.SubmissionBinaryLower.HighFactor6409
import ProximityPrize.SubmissionBinaryLower.B6401FactorBound

set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6409LargeGap

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY N)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor B6402MixedDegree
open B6402DimensionBudget B6402ResidualGap B6402LocalMoments BinaryWeightedMultiplicity
open B6407HybridP64 (BadOn6407 linePow eval_linePow)
open B6409HybridP64 (arklibBoundPowQ)
open P64Caps.Weighted
open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 2800000

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

private theorem charge_gap (W : ℕ) (k : I → ℕ) (S : Finset I) :
    (W:ℤ)-(wY-1:ℕ)-(∑ i∈S,charge (k i))=B6401FactorBound.G_val W k S := by
  have hsum : (∑ i∈S,charge (k i)) =
      (((S.filter fun i => k i = 1).card + 3 * (S.filter fun i => k i = 2).card +
        5 * (S.filter fun i => 3 ≤ k i).card : ℕ) : ℤ) -
      ((S.filter fun i => k i = 0).card : ℤ) := by
    have term (i : I) : charge (k i) = (if k i = 1 then (1:ℤ) else 0) + (if k i = 2 then 3 else 0) +
        (if 3 ≤ k i then 5 else 0) - (if k i = 0 then 1 else 0) := by
      unfold charge; split_ifs <;> omega
    simp only [term, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite,
      Finset.sum_const_zero, add_zero, sub_zero, Finset.sum_const, nsmul_eq_mul]
    push_cast; ring
  unfold B6401FactorBound.G_val
  omega

/-- The seed support cap comes from the first interpolation, before the
degree-one mixed-height estimate. -/
theorem height_of_seed {q : ℕ} (hq : q=1 ∨ q=2) (F : ContactPoly (Polynomial K))
    (slope : F.natDegree=1) (seed : wYZ q F≤192) :
    mixed q F≤194*q := by
  have h := at_most_input q F
  rw [slope,mul_one] at h
  omega

structure Plan where
  lower : ℕ
  upper : ℕ
  gap : ℕ
  m : ℕ
  s : ℕ
  tilt : ℕ
  weight : ℕ
  time : ℕ
deriving Repr

def Plan.degree (p : Plan) : ℕ := (p.weight+p.s*(p.upper-1048574))/1048575
def Plan.price (p : Plan) (q : ℕ) : ℕ := p.time*q+p.s*(194*q)

def cost (p : Plan) (q H k : ℕ) : ℤ :=
  let m := mult p.m p.tilt k
  (fmR m p.s:ℤ)*(((p.time*q:ℕ):ℤ)+1)-q*fmL m p.s-
    ((fmR (m-k) (p.s-1):ℤ)*(((p.time*q:ℕ):ℤ)-H+1)-q*fmL (m-k) (p.s-1))

def capacity (p : Plan) (q H : ℕ) : ℤ :=
  (fmE wY p.weight p.s:ℤ)*(((p.time*q:ℕ):ℤ)+1)-q*fmG wY p.weight p.s-
    ((fmE wY (p.weight-p.lower) (p.s-1):ℤ)*(((p.time*q:ℕ):ℤ)-H+1)-
      q*fmG wY (p.weight-p.lower) (p.s-1))

structure Dual where
  ceiling : ℤ
  saving : ℕ
  slope : ℕ
  third : ℕ
deriving Repr

/-- A nonnegative weight on the fitted charge and a separate correction for
order three. The integer rows are scaled by twelve. -/
def Endpoint (p : Plan) (q H : ℕ) (d : Dual) : Prop :=
  (∀ k : Fin 3,12*cost p q H k≤d.ceiling) ∧
  (∀ k : Fin 4,12*cost p q H k≤d.ceiling-d.saving+d.slope*charge k+
    (if k.val=3 then (d.third:ℤ) else 0)) ∧
  (2097152:ℤ)*d.ceiling-1482188*(d.saving:ℤ)+
    d.slope*((p.upper:ℤ)-1048574-p.gap)+12258*(d.third:ℤ)<12*capacity p q H

instance (p : Plan) (q H : ℕ) (d : Dual) : Decidable (Endpoint p q H d) := by
  unfold Endpoint
  infer_instance

def Ticket (p : Plan) (q cap : ℕ) (lo hi : Dual) : Prop :=
  p.tilt≤p.m ∧ 1≤p.s ∧ 194*q≤p.time*q ∧
  q*(p.weight/(wY-1))≤p.time*q-194*q+1 ∧
  q*(p.s+2*(p.m+2*p.tilt))≤p.time*q-194*q+1 ∧
  (p.weight:ℤ)<(2*(p.m:ℤ)+3*p.tilt)*1482188-
    p.tilt*((p.upper:ℤ)-1048574-p.gap) ∧
  Endpoint p q 0 lo ∧ Endpoint p q (194*q) hi ∧
  max (p.price q:ℚ) (arklibBoundPowQ q p.degree (p.price q))≤(cap:ℚ)

instance (p : Plan) (q cap : ℕ) (lo hi : Dual) : Decidable (Ticket p q cap lo hi) := by
  unfold Ticket
  infer_instance

private theorem endpoint_budget {p : Plan} {q H : ℕ} {d : Dual}
    (valid : Endpoint p q H d) (k : I→ℕ) (small : ∀ i,k i≤3)
    (S : Finset I) (forced : ∀ i,k i=3 → i∈S)
    (ncap : (Finset.univ.filter fun i => k i=3).card≤12258)
    (many : 1482188≤S.card)
    (chargeCap : (∑ i∈S,charge (k i))≤(p.upper:ℤ)-1048574-p.gap) :
    (∑ i,cost p q H (k i))<capacity p q H := by
  let c := d.ceiling
  let s : ℤ := d.saving
  let l : ℤ := d.slope
  let a : ℤ := d.third
  have one (i : I) :
      12*cost p q H (k i)≤
        c+(if i∈S then -s+l*charge (k i) else 0)+(if k i=3 then a else 0) := by
    by_cases hi : i∈S
    · have h := valid.2.1 ⟨k i,by have := small i; omega⟩
      simp only [hi,ite_true] at ⊢
      dsimp only at h
      linarith only [h]
    · have h₃ : k i≠3 := fun e => hi (forced i e)
      have h := valid.1 ⟨k i,by have := small i; omega⟩
      simpa [c,hi,h₃] using h
  have fitSum : (∑ i : I,if i∈S then -s+l*charge (k i) else 0)=
      (S.card:ℤ)*(-s)+l*(∑ i∈S,charge (k i)) := by
    rw [←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
      Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]
  have thirdSum : (∑ i : I,if k i=3 then a else 0)=
      ((Finset.univ.filter fun i => k i=3).card:ℤ)*a := by
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun i (_ : i∈(Finset.univ : Finset I)) => one i)
  rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,fitSum,thirdSum] at sum
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,BinaryIRSProfile.card_index] at sum
  have fs : (1482188:ℤ)≤S.card := by exact_mod_cast many
  have nc : ((Finset.univ.filter fun i => k i=3).card:ℤ)≤12258 := by exact_mod_cast ncap
  have e := valid.2.2
  change (2097152:ℤ)*c-1482188*s+l*((p.upper:ℤ)-1048574-p.gap)+12258*a<
    12*capacity p q H at e
  change 12*(∑ i,cost p q H (k i))≤(2097152:ℤ)*c+((S.card:ℤ)*(-s)+
    l*(∑ i∈S,charge (k i)))+((Finset.univ.filter fun i => k i=3).card:ℤ)*a at sum
  nlinarith only [sum,e,mul_le_mul_of_nonneg_right fs (show 0≤s by positivity),
    mul_le_mul_of_nonneg_left chargeCap (show 0≤l by positivity),
    mul_le_mul_of_nonneg_right nc (show 0≤a by positivity)]

private theorem height_budget {p : Plan} {q H : ℕ} (qp : 1≤q) (height : H≤194*q)
    (k : I→ℕ)
    (lo : (∑ i,cost p q 0 (k i))<capacity p q 0)
    (hi : (∑ i,cost p q (194*q) (k i))<capacity p q (194*q)) :
    (∑ i,cost p q H (k i))<capacity p q H := by
  have capEq : (194*(q:ℤ))*capacity p q H=(194*(q:ℤ)-H)*capacity p q 0+
      H*capacity p q (194*q) := by unfold capacity; push_cast; ring
  have costEq (i : I) : (194*(q:ℤ))*cost p q H (k i)=
      (194*(q:ℤ)-H)*cost p q 0 (k i)+H*cost p q (194*q) (k i) := by
    unfold cost
    dsimp only
    push_cast
    ring
  have sumEq := Finset.sum_congr (s₁:=(Finset.univ : Finset I)) rfl (fun i _ => costEq i)
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum] at sumEq
  by_contra! h
  have impossible := mul_le_mul_of_nonneg_left h (by positivity : 0≤194*(q:ℤ))
  rw [sumEq,capEq] at impossible
  have a : 0≤194*(q:ℤ)-H := by omega
  have b : 0≤(H:ℤ) := by positivity
  rcases (show 0<194*(q:ℤ)-H ∨ 0<(H:ℤ) by omega) with z|z
  · have h₀ := mul_lt_mul_of_pos_left lo z
    have h₁ := mul_le_mul_of_nonneg_left hi.le b
    exact not_lt_of_ge impossible (add_lt_add_of_lt_of_le h₀ h₁)
  · have h₀ := mul_le_mul_of_nonneg_left lo.le a
    have h₁ := mul_lt_mul_of_pos_left hi z
    exact not_lt_of_ge impossible (add_lt_add_of_le_of_lt h₀ h₁)

/-- Apply an exact endpoint certificate to a slab of weights. A retained
order-three seed must fit all order-three sites. -/
theorem labels_of_ticket {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (p : Plan) (cap : ℕ) (l h : Dual) (checked : Ticket p q cap l h)
    (f : Model u₀ u₁ q) (seed : wYZ q f.F≤192)
    (low : p.lower≤f.WF) (high : f.WF≤p.upper)
    (ncap : (Finset.univ.filter fun i => f.k i=3).card≤12258)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY)
    (onF : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (many : ∀ z∈S,1482188≤(Az z).card)
    (agree : ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
    (forced : ∀ z∈S,∀ i,f.k i=3 → i∈Az z)
    (gap : ∀ z∈S,(p.gap:ℤ)≤B6401FactorBound.G_val f.WF f.k (Az z)) :
    S.card≤cap := by
  obtain ⟨dm,ps,time,gcap,lcap,load,ep0,ep1,price⟩ := checked
  by_cases empty : S.Nonempty
  · obtain ⟨z,zs⟩ := empty
    let H := mixed q f.F
    let T := p.time*q
    have qp : 1≤q := by omega
    have hh : H≤194*q := height_of_seed hq f.F f.slope seed
    have ht : H≤T := hh.trans time
    have kcap i : f.k i≤3 :=
      BinaryOrderCap.order_le_three (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
    have chargeCap : (∑ i∈Az z,charge (f.k i))≤(p.upper:ℤ)-1048574-p.gap := by
      have g := gap z zs
      rw [←charge_gap] at g
      norm_num [wY] at g
      omega
    have el := endpoint_budget ep0 f.k kcap (Az z) (forced z zs) ncap (many z zs) chargeCap
    have eh := endpoint_budget ep1 f.k kcap (Az z) (forced z zs) ncap (many z zs) chargeCap
    have mid := height_budget qp hh f.k el eh
    have gc : q*(p.weight/(wY-1))≤T-H+1 := by omega
    have lc i : q*(p.s+2*mult p.m p.tilt (f.k i))≤T-H+1 := by
      have y : mult p.m p.tilt (f.k i)≤p.m+2*p.tilt := by
        unfold mult
        have t := Nat.mul_le_mul_right p.tilt (Nat.sub_le 3 (min (f.k i) 3))
        omega
      exact (Nat.mul_le_mul_left q (by omega : p.s+2*mult p.m p.tilt (f.k i)≤p.s+2*(p.m+2*p.tilt))).trans (by omega)
    have eq (i : I) : cost p q H (f.k i)=
        localSize (mult p.m p.tilt (f.k i)) p.s q T-
          localSize (mult p.m p.tilt (f.k i)-f.k i) (p.s-1) q (T-H) := by
      unfold cost localSize
      simp only [fmR_eq,fmL_eq,Nat.cast_sub ht]
      rfl
    have ce : capacity p q H=sourceSize wY p.weight p.s q T-
        sourceSize wY (p.weight-p.lower) (p.s-1) q (T-H) := by
      unfold capacity sourceSize
      simp only [fmE_eq,fmG_eq,Nat.cast_sub ht]
      rfl
    rw [ce] at mid
    simp only [eq] at mid
    have cf := BinaryHighFactor6409.source_mono (d:=p.s-1) (q:=q) (T:=T-H)
      (by decide : 1<wY) (Nat.sub_le_sub_left low p.weight)
      ((Nat.mul_le_mul_left q (Nat.div_le_div_right (Nat.sub_le p.weight p.lower))).trans gc)
    have budget : _ < sourceSize wY p.weight p.s q T-
        sourceSize wY (p.weight-f.WF) (p.s-1) q (T-H) :=
      mid.trans_le (sub_le_sub_left cf _)
    let offset : ℤ := (f.WF:ℤ)-(wY-1:ℕ)
    have load' : (p.weight:ℤ)<(2*(p.m:ℤ)+3*p.tilt)*1482188-p.tilt*(offset-p.gap) := by
      have e : offset-p.gap≤(p.upper:ℤ)-1048574-p.gap := by unfold offset; norm_num [wY]; omega
      exact load.trans_le (sub_le_sub_left (mul_le_mul_of_nonneg_left e (by positivity)) _)
    let Gmax : ℤ := offset+2097152
    obtain ⟨G,proper,gW,gT,_,each⟩ :=
      resultant_for_slot (by decide : 1<wY) ps ht dm BinaryIRSProfile.domain
        (linePow u₀ u₁ q) (B6407HybridP64.linePow_natDegree_le u₀ u₁ q) f.k f.fc f.F f.eq
        f.fw rfl f.slope f.invariant f.irreducible f.lifted f.ord f.exactOrd
        gc lc budget offset (p.gap:ℤ) Gmax load'
    let R := resultant f.F G 1 p.s
    have wt₀ := weightedSupportDegree_resultant_le f.F G wY f.WF p.weight 1 p.s f.fw.le gW
      (by simpa using f.lower)
    have wt : weightedSupportDegree R wY≤p.weight+p.s*(p.upper-1048574) := by
      have b : p.weight+p.s*(f.WF-(wY-1))≤p.weight+p.s*(p.upper-1048574) := by
        rw [show wY-1=1048574 by decide]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left p.s (Nat.sub_le_sub_right high 1048574)) p.weight
      have wt₁ : weightedSupportDegree R wY≤p.weight+p.s*(f.WF-(wY-1)) := by
        simpa only [R,Nat.one_mul] using wt₀
      exact wt₁.trans b
    have degree : R.natDegree≤p.degree := by
      have c := coeffWeight_le_of_ne R wY R.natDegree
        (by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr proper)
      apply (Nat.le_div_iff_mul_le (by decide : 0<1048575)).mpr
      rw [Nat.mul_comm R.natDegree]
      exact (Nat.le_add_left _ _).trans (c.trans wt)
    have hcap j a : ((R.coeff j).coeff a).natDegree≤p.price q := by
      by_cases zero : (R.coeff j).coeff a=0
      · simp [zero]
      have r := B6402RegularSystem.resultant_weight f.F G q H T p.s le_rfl gT a j
        ((R.coeff j).coeff a).natDegree
        (by change ((R.coeff j).coeff a).coeff ((R.coeff j).coeff a).natDegree≠0
            rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr zero)
      simp only [zero_mul,zero_add,one_mul] at r
      have upper' := Nat.mul_le_mul_left p.s hh
      unfold Plan.price
      dsimp [T] at r
      omega
    have van y (ys : y∈S) : BCHKSSubstitutionVanish.triEval R y (P y)=0 := by
      have e : p.gap≤offset-∑ i∈Az y,charge (f.k i) :=
        (charge_gap f.WF f.k (Az y)).symm ▸ gap y ys
      have upper' : offset-∑ i∈Az y,charge (f.k i)≤Gmax := by
        have c := (BinaryHighFactor6409.charge_window f.k (Az y)).2
        unfold Gmax
        norm_num [N] at c
        omega
      exact (each y (P y) (Az y) (deg y ys) (many y ys)
        (fun i hi => by rw [eval_linePow]; exact agree y ys i hi)
        (onF y ys) e upper').1
    apply (Nat.cast_le (α:=ℚ)).mp
    exact (B6409HybridP64.card_le_of_biPoly_pow u₀ u₁ q qp R p.degree (p.price q)
      proper degree hcap S P Az deg van many agree bad).trans price
  · rw [Finset.not_nonempty_iff_eq_empty.mp empty,Finset.card_empty]
    exact Nat.zero_le _


end ProximityPrize.SubmissionBinaryLower.B6409LargeGap
