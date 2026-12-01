import ProximityPrize.SubmissionBinaryLower.H16TotalProfileBudget6407
import ProximityPrize.SubmissionBinaryLower.H16TotalMomentReceipts6407
set_option Elab.async false

-- merged module H16TotalArithmetic6407
section Merged_H16TotalArithmetic6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407H16Total

open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6402HardFactor B6402MixedDegree
open B6407GateOrdinary (count)
open B6407TotalDegree B6402LocalMoments B6401ContactKerD
open scoped BigOperators
open B6407MixedTotal (regular three)
open B6407H16Moments (source_moments cofactor_moments)
set_option autoImplicit false
set_option maxHeartbeats 2500000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
set_option maxRecDepth 6000

private theorem local_2093_392 : rankKerD 2093 392 = 1569045947 ∧ localMoment 2093 392 = 2400282241994 := by decide +kernel
private theorem local_2093_391 : rankKerD 2093 391 = 1565407025 ∧ localMoment 2093 391 = 2394158994682 := by decide +kernel
private theorem local_2092_391 : rankKerD 2092 391 = 1563844842 ∧ localMoment 2092 391 = 2390730508698 := by decide +kernel
private theorem local_2091_391 : rankKerD 2091 391 = 1562283442 ∧ localMoment 2091 391 = 2387305298786 := by decide +kernel
private theorem local_2669_392 : rankKerD 2669 392 = 2601496859 ∧ localMoment 2669 392 = 4976195616842 := by decide +kernel
private theorem local_2666_391 : rankKerD 2666 391 = 2589303017 ∧ localMoment 2666 391 = 4946794747636 := by decide +kernel
private theorem local_2200_392 : rankKerD 2200 392 = 1741141216 ∧ localMoment 2200 392 = 2787374385910 := by decide +kernel
private theorem local_2198_391 : rankKerD 2198 391 = 1733793635 ∧ localMoment 2198 391 = 2772692191192 := by decide +kernel

def exactMargin (q : ℕ) (W WF : ℤ) (H n₀ n₁ n₃ nᵣ : ℕ) : ℤ :=
  let T := 78095753*q
  ((W+1)*(((T:ℤ)+1)*2280916-q*7070316344) -
    (((T:ℤ)+1)*7413756518958608-q*29727095348770440530)) -
  ((W-WF+2)*(((T:ℤ)-H+1)*2273343-q*7040600932) -
    (((T:ℤ)-H+1)*7382597683401379-q*29577381562354352494)) -
  2*(groupedLocalCost q T H n₀ n₁ n₃ nᵣ+
    nᵣ*(feeRows 2200 392 107 6006)*(T+392*H+1))


/-- The solver's integer margin at the endpoints of the native height range. -/
def encodedMargin (q : ℕ) (upper : Bool) (WF n₀ n₁ n₃ nₑ : ℤ) : ℤ :=
  if q=1 then
    if upper then
      -978634120250724338544+177531154110332*WF+487869227714668*n₀+
        243876697327468*n₁-166948913217032*n₃+6458172892*nₑ
    else
      -978644384432373122594+177531383717975*WF+487866514646810*n₀+
        243873668698644*n₁-167009307299242*n₃+3114141268*nₑ
  else if upper then
      -1957268227969929172718+355062305947321*WF+975738449182170*n₀+
        487753391532136*n₁-333897824295486*n₃+12916345784*nₑ
    else
      -1957288756333226740818+355062765162607*WF+975733023046454*n₀+
        487747334274488*n₁-334018612459906*n₃+6228282536*nₑ

theorem exact_endpoint (q : ℕ) (hq : q=1 ∨ q=2) (upper : Bool)
    (W WF : ℤ) (n₀ n₁ n₃ nᵣ nₑ : ℕ)
    (partition : n₀+n₁+n₃+nᵣ+nₑ=2097152)
    (weight : W=2*(2093*1482269+107*(nᵣ:ℤ)+576*(n₃:ℤ))-1) :
    exactMargin q W WF ((if upper then 106 else 5)*q) n₀ n₁ n₃ nᵣ=
      encodedMargin q upper WF n₀ n₁ n₃ nₑ := by
  rw [weight]
  have part : (nᵣ:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-nₑ := by omega
  rcases hq with rfl|rfl <;> cases upper <;>
    norm_num [exactMargin,encodedMargin,groupedLocalCost,localCost,feeRows,
      local_2093_392.1,local_2093_392.2,local_2093_391.1,local_2093_391.2,
      local_2092_391.1,local_2092_391.2,local_2091_391.1,local_2091_391.2,
      local_2669_392.1,local_2669_392.2,local_2666_391.1,local_2666_391.2,
      local_2200_392.1,local_2200_392.2,local_2198_391.1,local_2198_391.2,part] <;>
    ring

theorem endpoint_positive (q : ℕ) (W WF : ℤ) (H n₀ n₁ n₃ nᵣ : ℕ)
    (hp : 0<q) (lo : 5*q≤H) (hi : H≤106*q)
    (p : 0<exactMargin q W WF (5*q) n₀ n₁ n₃ nᵣ)
    (p' : 0<exactMargin q W WF (106*q) n₀ n₁ n₃ nᵣ) :
    0<exactMargin q W WF H n₀ n₁ n₃ nᵣ := by
  have eq : (101*(q:ℤ))*exactMargin q W WF H n₀ n₁ n₃ nᵣ =
      ((106*(q:ℤ))-H)*exactMargin q W WF (5*q) n₀ n₁ n₃ nᵣ +
      ((H:ℤ)-5*q)*exactMargin q W WF (106*q) n₀ n₁ n₃ nᵣ := by
    unfold exactMargin groupedLocalCost localCost
    push_cast
    ring
  by_contra! n
  have left : 101*(q:ℤ)*exactMargin q W WF H n₀ n₁ n₃ nᵣ≤0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) n
  have lop : 0≤(H:ℤ)-5*q := by omega
  have hip : 0≤106*(q:ℤ)-H := by omega
  have either : 0<(H:ℤ)-5*q ∨ 0<106*(q:ℤ)-H := by omega
  rcases either with a|a
  · have a0 := mul_pos a p'
    have a1 := mul_nonneg hip p.le
    omega
  · have a0 := mul_pos a p
    have a1 := mul_nonneg lop p'.le
    omega


private theorem source_linear_eq (W q T : ℕ) (h : 1048575*6006≤W) (r : q*6006≤T+1) :
    (linearDimension 1048575 W 392 q T 6006 1 : ℤ) =
      ((W:ℤ)+1)*(((T:ℤ)+1)*2280916-q*7070316344)-
        (((T:ℤ)+1)*7413756518958608-q*29727095348770440530) := by
  have ss := dimension_eq_moments 1048575 W 392 q T 6006 1 (by decide) (by decide) h r
  dsimp only at ss
  rw [source_moments] at ss
  dsimp only at ss
  zify at ss
  linear_combination ss

private theorem cofactor_linear_eq (W WF q T H : ℕ) (hW : WF≤W) (hT : H≤T)
    (h : 1048575*6001≤W-WF) (r : q*6001≤T-H+1) :
    (linearDimension 1048575 (W-WF) 391 q (T-H) 6001 2 : ℤ) =
      ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*2273343-q*7040600932)-
        (((T:ℤ)-H+1)*7382597683401379-q*29577381562354352494) := by
  have cs := dimension_eq_moments 1048575 (W-WF) 391 q (T-H) 6001 2 (by decide) (by decide) h r
  dsimp only at cs
  rw [cofactor_moments] at cs
  dsimp only at cs
  zify [hW,hT] at cs
  linear_combination cs

private theorem endpoint_cofactor_room (q H : ℕ) (hq : q=1 ∨ q=2)
    (hi : H≤106*q) : q*6001≤78095753*q-H+1 := by
  rcases hq with rfl|rfl <;> omega

theorem surplus_of_exact_margin {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (height : mixed q f.F≤106*q)
    (kcap : ∀ i,f.k i≤3)
    (sourceRoom : wY*6006≤weight f) (cofactorRoom : wY*6001≤weight f-f.WF)
    (pos : 0<exactMargin q (weight f) f.WF (mixed q f.F) (count f.k 0)
      (count f.k 1) (count f.k 3) (regular f).card) : Surplus f := by
  classical
  let T := 78095753*q
  let H := mixed q f.F
  let W := weight f
  have hT : H≤T := height.trans (Nat.mul_le_mul_right q (by decide))
  have hW : f.WF≤W := by
    have c : 1≤W-f.WF := (by decide : 1≤wY*6001).trans cofactorRoom
    omega
  have rt : q*6006≤T+1 := by rcases hq with rfl|rfl <;> decide
  have rc : q*6001≤T-H+1 := endpoint_cofactor_room q H hq height
  apply surplus_of_linear_budget hq f height sourceRoom cofactorRoom
  dsimp only
  rw [local_cost_grouped f _ _ kcap]
  have se := source_linear_eq W q T sourceRoom rt
  have ce := cofactor_linear_eq W f.WF q T H hW hT cofactorRoom rc
  change (linearDimension 1048575 (W-f.WF) 391 q (T-H) 6001 2:ℤ)+
    2*(groupedLocalCost q T H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card+
      (regular f).card*(feeRows 2200 392 107 6006)*(T+392*H+1)) <
    (linearDimension 1048575 W 392 q T 6006 1:ℤ)
  rw [se,ce]
  unfold exactMargin at pos
  dsimp only [T,H,W] at pos ⊢
  linarith only [pos]

end ProximityPrize.SubmissionBinaryLower.B6407H16Total

end Merged_H16TotalArithmetic6407

-- merged module H16TotalEligibility6407
section Merged_H16TotalEligibility6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407H16Total

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY Ndom)
open B6407TerminalResultant (planeMap planeValue)
open B6401ContactKerD B6402HardFactor B6407Table4Common B6407NativeLabelAssembly
open B6402MixedDegree
open B6407MixedTotal (regular three)
open B6407GateOrdinary (count same_counts)
open B6407HybridP64 (A BadOn6407)
open B6401FactorBound (G_val)
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

noncomputable def exceptionalCount {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) : ℕ :=
  count f.k 2-(regular f).card

/-- The exact finite inequalities that pay the smaller total-degree ticket. -/
def Pass {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) : Prop :=
  wY*6006≤weight f ∧ wY*6001≤weight f-f.WF ∧
    ∀ qp : ℕ, qp=1 ∨ qp=2 → ∀ upper : Bool,
      0<encodedMargin qp upper f.WF (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f)

def Failed {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) : Prop := ¬Pass f

private theorem mixed_lower {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) : 5*q≤mixed q f.F := by
  let a := (f.F.coeff 1).coeff 4
  have ne : a≠0 := by
    change (f.F.coeff 1).coeff 4≠0
    rw [←f.quartic,coeff_natDegree]
    apply leadingCoeff_ne_zero.mpr
    intro z
    have eq := f.quartic
    rw [z,natDegree_zero] at eq
    exact (by decide : (0:ℕ)≠4) eq
  have h := (mixed_le_iff q (mixed q f.F) f.F).mp le_rfl 1 4 a.natDegree
    (leadingCoeff_ne_zero.mpr ne)
  omega

private theorem weight_int_aux (reg n3 : ℕ) :
    ((2*(2093*1482269+107*reg+576*n3)-1:ℕ):ℤ)=
      2*(2093*1482269+107*(reg:ℤ)+576*(n3:ℤ))-1 := by
  have ap : 1≤2*(2093*1482269+107*reg+576*n3) := by omega
  rw [Nat.cast_sub ap]
  push_cast <;> rfl

private theorem weight_int {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) :
    (weight f:ℤ)=2*(2093*1482269+107*((regular f).card:ℤ)+576*(count f.k 3:ℤ))-1 :=
  weight_int_aux (regular f).card (three f).card

private theorem exceptional_part {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (cap : ∀ i,f.k i≤3) :
    count f.k 0+count f.k 1+count f.k 3+(regular f).card+exceptionalCount f=2097152 := by
  classical
  obtain ⟨a,b,c,e⟩ := same_counts d cap
  have regs : (regular f).card≤count f.k 2 := by
    unfold regular count
    apply Finset.card_le_card
    intro i hi
    obtain ⟨hu,hok⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hu,hok.1⟩
  have part := d.D.n_sum_eq_N
  rw [a,b,c,e] at part
  change count f.k 0+count f.k 1+count f.k 2+count f.k 3=2097152 at part
  unfold exceptionalCount
  omega

attribute [local irreducible] exactMargin encodedMargin Surplus

private theorem endpoint_bridge (q W WF H n0 n1 n3 nr ne : ℕ) (hq : q=1 ∨ q=2)
    (lo : 5*q≤H) (hi : H≤106*q) (part : n0+n1+n3+nr+ne=2097152)
    (weight : (W:ℤ)=2*(2093*1482269+107*(nr:ℤ)+576*(n3:ℤ))-1)
    (positive : ∀ upper : Bool,0<encodedMargin q upper WF n0 n1 n3 ne) :
    0<exactMargin q W WF H n0 n1 n3 nr := by
  have atEnd (upper : Bool) :
      0<exactMargin q W WF ((if upper then 106 else 5)*q) n0 n1 n3 nr := by
    rw [exact_endpoint q hq upper _ _ _ _ _ _ _ part weight]
    exact positive upper
  have qp : 0<q := by rcases hq with rfl|rfl <;> decide
  exact endpoint_positive q W WF H n0 n1 n3 nr qp lo hi (atEnd false) (atEnd true)

theorem surplus_of_passes {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (window : ResidualWindow f)
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (low : LowRepresentative d) (ok : ¬Failed f) : Surplus f := by
  have passed : Pass f := Classical.not_not.mp ok
  obtain ⟨src,cof,positive⟩ := passed
  have cap (i : I) : f.k i≤3 := d.orders ▸ low.orderCap i
  have pos := endpoint_bridge q (weight f) f.WF (mixed q f.F)
    (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card (exceptionalCount f) hq
    (mixed_lower f) window.height.le (exceptional_part d cap) (weight_int f) (positive q hq)
  exact surplus_of_exact_margin hq f window.height.le cap src cof pos

end ProximityPrize.SubmissionBinaryLower.B6407H16Total

end Merged_H16TotalEligibility6407
