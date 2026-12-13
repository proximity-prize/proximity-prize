import ProximityPrize.SubmissionBinaryLower.OrderProfile
import ProximityPrize.SubmissionBinaryLower.H16ExtendedBudget6412
import ProximityPrize.SubmissionBinaryLower.H16ExtendedMoments6412
set_option Elab.async false

-- merged module H16TotalArithmetic6407
section Merged_H16TotalArithmetic6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6412H16Total

open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6402HardFactor B6402MixedDegree
open B6407GateOrdinary (count)
open B6407TotalDegree B6402LocalMoments B6401ContactKerD
open scoped BigOperators
open B6407MixedTotal (regular three)
open B6412H16Moments (source_moments_40500 cofactor_moments_40495)
set_option autoImplicit false
set_option maxHeartbeats 2500000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
set_option maxRecDepth 6000

private theorem local_3000_520 : rankKerD 14000 4200 = 712195406300 ∧ localMoment 14000 4200 = 7697197362127350 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_3000_519 : rankKerD 14000 4199 = 712049374400 ∧ localMoment 14000 4199 = 7695355630821950 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_2999_519 : rankKerD 13999 4199 = 711940606300 ∧ localMoment 13999 4199 = 7693709535590050 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_2998_519 : rankKerD 13998 4199 = 711831846599 ∧ localMoment 13998 4199 = 7692063675513352 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_4050_520 : rankKerD 19040 4200 = 1367227173620 ∧ localMoment 19040 4200 = 19342179487685670 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_4047_519 : rankKerD 19037 4199 = 1366482511097 ∧ localMoment 19037 4199 = 19328432417016178 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_3080_520 : rankKerD 14280 4200 = 742987633640 ∧ localMoment 14280 4200 = 8167529122048590 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_3078_519 : rankKerD 14278 4199 = 742612627819 ∧ localMoment 14278 4199 = 8162150460547792 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

def exactMargin (q : ℕ) (W WF : ℤ) (H n₀ n₁ n₃ nᵣ : ℕ) : ℤ :=
  let T := 850000000*q
  ((W+1)*(((T:ℤ)+1)*161304451-q*3432676543450) -
    (((T:ℤ)+1)*3599418474025262350-q*97507793243788489904650)) -
  ((W-WF+2)*(((T:ℤ)-H+1)*161247152-q*3431014857244) -
    (((T:ℤ)-H+1)*3597676071608333052-q*97448488715068096443994)) -
  2*(groupedLocalCost q T H n₀ n₁ n₃ nᵣ+
    nᵣ*(feeRows 14280 4200 280 40500)*(T+4200*H+1))

/-- The solver's integer margin at the endpoints of the native height range (P64 64.10). -/
def encodedMargin (q : ℕ) (upper : Bool) (WF n₀ n₁ n₃ nₑ : ℤ) : ℤ :=
  if q=1 then
    if upper then
      -756980103973847177889198+137056631254191796*WF+369792120300762274*n₀+184889665332527074*n₁-156901497005164152*n₃+1488192217680*nₑ
    else
      -756988618099904424950962+137056647540154148*WF+369791166058648756*n₀+184888689119257356*n₁-156934418254173036*n₃+490009488360*nₑ
  else if upper then
      -1513960207057106089050842+274113262347136440*WF+739584240166468946*n₀+369779330447534746*n₁-313802993825696580*n₃+2976384435360*nₑ
    else
      -1513977235309220583174370+274113294919061144*WF+739582331682241910*n₀+369777378020995310*n₁-313868836323714348*n₃+980018976720*nₑ

attribute [local irreducible] rankKerD localMoment

theorem exact_endpoint (q : ℕ) (hq : q=1 ∨ q=2) (upper : Bool)
    (W WF : ℤ) (n₀ n₁ n₃ nᵣ nₑ : ℕ)
    (partition : n₀+n₁+n₃+nᵣ+nₑ=2097152)
    (weight : W=2*(14000*1481386+280*(nᵣ:ℤ)+5040*(n₃:ℤ))-1) :
    exactMargin q W WF ((if upper then 106 else 5)*q) n₀ n₁ n₃ nᵣ=
      encodedMargin q upper WF n₀ n₁ n₃ nₑ := by
  rw [weight]
  have part : (nᵣ:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-nₑ := by omega
  rcases hq with rfl|rfl <;> cases upper <;>
    norm_num [exactMargin,encodedMargin,groupedLocalCost,localCost,feeRows,
      local_3000_520.1, local_3000_520.2, local_3000_519.1, local_3000_519.2, local_2999_519.1, local_2999_519.2, local_2998_519.1, local_2998_519.2, local_4050_520.1, local_4050_520.2, local_4047_519.1, local_4047_519.2, local_3080_520.1, local_3080_520.2, local_3078_519.1, local_3078_519.2,part] <;>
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

private theorem source_linear_eq (W q T : ℕ) (h : 1048575*40500≤W) (r : q*40500≤T+1) :
    (linearDimension 1048575 W 4200 q T 40500 1 : ℤ) =
      ((W:ℤ)+1)*(((T:ℤ)+1)*161304451-q*3432676543450)-
        (((T:ℤ)+1)*3599418474025262350-q*97507793243788489904650) := by
  have ss := dimension_eq_moments 1048575 W 4200 q T 40500 1 (by decide) (by decide) h r
  dsimp only at ss
  rw [source_moments_40500] at ss
  dsimp only at ss
  zify at ss
  linear_combination ss

private theorem cofactor_linear_eq (W WF q T H : ℕ) (hW : WF≤W) (hT : H≤T)
    (h : 1048575*40495≤W-WF) (r : q*40495≤T-H+1) :
    (linearDimension 1048575 (W-WF) 4199 q (T-H) 40495 2 : ℤ) =
      ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*161247152-q*3431014857244)-
        (((T:ℤ)-H+1)*3597676071608333052-q*97448488715068096443994) := by
  have cs := dimension_eq_moments 1048575 (W-WF) 4199 q (T-H) 40495 2 (by decide) (by decide) h r
  dsimp only at cs
  rw [cofactor_moments_40495] at cs
  dsimp only at cs
  zify [hW,hT] at cs
  linear_combination cs

private theorem endpoint_cofactor_room (q H : ℕ) (hq : q=1 ∨ q=2)
    (hi : H≤106*q) : q*40495≤850000000*q-H+1 := by
  rcases hq with rfl|rfl <;> omega

theorem surplus_of_exact_margin {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (height : mixed q f.F≤106*q)
    (kcap : ∀ i,f.k i≤3)
    (sourceRoom : wY*40500≤weight f) (cofactorRoom : wY*40495≤weight f-f.WF)
    (pos : 0<exactMargin q (weight f) f.WF (mixed q f.F) (count f.k 0)
      (count f.k 1) (count f.k 3) (regular f).card) : Surplus f := by
  classical
  let T := 850000000*q
  let H := mixed q f.F
  let W := weight f
  have hT : H≤T := height.trans (Nat.mul_le_mul_right q (by decide))
  have hW : f.WF≤W := by
    have c : 1≤W-f.WF := (by decide : 1≤wY*40495).trans cofactorRoom
    omega
  have rt : q*40500≤T+1 := by rcases hq with rfl|rfl <;> decide
  have rc : q*40495≤T-H+1 := endpoint_cofactor_room q H hq height
  apply surplus_of_linear_budget hq f height sourceRoom cofactorRoom
  dsimp only
  rw [local_cost_grouped f _ _ kcap]
  have se := source_linear_eq W q T sourceRoom rt
  have ce := cofactor_linear_eq W f.WF q T H hW hT cofactorRoom rc
  change (linearDimension 1048575 (W-f.WF) 4199 q (T-H) 40495 2:ℤ)+
    2*(groupedLocalCost q T H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card+
      (regular f).card*(feeRows 14280 4200 280 40500)*(T+4200*H+1)) <
    (linearDimension 1048575 W 4200 q T 40500 1:ℤ)
  rw [se,ce]
  unfold exactMargin at pos
  dsimp only [T,H,W] at pos ⊢
  linarith only [pos]

end ProximityPrize.SubmissionBinaryLower.B6412H16Total

end Merged_H16TotalArithmetic6407

-- merged module H16TotalEligibility6407
section Merged_H16TotalEligibility6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6412H16Total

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

/-- The exact finite inequalities that pay the P64 total-degree ticket. -/
def Pass {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) : Prop :=
  wY*40500≤weight f ∧ wY*40495≤weight f-f.WF ∧
    ∀ qp : ℕ, qp=1 ∨ qp=2 → ∀ upper : Bool,
      0<encodedMargin qp upper f.WF (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f)

def Failed {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) : Prop := ¬Pass f

theorem mixed_lower {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) : 5*q≤mixed q f.F := by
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
    ((2*(14000*1481386+280*reg+5040*n3)-1:ℕ):ℤ)=
      2*(14000*1481386+280*(reg:ℤ)+5040*(n3:ℤ))-1 := by
  have ap : 1≤2*(14000*1481386+280*reg+5040*n3) := by omega
  rw [Nat.cast_sub ap]
  push_cast <;> rfl

theorem weight_int {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) :
    (weight f:ℤ)=2*(14000*1481386+280*((regular f).card:ℤ)+5040*(count f.k 3:ℤ))-1 :=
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

theorem endpoint_bridge (q W WF H n0 n1 n3 nr ne : ℕ) (hq : q=1 ∨ q=2)
    (lo : 5*q≤H) (hi : H≤106*q) (part : n0+n1+n3+nr+ne=2097152)
    (weight : (W:ℤ)=2*(14000*1481386+280*(nr:ℤ)+5040*(n3:ℤ))-1)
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
  have h106 : mixed q f.F ≤ 106 * q := window.height.le.trans (by omega)
  have pos := endpoint_bridge q (weight f) f.WF (mixed q f.F)
    (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card (exceptionalCount f) hq
    (mixed_lower f) h106 (exceptional_part d cap) (weight_int f) (positive q hq)
  exact surplus_of_exact_margin hq f h106 cap src cof pos

end ProximityPrize.SubmissionBinaryLower.B6412H16Total

end Merged_H16TotalEligibility6407
