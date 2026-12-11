import ProximityPrize.SubmissionBinaryLower.OrderProfile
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

private theorem local_12000_2400 : rankKerD 12000 2400 = 313430405600 ∧ localMoment 12000 2400 = 2766791802956200 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_12000_2399 : rankKerD 12000 2399 = 313312314800 ∧ localMoment 12000 2399 = 2765637473043400 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_11999_2399 : rankKerD 11999 2399 = 313257605600 ∧ localMoment 11999 2399 = 2764946471752600 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_11998_2399 : rankKerD 11998 2399 = 313202901199 ∧ localMoment 11998 2399 = 2764255585628202 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_16200_2400 : rankKerD 16200 2400 = 585654667700 ∧ localMoment 16200 2400 = 6805289873274800 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_16197_2399 : rankKerD 16197 2399 = 585203632097 ∧ localMoment 16197 2399 = 6798675523624208 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_12200_2400 : rankKerD 12200 2400 = 324473065700 ∧ localMoment 12200 2400 = 2907378461542800 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_12198_2399 : rankKerD 12198 2399 = 324239281499 ∧ localMoment 12198 2399 = 2904737227920802 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

def exactMargin (q : ℕ) (W WF : ℤ) (H n₀ n₁ n₃ nᵣ : ℕ) : ℤ :=
  let T := 1500000000*q
  ((W+1)*(((T:ℤ)+1)*80059676-q*1430480343300) -
    (((T:ℤ)+1)*1499965831076916700-q*34602429488986674614800)) -
  ((W-WF+2)*(((T:ℤ)-H+1)*80015527-q*1429471862744) -
    (((T:ℤ)-H+1)*1498908363669444527-q*34573003061981781479744)) -
  2*(groupedLocalCost q T H n₀ n₁ n₃ nᵣ+
    nᵣ*(feeRows 12200 2400 200 34550)*(T+2400*H+1))

/-- The solver's integer margin at the endpoints of the native height range (P64 64.10). -/
def encodedMargin (q : ℕ) (upper : Bool) (WF n₀ n₁ n₃ nₑ : ℤ) : ℤ :=
  if q=1 then
    if upper then
      -662046329613646343741580+120021852466475867*WF+328238458277671790*n₀+164112251988022190*n₁-114302240653002784*n₃+442467012800*nₑ
    else
      -662049278740993773156692+120021860708075148*WF+328238243242244196*n₀+164112025682499396*n₁-114315675511027596*n₃+204892383400*nₑ
  else if upper then
      -1324092658785923880991556+240043704852936207*WF+656476916336516378*n₀+328224503866635578*n₁-228604481229794764*n₃+884934025600*nₑ
    else
      -1324098557040618739821780+240043721336134769*WF+656476486265661190*n₀+328224051255589990*n₁-228631350945844388*n₃+409784766800*nₑ

attribute [local irreducible] rankKerD localMoment

theorem exact_endpoint (q : ℕ) (hq : q=1 ∨ q=2) (upper : Bool)
    (W WF : ℤ) (n₀ n₁ n₃ nᵣ nₑ : ℕ)
    (partition : n₀+n₁+n₃+nᵣ+nₑ=2097152)
    (weight : W=2*(12000*1482028+200*(nᵣ:ℤ)+4200*(n₃:ℤ))-1) :
    exactMargin q W WF ((if upper then 108 else 5)*q) n₀ n₁ n₃ nᵣ=
      encodedMargin q upper WF n₀ n₁ n₃ nₑ := by
  rw [weight]
  have part : (nᵣ:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-nₑ := by omega
  rcases hq with rfl|rfl <;> cases upper <;>
    norm_num [exactMargin,encodedMargin,groupedLocalCost,localCost,feeRows,
      local_12000_2400.1, local_12000_2400.2, local_12000_2399.1, local_12000_2399.2, local_11999_2399.1, local_11999_2399.2, local_11998_2399.1, local_11998_2399.2, local_16200_2400.1, local_16200_2400.2, local_16197_2399.1, local_16197_2399.2, local_12200_2400.1, local_12200_2400.2, local_12198_2399.1, local_12198_2399.2,part] <;>
    ring

theorem endpoint_positive (q : ℕ) (W WF : ℤ) (H n₀ n₁ n₃ nᵣ : ℕ)
    (hp : 0<q) (lo : 5*q≤H) (hi : H≤108*q)
    (p : 0<exactMargin q W WF (5*q) n₀ n₁ n₃ nᵣ)
    (p' : 0<exactMargin q W WF (108*q) n₀ n₁ n₃ nᵣ) :
    0<exactMargin q W WF H n₀ n₁ n₃ nᵣ := by
  have eq : (103*(q:ℤ))*exactMargin q W WF H n₀ n₁ n₃ nᵣ =
      ((108*(q:ℤ))-H)*exactMargin q W WF (5*q) n₀ n₁ n₃ nᵣ +
      ((H:ℤ)-5*q)*exactMargin q W WF (108*q) n₀ n₁ n₃ nᵣ := by
    unfold exactMargin groupedLocalCost localCost
    push_cast
    ring
  by_contra! n
  have left : 103*(q:ℤ)*exactMargin q W WF H n₀ n₁ n₃ nᵣ≤0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) n
  have lop : 0≤(H:ℤ)-5*q := by omega
  have hip : 0≤108*(q:ℤ)-H := by omega
  have either : 0<(H:ℤ)-5*q ∨ 0<108*(q:ℤ)-H := by omega
  rcases either with a|a
  · have a0 := mul_pos a p'
    have a1 := mul_nonneg hip p.le
    omega
  · have a0 := mul_pos a p
    have a1 := mul_nonneg lop p'.le
    omega

private theorem source_linear_eq (W q T : ℕ) (h : 1048575*34550≤W) (r : q*34550≤T+1) :
    (linearDimension 1048575 W 2400 q T 34550 1 : ℤ) =
      ((W:ℤ)+1)*(((T:ℤ)+1)*80059676-q*1430480343300)-
        (((T:ℤ)+1)*1499965831076916700-q*34602429488986674614800) := by
  have ss := dimension_eq_moments 1048575 W 2400 q T 34550 1 (by decide) (by decide) h r
  dsimp only at ss
  rw [source_moments] at ss
  dsimp only at ss
  zify at ss
  linear_combination ss

private theorem cofactor_linear_eq (W WF q T H : ℕ) (hW : WF≤W) (hT : H≤T)
    (h : 1048575*34545≤W-WF) (r : q*34545≤T-H+1) :
    (linearDimension 1048575 (W-WF) 2399 q (T-H) 34545 2 : ℤ) =
      ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*80015527-q*1429471862744)-
        (((T:ℤ)-H+1)*1498908363669444527-q*34573003061981781479744) := by
  have cs := dimension_eq_moments 1048575 (W-WF) 2399 q (T-H) 34545 2 (by decide) (by decide) h r
  dsimp only at cs
  rw [cofactor_moments] at cs
  dsimp only at cs
  zify [hW,hT] at cs
  linear_combination cs

private theorem endpoint_cofactor_room (q H : ℕ) (hq : q=1 ∨ q=2)
    (hi : H≤108*q) : q*34545≤1500000000*q-H+1 := by
  rcases hq with rfl|rfl <;> omega

theorem surplus_of_exact_margin {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (height : mixed q f.F≤108*q)
    (kcap : ∀ i,f.k i≤3)
    (sourceRoom : wY*34550≤weight f) (cofactorRoom : wY*34545≤weight f-f.WF)
    (pos : 0<exactMargin q (weight f) f.WF (mixed q f.F) (count f.k 0)
      (count f.k 1) (count f.k 3) (regular f).card) : Surplus f := by
  classical
  let T := 1500000000*q
  let H := mixed q f.F
  let W := weight f
  have hT : H≤T := height.trans (Nat.mul_le_mul_right q (by decide))
  have hW : f.WF≤W := by
    have c : 1≤W-f.WF := (by decide : 1≤wY*34545).trans cofactorRoom
    omega
  have rt : q*34550≤T+1 := by rcases hq with rfl|rfl <;> decide
  have rc : q*34545≤T-H+1 := endpoint_cofactor_room q H hq height
  apply surplus_of_linear_budget hq f height sourceRoom cofactorRoom
  dsimp only
  rw [local_cost_grouped f _ _ kcap]
  have se := source_linear_eq W q T sourceRoom rt
  have ce := cofactor_linear_eq W f.WF q T H hW hT cofactorRoom rc
  change (linearDimension 1048575 (W-f.WF) 2399 q (T-H) 34545 2:ℤ)+
    2*(groupedLocalCost q T H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card+
      (regular f).card*(feeRows 12200 2400 200 34550)*(T+2400*H+1)) <
    (linearDimension 1048575 W 2400 q T 34550 1:ℤ)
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

/-- The exact finite inequalities that pay the P64 total-degree ticket. -/
def Pass {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) : Prop :=
  wY*34550≤weight f ∧ wY*34545≤weight f-f.WF ∧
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
    ((2*(12000*1482028+200*reg+4200*n3)-1:ℕ):ℤ)=
      2*(12000*1482028+200*(reg:ℤ)+4200*(n3:ℤ))-1 := by
  have ap : 1≤2*(12000*1482028+200*reg+4200*n3) := by omega
  rw [Nat.cast_sub ap]
  push_cast <;> rfl

theorem weight_int {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) :
    (weight f:ℤ)=2*(12000*1482028+200*((regular f).card:ℤ)+4200*(count f.k 3:ℤ))-1 :=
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
    (lo : 5*q≤H) (hi : H≤108*q) (part : n0+n1+n3+nr+ne=2097152)
    (weight : (W:ℤ)=2*(12000*1482028+200*(nr:ℤ)+4200*(n3:ℤ))-1)
    (positive : ∀ upper : Bool,0<encodedMargin q upper WF n0 n1 n3 ne) :
    0<exactMargin q W WF H n0 n1 n3 nr := by
  have atEnd (upper : Bool) :
      0<exactMargin q W WF ((if upper then 108 else 5)*q) n0 n1 n3 nr := by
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
  have h108 : mixed q f.F ≤ 108 * q := window.height.le.trans (by omega)
  have pos := endpoint_bridge q (weight f) f.WF (mixed q f.F)
    (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card (exceptionalCount f) hq
    (mixed_lower f) h108 (exceptional_part d cap) (weight_int f) (positive q hq)
  exact surplus_of_exact_margin hq f h108 cap src cof pos

end ProximityPrize.SubmissionBinaryLower.B6407H16Total

end Merged_H16TotalEligibility6407
