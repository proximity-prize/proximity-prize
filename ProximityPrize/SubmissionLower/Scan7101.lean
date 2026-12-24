import ProximityPrize.SubmissionLower.Deep7101

/- Adapted from eylonyogev’s 71.00 proof for the 178460 agreement threshold. -/
set_option linter.unusedSectionVars false
set_option Elab.async false

section
set_option autoImplicit false
set_option maxHeartbeats 99000000
set_option maxRecDepth 75000
namespace Koala73.Slab7101
open Finset Filtration
def U (d v : ℕ) : ℕ :=
  let n := if v ≤ 6000 then v else 0
  match d with
  | 0 => v
  | 1 => n*(n+1)/2
  | 2 => (((2*n+9)*n+10)*n+23)/24
  | 3 => ((((n+12)*n+46)*n+60)*n+143)/144
  | _ => 0
def V (d v : ℕ) : ℕ :=
  let n := if v ≤ 6000 then v else 0
  match d with
  | 1 => (((((6*n+105)*n+650)*n+1680)*n+1584)*n+4319)/4320
  | 2 => (((((3*n+60)*n+430)*n+1320)*n+1512+135*(n%2))*n+4319)/4320
  | 3 => (((((6*n+135)*n+1090)*n+3780)*n+4824+480*min (n%3) 1)*n+12959)/12960
  | _ => 0
end Koala73.Slab7101
end
/- SlabCheck71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 99000000
set_option maxRecDepth 75000
namespace Koala73.Slab7101
open Finset Filtration
theorem valid : TableOK U 3 3301 := tableOK_of_check (by decide +kernel)
theorem passes : trails U V 3 3301 = true := by decide +kernel
end Koala73.Slab7101
end

section
set_option autoImplicit false
set_option maxHeartbeats 99000000
set_option maxRecDepth 75000
namespace Koala73.Slab7101
open Filtration
def columnC (v : ℕ) := (((2*v+21)*v+66)*v+72)/72
def columnK (v : ℕ) :=
  ((((11*v+118)*v+384)*v+314+54*((v+1)%2)+32*((2*v+2)%3))*v+64)/864

theorem columnC_ok :
    allNat (fun v => U 3 (v+1) == U 3 v + columnC v) 3301 = true := by decide +kernel

theorem columnK_ok :
    allNat (fun v => V 1 v + V 2 (v-5) + V 3 (v-5) ==
      V 1 (v-3) + V 2 (v-2) + V 3 (v-6) + columnK v) 3301 = true := by decide +kernel

theorem top3 (B v : ℕ) (hv : v ≤ B+1) :
    tower U V 3 B 3 0 v =
      ↑((B+1)*U 3 v) - (V 1 (v-1) : ℤ) - V 1 (v-2) - V 1 (v-3) +
        V 2 (v-3) + V 2 (v-4) + V 2 (v-5) - V 3 (v-6) := by
  have cut (i n : ℕ) (hi : 0 < i) (hn : n ≤ B+1) :
      V i (n-(B+1)*i) = 0 := by
    rw [Nat.sub_eq_zero_of_le (hn.trans (Nat.le_mul_of_pos_right _ hi))]
    simp only [V,if_pos (Nat.zero_le 6000)]
    split <;> rfl
  simp (disch := omega) only [tower,cut]
  norm_num [Nat.sub_sub]
  ring

def scanWide (B W : ℕ) :=
  if W ≤ B then (B+1)*columnC W - columnK W else scan U V 3 B W

theorem scanWide_eq (B W : ℕ) (hw : W ≤ 3300) : scanWide B W = scan U V 3 B W := by
  unfold scanWide
  split
  · have hC := beq_iff_eq.mp (allNat_get columnC_ok W (by omega))
    have hK := beq_iff_eq.mp (allNat_get columnK_ok W (by omega))
    rw [scan,top3 B (W+1) (by omega),top3 B W (by omega)]
    rw [hC,Nat.mul_add,Nat.add_sub_cancel,
        show W+1-2 = W-1 by omega,show W+1-3 = W-2 by omega,
        show W+1-4 = W-3 by omega,show W+1-5 = W-4 by omega,
        show W+1-6 = W-5 by omega]
    omega
  · rfl

def layersWide (B w q M : ℕ) :=
  sumNat (fun j => if (j+1)*w ≤ 3300 ∧ (j+1)*q ≤ B
    then scanWide (B-(j+1)*q) (3300-(j+1)*w) else 0) M

theorem layersWide_eq (B w q M : ℕ) :
    layers U V 3 3300 B w q M = layersWide B w q M := by
  rw [layers,layersWide,sumNat_eq,sumNat_eq]
  apply Finset.sum_congr rfl
  intro j _
  rw [cells,scanWide_eq _ _ (by omega)]
end Koala73.Slab7101
end

