import ProximityPrize.SubmissionLower.Seal10Banks
import ProximityPrize.SubmissionLower.Half6990
namespace Research6966.Half6990
open Koala6980.Part29 (fullVolume jetSlots)
set_option maxHeartbeats 4000000

theorem volume_line {h t : ℕ} (lo : 2390 ≤ h) (hi : h ≤ 2619)
    (wide : 4010*(131071-h) < t) (top : t ≤ 518471088) :
    fullVolume 4010 900 t (131071-h) + 3208461*(518471088-t) =
      746721799339263 + (h-2390)*7124391705 := by
  unfold fullVolume
  omega

def demand (x y r cost : ℕ) : ℕ :=
  (x+y+2)*7300558810812 + 2*(cost+(x+1)*(y+1)*3208461*r)

theorem extend_height {h z q : ℕ} (lo : 2390 ≤ h)
    (test : 2390*q < z*4544512687359) :
    h*q < z*(4544512687359+(h-2390)*7124391705) := by
  have bound : q ≤ z*7124391705 := by omega
  have more := Nat.mul_le_mul_left (h-2390) bound
  calc
    h*q = 2390*q + (h-2390)*q := by rw [← Nat.add_mul, Nat.add_sub_of_le lo]
    _ < z*4544512687359 + (h-2390)*(z*7124391705) := Nat.add_lt_add_of_lt_of_le test more
    _ = _ := by ring

theorem supply_line {h x y r cost : ℕ} (lo : 2390 ≤ h) (hi : h ≤ 2619) (small : r ≤ 200)
    (test : 2390*demand x y r cost < (x+1)*(y+1)*4544512687359) :
    (x+1)*(y+1)*742177286651904 + h*(x+y+2)*7300558810812 + 2*h*cost <
      (x+1)*(y+1)*fullVolume 4010 900 (518471088-2*h*r) (131071-h) := by
  have le := Nat.mul_le_mul_left (2*h) small
  have wide : 4010*(131071-h) < 518471088-2*h*r := by omega
  have eq := volume_line lo hi wide (Nat.sub_le _ _)
  rw [Nat.sub_sub_self (by omega : 2*h*r ≤ 518471088)] at eq
  have aux := extend_height lo test
  unfold demand at aux
  apply (add_lt_add_iff_right ((x+1)*(y+1)*(3208461*(2*h*r)))).mp
  rw [← Nat.mul_add ((x+1)*(y+1)) (fullVolume _ _ _ _) _, eq]
  calc
    _ = (x+1)*(y+1)*742177286651904 +
        h*((x+y+2)*7300558810812 + 2*(cost+(x+1)*(y+1)*3208461*r)) := by ring
    _ < (x+1)*(y+1)*742177286651904 +
        (x+1)*(y+1)*(4544512687359+(h-2390)*7124391705) := Nat.add_lt_add_left aux _
    _ = _ := by ring
#print axioms supply_line
end Research6966.Half6990
