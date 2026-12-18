import ProximityPrize.SubmissionBinaryLower.FourthPoleFinish48
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Pole48
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem
open P64Found P64LineOrder
open scoped BigOperators Classical
set_option maxHeartbeats 520000
set_option maxRecDepth 5200
local notation (priority := high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open B6407MixedGradedShear B6402ExceptionalSystem B6407TotalDegree P64Caps.Weighted
namespace Count
def height (d k:ℕ):ℕ:=
 if k<10392 then
  (23570240000+433612000*d-1048575*k-2077400*(15392-k))/2+1
 else
  (23610000000+433612000*d-1048575*k-2085352*(15392-k))/2+1
def charge (d k:ℕ):ℤ:=(6640-free 2072 1328 k:ℕ)*(height d k:ℤ)
def ant (a b c e:ℤ) (k:ℕ):ℤ:=
 let n:ℤ:=k
 a*c*(n-1)*n*(2*n-1)+3*(a*e+b*c)*n*(n-1)+6*b*e*n
theorem delta (a b c e:ℤ) (k:ℕ):
  ant a b c e (k+1)-ant a b c e k=6*(a*k+b)*(c*k+e):=by
 dsimp only [ant]
 push_cast
 ring
theorem chunk (d i j:ℕ) (a b c e:ℤ) (ij:i≤ j)
  (bound:∀k∈Finset.Ico i j,
   (4:ℤ)*(6640-free 2072 1328 k:ℕ)≤ a*k+b∧2*(height d k:ℤ)≤ c*k+e):
  48*(∑k∈Finset.Ico i j,charge d k)≤ ant a b c e j-ant a b c e i:=by
 rw [←Finset.sum_Ico_sub (ant a b c e) ij,Finset.mul_sum]
 refine Finset.sum_le_sum fun k hk=>?_
 rw [delta]
 unfold charge
 obtain ⟨l,r⟩:=bound k hk
 have t:=mul_le_mul l r (by positivity) (le_trans (by positivity) l)
 linarith only [t]
set_option maxHeartbeats 1300000 in
theorem total (d:ℕ) (lo:36≤ d):
  ∑ k∈Finset.range 21826,charge d k≤161918584534600340+23312030461040000*(d:ℤ):=by
 have z: ∑ k∈Finset.range 2976,charge d k=0:=by
  refine Finset.sum_eq_zero fun k hk=>?_
  rw [Finset.mem_range] at hk
  have e:6640-free 2072 1328 k=0:=by unfold free;omega
  simp [charge,e]
 let e:ℤ:=23610000002+433612000*(d:ℤ)
 let f:ℤ:=e-2085352*15392
 let g:ℤ:=23570240002+433612000*(d:ℤ)-2077400*15392
 have t1:=chunk d 2976 8288 5 (-14880) 1028825 g (by decide)
  (fun k hk=>by rw [Finset.mem_Ico] at hk;dsimp [free,height,g];split_ifs <;> omega)
 have t2:=chunk d 8288 10392 0 26560 1028825 g (by decide)
  (fun k hk=>by rw [Finset.mem_Ico] at hk;dsimp [free,height,g];split_ifs <;> omega)
 have t4:=chunk d 10392 15392 0 26560 1036777 f (by decide)
  (fun k hk=>by rw [Finset.mem_Ico] at hk;dsimp [free,height,e,f];split_ifs <;> omega)
 have t3:=chunk d 15392 21826 0 26560 (-1048575) e (by decide)
  (fun k hk=>by rw [Finset.mem_Ico] at hk;dsimp [free,height,e];split_ifs <;> omega)
 rw [←Finset.sum_range_add_sum_Ico (charge d) (show 15392≤21826 by decide),
  ←Finset.sum_range_add_sum_Ico (charge d) (show 10392≤15392 by decide),
  ←Finset.sum_range_add_sum_Ico (charge d) (show 8288≤10392 by decide),
  ←Finset.sum_range_add_sum_Ico (charge d) (show 2976≤8288 by decide),z]
 unfold ant at t1 t2 t3 t4
 dsimp [e,f,g] at t1 t2 t3 t4
 linarith only [t1,t2,t3,t4]
def charge53 (d k:ℕ):ℤ:=(4000-free 2072 800 k:ℕ)*(height d k:ℤ)
theorem chunk53 (d i j:ℕ) (a b c e:ℤ) (ij:i≤ j)
  (bound:∀k∈Finset.Ico i j,
   (4:ℤ)*(4000-free 2072 800 k:ℕ)≤ a*k+b∧2*(height d k:ℤ)≤ c*k+e):
  48*(∑k∈Finset.Ico i j,charge53 d k)≤ ant a b c e j-ant a b c e i:=by
 rw [←Finset.sum_Ico_sub (ant a b c e) ij,Finset.mul_sum]
 refine Finset.sum_le_sum fun k hk=>?_
 rw [delta]
 unfold charge53
 obtain ⟨l,r⟩:=bound k hk
 have t:=mul_le_mul l r (by positivity) (le_trans (by positivity) l)
 linarith only [t]
set_option maxHeartbeats 1300000 in
theorem total53 (d:ℕ) (lo:36≤ d):
  ∑ k∈Finset.range 21826,charge53 d k≤103449253004475000+13127603300000000*(d:ℤ):=by
 have z: ∑ k∈Finset.range 5088,charge53 d k=0:=by
  refine Finset.sum_eq_zero fun k hk=>?_
  rw [Finset.mem_range] at hk
  have e:4000-free 2072 800 k=0:=by unfold free;omega
  simp [charge53,e]
 let e:ℤ:=23610000002+433612000*(d:ℤ)
 let f:ℤ:=e-2085352*15392
 let g:ℤ:=23570240002+433612000*(d:ℤ)-2077400*15392
 have t1:=chunk53 d 5088 8288 5 (-25440) 1028825 g (by decide)
  (fun k hk=>by rw [Finset.mem_Ico] at hk;dsimp [free,height,g];split_ifs <;> omega)
 have t2:=chunk53 d 8288 10392 0 16000 1028825 g (by decide)
  (fun k hk=>by rw [Finset.mem_Ico] at hk;dsimp [free,height,g];split_ifs <;> omega)
 have t4:=chunk53 d 10392 15392 0 16000 1036777 f (by decide)
  (fun k hk=>by rw [Finset.mem_Ico] at hk;dsimp [free,height,e,f];split_ifs <;> omega)
 have t3:=chunk53 d 15392 21826 0 16000 (-1048575) e (by decide)
  (fun k hk=>by rw [Finset.mem_Ico] at hk;dsimp [free,height,e];split_ifs <;> omega)
 rw [←Finset.sum_range_add_sum_Ico (charge53 d) (show 15392≤21826 by decide),
  ←Finset.sum_range_add_sum_Ico (charge53 d) (show 10392≤15392 by decide),
  ←Finset.sum_range_add_sum_Ico (charge53 d) (show 8288≤10392 by decide),
  ←Finset.sum_range_add_sum_Ico (charge53 d) (show 5088≤8288 by decide),z]
 unfold ant at t1 t2 t3 t4
 dsimp [e,f,g] at t1 t2 t3 t4
 linarith only [t1,t2,t3,t4]
end Count
end
end ProximityPrize.SubmissionBinaryLower.Pole48
