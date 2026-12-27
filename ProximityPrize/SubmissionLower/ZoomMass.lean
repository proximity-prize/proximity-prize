import ProximityPrize.SubmissionLower.DiagPhysical
set_option linter.all false

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false

/- AtlasTally71 -/
section
set_option maxHeartbeats 4500000
set_option maxRecDepth 22000
namespace Atlas71.Physical.Zoom
open Koala7054.Columns
open Koala7000.TriNodeRank Koala7000.Plucker


/-- Verify a sum on a consecutive range by its scaled first difference.
The factor 60 clears all denominators of the antiderivatives used below. -/
private theorem extendCols (f : ℕ → ℤ) (m n : ℕ) (p : ℕ → ℤ)
    (a b : ℤ) (ha : tally f m = a)
    (hd : ∀ k : ℕ, k < n → 60 * f (m+k) = p (k+1) - p k)
    (hb : 60*b = 60*a + (p n - p 0)) : tally f (m+n) = b := by
  suffices he : 60 * tally f (m+n) = 60 * tally f m + (p n - p 0) by
    rw [ha, ← hb] at he
    omega
  clear hb
  induction n with
  | zero => simp
  | succ n ih =>
    have h₀ := ih (fun k hk => hd k (Nat.lt_succ_of_lt hk))
    rw [Nat.add_succ, tally, mul_add, h₀, hd n (Nat.lt_succ_self _)]
    ring

/-- Pair consecutive columns in the middle range where the two clipped
lengths agree. This removes a division by two from the summand. -/
private theorem extendPairs (f : ℕ → ℤ) (m n : ℕ) (p : ℕ → ℤ)
    (a b : ℤ) (ha : tally f m = a)
    (hd : ∀ k : ℕ, k < n →
      60 * (f (m+2*k) + f (m+2*k+1)) = p (k+1) - p k)
    (hb : 60*b = 60*a + (p n - p 0)) : tally f (m+2*n) = b := by
  suffices he : 60 * tally f (m+2*n) = 60 * tally f m + (p n - p 0) by
    rw [ha, ← hb] at he
    omega
  clear hb
  induction n with
  | zero => simp
  | succ n ih =>
    have h₀ := ih (fun k hk => hd k (Nat.lt_succ_of_lt hk))
    rw [show m+2*n.succ = m+2*n+1+1 by omega, tally, tally, add_assoc,
      mul_add, h₀, hd n (Nat.lt_succ_self _)]
    ring

private theorem tableParts {a b c d x y z v : ℤ}
    (ha : a = x) (hb : b = y) (hc : c = z) (hd : d = v) :
    Table.mk a b c d = Table.mk x y z v := by rw [ha, hb, hc, hd]

private theorem sumAtoms0 : tally (fun a => (atoms 880210 289350 a : ℤ)) 144676 = 8202564254470586 := by
  refine extendCols (fun a => (atoms 880210 289350 a : ℤ)) 0 144676
    (fun i => let x := (i:ℤ); -20*x^3 + 26406330*x^2 + 26406350*x)
    0 8202564254470586 (by rfl) ?_ (by decide)
  intro k hk
  have ht : (0+k) ≤ 880210+1 := by omega
  have hr0 : radius 289350 (0+k) = (0+k) := by unfold radius; omega
  simp only [atoms, hr0]
  push_cast [Nat.cast_sub ht]
  ring

private theorem sumAtoms1 : tally (fun a => (atoms 880210 289350 a : ℤ)) 289351 = 15395610651067136 := by
  refine extendCols (fun a => (atoms 880210 289350 a : ℤ)) 144676 144675
    (fun i => let x := (i:ℤ); 20*x^3 - 26406330*x^2 + 6384837973810*x)
    8202564254470586 15395610651067136 sumAtoms0 ?_ (by decide)
  intro k hk
  have ht : (144676+k) ≤ 880210+1 := by omega
  have hr0 : radius 289350 (144676+k) = (289350-(144676+k)) := by unfold radius; omega
  simp only [atoms, hr0]
  have hw : (144676+k) ≤ 289350 := by omega
  push_cast [Nat.cast_sub ht, Nat.cast_sub hw]
  ring

private theorem sumDegree0 : tally (fun a => (atoms 880210 289350 a : ℤ)*(880210+a)) 144676 = 7998946435703074197710 := by
  refine extendCols (fun a => (atoms 880210 289350 a : ℤ)*(880210+a)) 0 144676
    (fun i => let x := (i:ℤ); -15*x^4 + 30*x^3 + 23243115729315*x^2 + 23243115729270*x)
    0 7998946435703074197710 (by rfl) ?_ (by decide)
  intro k hk
  have ht : (0+k) ≤ 880210+1 := by omega
  have hr0 : radius 289350 (0+k) = (0+k) := by unfold radius; omega
  simp only [atoms, hr0]
  push_cast [Nat.cast_sub ht]
  ring

private theorem sumDegree1 : tally (fun a => (atoms 880210 289350 a : ℤ)*(880210+a)) 289351 = 15705711617121375196760 := by
  refine extendCols (fun a => (atoms 880210 289350 a : ℤ)*(880210+a)) 144676 144675
    (fun i => let x := (i:ℤ); 15*x^4 + 2893490*x^3 - 23871045738315*x^2 + 6543727859211649810*x)
    7998946435703074197710 15705711617121375196760 sumDegree0 ?_ (by decide)
  intro k hk
  have ht : (144676+k) ≤ 880210+1 := by omega
  have hr0 : radius 289350 (144676+k) = (289350-(144676+k)) := by unfold radius; omega
  simp only [atoms, hr0]
  have hw : (144676+k) ≤ 289350 := by omega
  push_cast [Nat.cast_sub ht, Nat.cast_sub hw]
  ring

private theorem sumIncome0 : tally (fun a => (atoms 880210 289350 a : ℤ)*(2*a+radius 289350 a)) 144676 = 2336902059826559083950 := by
  refine extendCols (fun a => (atoms 880210 289350 a : ℤ)*(2*a+radius 289350 a)) 0 144676
    (fun i => let x := (i:ℤ); -45*x^4 + 52812690*x^3 + 45*x^2 - 52812690*x)
    0 2336902059826559083950 (by rfl) ?_ (by decide)
  intro k hk
  have ht : (0+k) ≤ 880210+1 := by omega
  have hr0 : radius 289350 (0+k) = (0+k) := by unfold radius; omega
  simp only [atoms, hr0]
  push_cast [Nat.cast_sub ht]
  ring

private theorem sumIncome1 : tally (fun a => (atoms 880210 289350 a : ℤ)*(2*a+radius 289350 a)) 289351 = 5793583847351822550000 := by
  refine extendCols (fun a => (atoms 880210 289350 a : ℤ)*(2*a+radius 289350 a)) 144676 144675
    (fun i => let x := (i:ℤ); 15*x^4 - 8923710*x^3 - 8268601594515*x^2 + 2771182494006273210*x)
    2336902059826559083950 5793583847351822550000 sumIncome0 ?_ (by decide)
  intro k hk
  have ht : (144676+k) ≤ 880210+1 := by omega
  have hr0 : radius 289350 (144676+k) = (289350-(144676+k)) := by unfold radius; omega
  simp only [atoms, hr0]
  have hw : (144676+k) ≤ 289350 := by omega
  push_cast [Nat.cast_sub ht, Nat.cast_sub hw]
  ring

private theorem sumSpread0 : tally (spread 880210 289350) 144676 = 21350966383851925926964120080 := by
  refine extendCols (spread 880210 289350) 0 144676
    (fun i => let x := (i:ℤ); -960*x^5 + 1422294240*x^4 - 511665937320480*x^3 + 108365325718966226160*x^2 + 108365837386325841840*x)
    0 21350966383851925926964120080 (by rfl) ?_ (by decide)
  intro k hk
  have ht : (0+k) ≤ 880210+1 := by omega
  have hr0 : radius 289350 (0+k) = (0+k) := by unfold radius; omega
  simp only [spread, atoms, hr0]
  push_cast [Nat.cast_sub ht]
  ring

private theorem sumSpread1 : tally (spread 880210 289350) 289351 = 37082472829718868503887961760 := by
  refine extendCols (spread 880210 289350) 144676 144675
    (fun i => let x := (i:ℤ); 384*x^5 - 476042880*x^4 + 175897657910880*x^3 - 70750652930984033520*x^2 + 14351683162934395837865136*x)
    21350966383851925926964120080 37082472829718868503887961760 sumSpread0 ?_ (by decide)
  intro k hk
  have ht : (144676+k) ≤ 880210+1 := by omega
  have hr0 : radius 289350 (144676+k) = (289350-(144676+k)) := by unfold radius; omega
  simp only [spread, atoms, hr0]
  have hw : (144676+k) ≤ 289350 := by omega
  push_cast [Nat.cast_sub ht, Nat.cast_sub hw]
  ring

private theorem sumNodes0 : tally (columnRank 644951 880210 289350) 18030 = 714267419226990907200 := by
  refine extendCols (columnRank 644951 880210 289350) 0 18030
    (fun i => let x := (i:ℤ); 240*x^4 - 542567640*x^3 + 141528563794920*x^2 + 141529106362800*x)
    0 714267419226990907200 (by rfl) ?_ (by decide)
  intro k hk
  have hc0 : min (radius 289350 (0+k)+1)
      (((((644951:ℕ):ℤ)+(289350:ℕ)-(880210:ℕ)-2*((0+k):ℕ)+radius 289350 (0+k)-1)+1).toNat/2) = (0+k)+1 := by
    unfold radius
    omega
  have hr0 : radius 289350 (0+k) = (0+k) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hr0]
  simp only [quadratic]
  push_cast
  ring

private theorem sumNodes1 : tally (columnRank 644951 880210 289350) 54090 = 5515968860617210191180 := by
  refine extendPairs (columnRank 644951 880210 289350) 18030 18030
    (fun i => let x := (i:ℤ); 10320*x^4 - 4202075040*x^3 + 450596786572920*x^2 + 9160306339333740360*x)
    714267419226990907200 5515968860617210191180 sumNodes0 ?_ (by decide)
  intro k hk
  have hc0 : min (radius 289350 (18030+2*k)+1)
      (((((644951:ℕ):ℤ)+(289350:ℕ)-(880210:ℕ)-2*((18030+2*k):ℕ)+radius 289350 (18030+2*k)-1)+1).toNat/2) = 18030-k := by
    unfold radius
    omega
  have hr0 : radius 289350 (18030+2*k) = (18030+2*k) := by unfold radius; omega
  have hc1 : min (radius 289350 (18030+2*k+1)+1)
      (((((644951:ℕ):ℤ)+(289350:ℕ)-(880210:ℕ)-2*((18030+2*k+1):ℕ)+radius 289350 (18030+2*k+1)-1)+1).toNat/2) = 18030-k := by
    unfold radius
    omega
  have hr1 : radius 289350 (18030+2*k+1) = (18030+2*k+1) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hc1, hr0, hr1]
  simp only [quadratic]
  have hp : k ≤ 18030 := by omega
  push_cast [Nat.cast_sub hp]
  ring

private theorem sumNodes2 : tally (columnRank 644951 880210 289350) 144676 = 25461303710169380828112 := by
  refine extendCols (columnRank 644951 880210 289350) 54090 90586
    (fun i => let x := (i:ℤ); 630*x^4 - 432224460*x^3 + 60858889246530*x^2 + 10776367073831794020*x)
    5515968860617210191180 25461303710169380828112 sumNodes1 ?_ (by decide)
  intro k hk
  have hc0 : min (radius 289350 (54090+k)+1)
      (((((644951:ℕ):ℤ)+(289350:ℕ)-(880210:ℕ)-2*((54090+k):ℕ)+radius 289350 (54090+k)-1)+1).toNat/2) = 0 := by
    unfold radius
    omega
  have hr0 : radius 289350 (54090+k) = (54090+k) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hr0]
  simp only [quadratic]
  push_cast
  ring

private theorem sumNodes3 : tally (columnRank 644951 880210 289350) 289351 = 34058701903539591922212 := by
  refine extendCols (columnRank 644951 880210 289350) 144676 144675
    (fun i => let x := (i:ℤ); -810*x^4 + 516447540*x^3 - 123217252235550*x^2 + 13035121813148354820*x)
    25461303710169380828112 34058701903539591922212 sumNodes2 ?_ (by decide)
  intro k hk
  have hc0 : min (radius 289350 (144676+k)+1)
      (((((644951:ℕ):ℤ)+(289350:ℕ)-(880210:ℕ)-2*((144676+k):ℕ)+radius 289350 (144676+k)-1)+1).toNat/2) = 0 := by
    unfold radius
    omega
  have hr0 : radius 289350 (144676+k) = (289350-(144676+k)) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hr0]
  simp only [quadratic]
  have hw : (144676+k) ≤ 289350 := by omega
  push_cast [Nat.cast_sub hw]
  ring

theorem counts : table 880210 289350 =
    ⟨15395610651067136,15705711617121375196760,5793583847351822550000,37082472829718868503887961760⟩ :=
  tableParts sumAtoms1 sumDegree1 sumIncome1 sumSpread1
theorem grid : nodeFee 880210 289350 644951 = 34058701903539591922212 :=
  sumNodes3
end Atlas71.Physical.Zoom
end

/- AtlasNumbers71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical.Zoom
open Koala7054.Columns
open Koala7000.TriNodeRank Koala7000.Plucker
open Koala6971.Order2 (Source2)
open K1 (I K p)
open K1_14 (L)
open K1_14_1 (PoleData CRTLift)
def horizon (h : ℕ) := 644951*178363+2*h*(880210+289350)
theorem count : (triCount 880210 289350 289350 (289350/2) : ℤ) = 15395610651067136 := by
  rw [← table_count, counts]
theorem degree : (triDegreeSum 880210 289350 289350 (289350/2) : ℤ) = 7852855808560687598380 := by
  have h := table_degree (D:=880210) (w:=289350) (by decide)
  rw [counts] at h
  dsimp only at h
  omega
theorem income : (triIndexSum 880210 289350 289350 (289350/2) : ℤ) = 2896791923675911275000 := by
  have h := table_income 880210 289350
  rw [counts] at h
  dsimp only at h
  omega
theorem rank : (triRank 644951 880210 289350 289350 (289350/2) : ℤ) = 2838225158628299326851 := by
  have h := table_rank (D:=880210) (w:=289350) (S:=644951) (by decide) (by decide)
  rw [grid] at h
  omega
theorem loss : (pluckerG 880210 289350 289350 (289350/2) (880210+289350) 0 : ℤ) ≤ 1528045743130407229922844789 := by
  have h := Offset.trimmed (D:=880210) (w:=289350) (j:=44332) (by decide) (by decide) (by decide)
  rw [counts] at h
  dsimp only at h
  omega
theorem small_height {h : ℕ} (hi : h ≤ 5433) : horizon h < 60*K1.p := by
  unfold horizon
  change _ < 60*2130706433
  omega

end Atlas71.Physical.Zoom
end
end
