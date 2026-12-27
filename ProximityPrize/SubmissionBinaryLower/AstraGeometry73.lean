import ProximityPrize.SubmissionBinaryLower.AstraFibre73
import ProximityPrize.SubmissionBinaryLower.Res53
import ProximityPrize.SubmissionBinaryLower.AstraDue73
import ProximityPrize.SubmissionBinaryLower.AstraSlot73
import ProximityPrize.SubmissionBinaryLower.AstraPair73

namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47.Graph47
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant
open B6407NativePlace AlphaTerminalLog6430 B6430Wall1R T60 N47 Lanes73
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r₀ : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
variable {v : L}

theorem marked_resultant73 (data : A.TerminalData B r₀) (input : NativeInputs A r₀)
    {kind : TerminalSiteKind} (site : TerminalSiteAt D v kind) {m : ℤ}
    (pr : TerminalPointRows kind (data.pointNumbers v m))
    (mark : Mark73 kind (data.pointNumbers v m)) :
    (rootMultiplicity v (resultant47 D) : ℤ) =
      11*kind.isNode + (data.pointNumbers v m).leading + 8 := by
  rw [re73,ord]
  have re := data.resultant_order input.p2 input.q2 input.r2 v
  rw [site.site_values.1, extended_polynomial_order] at re
  let n := data.pointNumbers v m
  change (rootMultiplicity v (D.ResY.map ι) : ℤ) =
    11*kind.isNode+n.leading+n.finalSource+4*n.resultantDirection at re
  obtain ⟨_,_,e,_,_,_,_,_,_,dir,_⟩ := mark.orders pr
  dsimp only [n] at re
  rw [re,e,dir]
  ring

theorem marked_units73 (data : A.TerminalData B r₀) (input : NativeInputs A r₀)
    {kind : TerminalSiteKind} (site : TerminalSiteAt D v kind) {m : ℤ}
    (pr : TerminalPointRows kind (data.pointNumbers v m))
    (mark : Mark73 kind (data.pointNumbers v m))
    {U : Finset K} {P S : K → K[X]} {r t u g : K[X]} {ix loss : ℕ}
    (a : Graph47 D U P S r t u g ix loss) :
    ord v r = 0 ∧ ord v (t^2*u) = 0 := by
  by_cases on : ∃ j : I, v = x j
  · obtain ⟨j,rfl⟩ := on
    exact a.grid_units73 j (mark.node site rfl)
  apply a.outside_units73
  have re := marked_resultant73 data input site pr mark
  have off : kind.isNode = 0 :=
    site.site_values.1.symm.trans (square_polar_order_locator_exterior v on)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hi,_⟩ := mark.orders pr
  omega

-- The geometric obligation left by the reduction. It mentions no decks, rewards,
-- refunds or costs. Distinct exceptional lanes do not need a pair estimate.
def Classifies73 (D : KerD45Data) (v : L) : Prop :=
  ∀ {U : Finset K} {P S : K → K[X]} {r t u g : K[X]} {ix loss : ℕ},
    Graph47 D U P S r t u g ix loss → ChartNative47 D →
    ord v r = 0 → ord v (t^2*u) = 0 →
    ∃ (f : Fibre) (hit dep : K → ℕ) (z : L),
      ((Lanes73.grid f = 0 ∧ (¬ ∃ j : I, v = x j) ∧ ∀ i, hit i = 0) ∨
       (Lanes73.grid f = 1 ∧ ∃ j : I, v = x j ∧ z = y D j ∧ hit = fun i => getFit D P S t i j)) ∧
      Lanes73.res f ≤ rootMultiplicity v (resultant47 D) ∧
      (∀ i ∈ U, State f (ord v (hval D P S t i)) (hit i) (dep i)) ∧
      (∀ i ∈ U, ∀ j ∈ U, i ≠ j → (f ≠ .exceptional ∨ hit i = hit j) →
        min (dep i) (dep j) ≤ ord v (dif P S i j))

def FibreLaw73 (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q) (r₀ : K[X]) : Prop :=
  ∀ (data : A.TerminalData B r₀) (_ : NativeInputs A r₀)
    {v : L} {kind : TerminalSiteKind} (_ : TerminalSiteAt D v kind) {m : ℤ},
    TerminalPointRows kind (data.pointNumbers v m) →
    Mark73 kind (data.pointNumbers v m) → Classifies73 D v

theorem eligible_of_mark73 (law : FibreLaw73 A B r₀)
    (data : A.TerminalData B r₀) (input : NativeInputs A r₀) {kind : TerminalSiteKind}
    (site : TerminalSiteAt D v kind) {m : ℤ}
    (pr : TerminalPointRows kind (data.pointNumbers v m))
    (mark : Mark73 kind (data.pointNumbers v m)) : Eligible73 D v := by
  intro U P S r t u g ix loss a ct hr hp
  obtain ⟨f,hit,dep,z,branch,cost,states,pairs⟩ := law data input site pr mark a ct hr hp
  have point (i : K) (hi : i ∈ U) :=
    laneSlot73_points (hit:=hit) (dep:=dep) (i:=i) z (states i hi)
  refine ⟨laneSlot73 z f hit dep, hit, Lanes73.grid f, ?_, ?_, ?_, ?_⟩
  · rcases branch with away | ⟨on,j,atj,rfl,hits⟩
    · exact .inl away
    obtain ⟨ky,wt⟩ := Lanes73.key (y D j) on
    exact .inr ⟨on,j,atj,mark.node site atj,hits,ky,wt,fun i hi => (point i hi).2.2.2 on⟩
  · change (deck z f).cost + 200000000 ≤ _
    rw [Lanes73.cost]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ cost) _
  · intro i hi
    obtain ⟨credit,cnt,diag,_⟩ := point i hi
    exact ⟨credit.ge, cnt.symm ▸ diag⟩
  · intro i hi j hj ne
    exact laneSlot73_pair (hit:=hit) (dep:=dep) (i:=i) (j:=j) z
      (states i hi) (states j hj) (pairs i hi j hj ne)

theorem cash_le_rebate73 (law : FibreLaw73 A B r₀) (cut pole : K[X]) :
    cash73 A B r₀ cut pole ≤ rebate73 D cut pole := by
  unfold cash73 rebate73
  apply Finset.sum_le_sum
  intro v _
  rw [due73]
  split <;> rename_i pos
  · refine max_le (le_max_left _ _) ?_
    split <;> rename_i cl
    · obtain ⟨hr,hp,data,input,kind,m,site,pr,mark⟩ := cl
      have guard : Guard73 D cut pole v :=
        ⟨hr,hp,by rw [re73]; exact pos,eligible_of_mark73 law data input site pr mark⟩
      rw [refund73,if_pos guard]
      exact le_max_right _ _
    · exact Nat.zero_le _
  · exact Nat.zero_le _
end
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47.Graph47
