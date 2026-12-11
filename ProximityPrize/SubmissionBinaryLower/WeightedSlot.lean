import ProximityPrize.SubmissionBinaryLower.WeightedResultant
import ProximityPrize.SubmissionBinaryLower.WeightedEndpoint
import ProximityPrize.SubmissionBinaryLower.B6407CapSound
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BinaryWeightedMultiplicity
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402MixedDegree B6402EndpointBudget
open B6402OrderProfile B6402ResidualGap P64LineOrder P64Caps.Weighted BCHKSSubstitutionVanish
open B6407HybridP64 (A linePow BadOn6407)
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2500000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

structure Ticket where
  plan : Plan
  d : ℕ
  WP : ℕ
  B : ℕ
  D : ℕ
  witness : B6407IntFarkas.CapWitness

def slotBudget (q : ℕ) := q*2100000000000000000

def soundTicketBand (gapLo gapHi budget : ℕ) (t : Ticket) (q : ℕ) : Bool :=
  let p := t.plan
  let h := 1902+q
  decide (p.q=q ∧ 0<p.m ∧ t.d≤p.m ∧ 1≤p.s ∧ p.lo<p.hi ∧ p.hi*wY≤p.WFhi ∧
    p.WFhi≤p.W ∧ p.s*h+h+q*max (p.W/(wY-1)) (p.s+2*(p.m+2*t.d))≤p.cap ∧
    (p.W:ℤ)<(2*(p.m:ℤ)+3*t.d)*A-t.d*((p.WFhi:ℤ)-(wY-1:ℕ)-(gapLo:ℤ)) ∧
    p.W+p.s*(p.WFhi-(wY-1))≤t.WP ∧ t.WP/wY≤t.B ∧ p.s*gapHi≤t.D) &&
  Binary6407NativeCaps.allowance (p.m-t.d) t.B t.WP t.D q p.cap budget t.witness

def soundTicketFor (gapHi : ℕ) (t : Ticket) (q : ℕ) : Bool :=
  soundTicketBand 22000 gapHi (slotBudget q) t q

def soundTicket := soundTicketFor 62914

theorem labels_of_ticket_band (gapLo gapHi budget : ℕ) {u₀ u₁ : I → K} {q : ℕ} (hq : q=1 ∨ q=2) (f : B6402HardFactor.Model u₀ u₁ q)
    (x : Fin 23 → ℚ) (counts : ∀ j : Fin 4,x ⟨j.val,by omega⟩=(count f.k j:ℚ)/N)
    (cval : x 22*wY=f.WF) (H : ℕ) (height : mixed q f.F=H)
    (lowH : 5*q≤H) (highH : H≤1902+q) (t : Ticket) (ticket : soundTicketBand gapLo gapHi budget t q=true)
    (low : t.plan.lo≤x 22) (high : x 22≤t.plan.hi)
    (L : holds t.plan t.d (5*q) x) (U : holds t.plan t.d ((1902:ℚ)+q) x)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY) (atleast : ∀ z∈S,A≤(Az z).card)
    (agree : ∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (onF : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
    (lower : ∀ z∈S,(gapLo:ℤ)≤(f.WF:ℤ)-(wY-1:ℕ)-∑ i∈Az z,charge (f.k i))
    (upper : ∀ z∈S,(f.WF:ℤ)-(wY-1:ℕ)-(∑ i∈Az z,charge (f.k i))≤gapHi) :
    S.card≤budget := by
  classical
  simp only [soundTicketBand,Bool.and_eq_true,decide_eq_true_eq] at ticket
  obtain ⟨⟨qe,pm,dm,ps,span,wcap,wW,cap,load,wp,Bcap,dcap⟩,native⟩ := ticket
  let p := t.plan
  change t.d≤p.m at dm
  let T := p.cap-p.s*H
  have wf : f.WF≤p.WFhi := by
    have e := (mul_le_mul_of_nonneg_right high (Nat.cast_nonneg wY)).trans wcap
    rw [cval] at e
    exact_mod_cast e
  have hSH := Nat.mul_le_mul_left p.s highH
  have hwmax : q*(p.W/(wY-1))≤q*max (p.W/(wY-1)) (p.s+2*(p.m+2*t.d)) := Nat.mul_le_mul_left _ (le_max_left _ _)
  have hlmax := Nat.mul_le_mul_left q (le_max_right (p.W/(wY-1)) (p.s+2*(p.m+2*t.d)))
  change p.s*(1902+q)+(1902+q)+q*max (p.W/(wY-1)) (p.s+2*(p.m+2*t.d))≤p.cap at cap
  have tcap : T+p.s*H=p.cap := by dsimp [T]; omega
  have ht : H≤T := by omega
  have gc : q*(p.W/(wY-1))≤T-H+1 := by omega
  have lc i : q*(p.s+2*mult p.m t.d (f.k i))≤T-H+1 := by
    have e : mult p.m t.d (f.k i)≤p.m+2*t.d := by
      unfold mult
      have := Nat.mul_le_mul_right t.d (show 3-min (f.k i) 3≤3 by omega)
      omega
    have le := Nat.mul_le_mul_left q (by omega : p.s+2*mult p.m t.d (f.k i)≤p.s+2*(p.m+2*t.d))
    omega
  have hk i := BinaryOrderCap.order_le_three (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
  have actual := interpolate_height p t.d H (5*q) (1902+q) x (by exact_mod_cast lowH) (by exact_mod_cast highH) L U
  have paid := weighted_paid p t.d f.WF H T f.k hk x counts pm tcap ht (wf.trans wW) wf low high span cval.le actual
  have weightLoad : (p.W:ℤ)<(2*(p.m:ℤ)+3*t.d)*A-t.d*((f.WF:ℤ)-(wY-1:ℕ)-(gapLo:ℤ)) := by
    have sub : (f.WF:ℤ)-(wY-1:ℕ)-(gapLo:ℤ)≤(p.WFhi:ℤ)-(wY-1:ℕ)-(gapLo:ℤ) := by omega
    exact load.trans_le (sub_le_sub_left (mul_le_mul_of_nonneg_left sub (Int.natCast_nonneg t.d)) _)
  rw [show p.q=q from qe] at paid
  obtain ⟨G,proper,gW,gT,line,each⟩ := resultant_for_slot (by decide : 1<wY) ps ht dm
    BinaryIRSProfile.domain (linePow u₀ u₁ q) (B6407HybridP64.linePow_natDegree_le u₀ u₁ q) f.k
    f.fc f.F f.eq f.fw height f.slope f.invariant f.irreducible f.lifted f.ord f.exactOrd gc lc paid
    ((f.WF:ℤ)-(wY-1:ℕ)) (gapLo:ℤ) gapHi weightLoad
  let R := resultant f.F G 1 p.s
  have original := weightedSupportDegree_resultant_le f.F G wY f.WF p.W 1 p.s f.fw.le gW (by simpa using f.lower)
  have before : weightedSupportDegree R wY≤p.W+p.s*(f.WF-(wY-1)) := by simpa [R] using original
  have room : weightedSupportDegree R wY≤t.WP :=
    before.trans ((Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right wf _)) _).trans wp)
  have rb : R.natDegree≤t.B := by
    have e := coeffWeight_le_of_ne R wY R.natDegree (by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr proper)
    apply le_trans _ Bcap
    apply (Nat.le_div_iff_mul_le (by decide : 0<wY)).mpr
    rw [Nat.mul_comm R.natDegree]; omega
  have seedcap j a : ((R.coeff j).coeff a).natDegree≤p.cap := by
    by_cases zero : (R.coeff j).coeff a=0
    · simp [zero]
    have ne := coeff_natDegree (p:=(R.coeff j).coeff a)
    have hh := B6402RegularSystem.resultant_weight f.F G q H T p.s height.le gT a j ((R.coeff j).coeff a).natDegree
      (by change ((R.coeff j).coeff a).coeff ((R.coeff j).coeff a).natDegree≠0; rw [ne]; exact leadingCoeff_ne_zero.mpr zero)
    simp only [zero_mul,zero_add,one_mul] at hh
    omega
  have outputs z (hz : z∈S) := each z (P z) (Az z) (deg z hz) (atleast z hz)
    (fun i h => by simpa only [B6407HybridP64.eval_linePow] using (agree z hz i).mp h) (onF z hz) (lower z hz) (upper z hz)
  apply (Nat.cast_le (α:=ℚ)).mp
  apply B6407CapSound.priced_labels u₀ u₁ (p.m-t.d) t.B p.cap t.WP t.D q budget t.witness hq native R proper
    room rb seedcap S P Az deg (fun z hz => (outputs z hz).1) atleast agree bad
  intro z hz
  have hh := (outputs z hz).2
  have be := Int.ofNat_le.mpr before
  push_cast [Nat.cast_sub f.lower] at be
  have hd := Int.ofNat_le.mpr dcap
  push_cast at hd
  change (weightedSupportDegree R wY:ℤ) - _ + _ ≤ _
  nlinarith only [hh,be,hd]

theorem labels_of_ticket_for (gapHi : ℕ) {u₀ u₁ : I → K} {q : ℕ} (hq : q=1 ∨ q=2) (f : B6402HardFactor.Model u₀ u₁ q)
    (x : Fin 23 → ℚ) (counts : ∀ j : Fin 4,x ⟨j.val,by omega⟩=(count f.k j:ℚ)/N)
    (cval : x 22*wY=f.WF) (H : ℕ) (height : mixed q f.F=H)
    (lowH : 5*q≤H) (highH : H≤1902+q) (t : Ticket) (ticket : soundTicketFor gapHi t q=true)
    (low : t.plan.lo≤x 22) (high : x 22≤t.plan.hi)
    (L : holds t.plan t.d (5*q) x) (U : holds t.plan t.d ((1902:ℚ)+q) x)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY) (atleast : ∀ z∈S,A≤(Az z).card)
    (agree : ∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (onF : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
    (lower : ∀ z∈S,22000≤(f.WF:ℤ)-(wY-1:ℕ)-∑ i∈Az z,charge (f.k i))
    (upper : ∀ z∈S,(f.WF:ℤ)-(wY-1:ℕ)-(∑ i∈Az z,charge (f.k i))≤gapHi) :
    S.card≤slotBudget q :=
  labels_of_ticket_band 22000 gapHi (slotBudget q) hq f x counts cval H height lowH highH t ticket
    low high L U S P Az deg atleast agree onF bad lower upper

theorem labels_of_ticket {u₀ u₁ : I → K} {q : ℕ} (hq : q=1 ∨ q=2) (f : B6402HardFactor.Model u₀ u₁ q)
    (x : Fin 23 → ℚ) (counts : ∀ j : Fin 4,x ⟨j.val,by omega⟩=(count f.k j:ℚ)/N)
    (cval : x 22*wY=f.WF) (H : ℕ) (height : mixed q f.F=H)
    (lowH : 5*q≤H) (highH : H≤1902+q) (t : Ticket) (ticket : soundTicket t q=true)
    (low : t.plan.lo≤x 22) (high : x 22≤t.plan.hi)
    (L : holds t.plan t.d (5*q) x) (U : holds t.plan t.d ((1902:ℚ)+q) x)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY) (atleast : ∀ z∈S,A≤(Az z).card)
    (agree : ∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (onF : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
    (lower : ∀ z∈S,22000≤(f.WF:ℤ)-(wY-1:ℕ)-∑ i∈Az z,charge (f.k i))
    (upper : ∀ z∈S,(f.WF:ℤ)-(wY-1:ℕ)-(∑ i∈Az z,charge (f.k i))≤62914) :
    S.card≤slotBudget q :=
  labels_of_ticket_for 62914 hq f x counts cval H height lowH highH t ticket low high L U S P Az
    deg atleast agree onF bad lower upper

end ProximityPrize.SubmissionBinaryLower.BinaryWeightedMultiplicity
